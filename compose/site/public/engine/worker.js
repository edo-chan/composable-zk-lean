// Emscripten starts a new copy of this script for each pthread.
if (self.name.startsWith("em-pthread")) {
  importScripts("prover.js");
} else {
  // An explicit checkpoint stores private execution traces only on this origin.
  // Publish the length table last so an interrupted preview cannot be resumed.
  async function openTrace(key, skip) {
    const dir = await navigator.storage.getDirectory();
    const file = await dir.getFileHandle(key, { create: !skip });
    const handle = await file.createSyncAccessHandle();
    const lengths = new Uint32Array(1024);
    let at = lengths.byteLength;
    const check = ok => { if (!ok) throw new Error("Invalid graph checkpoint"); };
    if (!skip) handle.truncate(0);
    return {
      save(index) {
        const bytes = Module.FS.readFile("/trace");
        Module.FS.unlink("/trace");
        check(index < lengths.length && bytes.length && bytes.length <= 16 << 20);
        check(handle.write(bytes, { at }) === bytes.length);
        lengths[index] = bytes.length;
        at += bytes.length;
      },
      start(total) {
        if (skip) {
          check(handle.read(lengths, { at: 0 }) === lengths.byteLength);
        } else {
          check(handle.write(lengths, { at: 0 }) === lengths.byteLength);
          handle.flush();
        }
        check(total <= lengths.length && lengths.slice(0, total).every(n => n && n <= 16 << 20));
        check(handle.getSize() === lengths.slice(0, total).reduce((n, size) => n + size, lengths.byteLength));
        at = lengths.slice(0, skip).reduce((n, size) => n + size, lengths.byteLength);
      },
      load(index) {
        const bytes = new Uint8Array(lengths[index]);
        check(handle.read(bytes, { at }) === bytes.length);
        Module.FS.writeFile("/trace", bytes, { canOwn: true });
        at += bytes.length;
      },
      async remove() {
        handle.close();
        await dir.removeEntry(key);
      },
    };
  }
  let ack, trace;
  let completed = 0;
  let total = 0;
  const progress = message => postMessage({ progress: { message, completed, total } });
  const failure = step => {
    const messages = {
      kernel: "Lean rejected this proof term for the selected theorem.",
      parent: "The cited certificate does not verify for the cited statement and issuer.",
      verification: "The receipt did not verify. No certificate was issued.",
      input: "Invalid theorem or attribution header.",
      resume: "Saved progress is outside this execution.",
    };
    postMessage({ failure: messages[step] ?? "Certificate generation stopped. Check available memory and try again." });
  };
  self.addEventListener("unhandledrejection", () => failure());
  self.addEventListener("error", () => failure());
  self.Module = {
    // Pool size and Rayon's parallelism must agree before the first segment.
    proverThreads: navigator.hardwareConcurrency >= 18 ? 16 : 8,
    noInitialRun: true,
    onRuntimeInitialized() {
      self.onmessage = async ({ data }) => {
        self.onmessage = null;
        try {
          Module.FS.writeFile("/stage", new Uint8Array([data.track, data.stage]));
          if (data.track === 3) {
            if (data.key) {
              trace = await openTrace(data.key, data.skip);
              Module.FS.writeFile("/checkpoint", Uint8Array.of(1));
            }
            ack = data.ack;
            completed = data.skip;
            const skip = new Uint8Array(4);
            new DataView(skip.buffer).setUint32(0, data.skip, true);
            Module.FS.writeFile("/skip", skip);
            Module.FS.writeFile("/guest", data.guest, { canOwn: true });
            Module.FS.writeFile("/header", data.header);
            Module.FS.writeFile("/term", data.term);
            data.parents.forEach(({ image, journal }, i) => {
              Module.FS.writeFile("/image-" + i, image);
              Module.FS.writeFile("/journal-" + i, journal);
            });
          } else {
            Module.FS.writeFile("/input", data.input);
            if (data.parentReceipt) Module.FS.writeFile("/parent", data.parentReceipt, { canOwn: true });
          }
          Module.callMain([String(Module.proverThreads)]);
        } catch {
          failure();
        }
      };
      postMessage({ ready: true });
    },
    printErr(text) {
      if (text.includes("type_mismatch_exception")) failure("kernel");
    },
    print(line) {
      const [step, value] = line.split(" ");
      switch (step) {
        case "PARENT":
          progress("Verifying the cited certificate");
          break;
        case "KERNEL":
          progress("Checking the term in Lean’s kernel");
          break;
        case "SAVE":
          trace.save(Number(value));
          break;
        case "LOAD":
          trace.load(Number(value));
          break;
        case "SEGMENTS":
          total = Number(value);
          trace?.start(total);
          progress("Lean accepted the proof. Generating the certificate");
          break;
        case "SEGMENT": {
          const segment = Module.FS.readFile("/segment");
          Module.FS.unlink("/segment");
          // Wait on this worker only until the caller has durably handled the seal.
          Atomics.store(ack, 0, 0);
          postMessage({ segment, index: Number(value), total }, [segment.buffer]);
          Atomics.wait(ack, 0, 0);
          completed++;
          progress("Completed segment " + completed + " of " + total);
          break;
        }
        case "STREAMED":
          if (trace) trace.remove().then(() => postMessage({ streamed: total }), () => failure());
          else postMessage({ streamed: total });
          break;
        case "PROVED":
          completed = Number(value);
          progress("Generating segment " + completed + " of " + total);
          break;
        case "VERIFYING":
          progress("Verifying the receipt and its citations");
          break;
        case "VERIFIED": {
          const receipt = Module.FS.readFile("/receipt");
          postMessage({ receipt }, [receipt.buffer]);
          break;
        }
        case "FAILED":
          failure(value);
          break;
      }
    },
    onAbort: () => failure(),
  };
  try {
    importScripts("prover.js");
  } catch {
    failure();
  }
}
