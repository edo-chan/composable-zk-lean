// A fresh worker owns the pthread pool, in-memory files and guest for each certificate.
export async function prove({ track = 0, stage, header, term, parentReceipt, onProgress, signal }) {
  signal?.throwIfAborted();
  const analysis = track === 2;
  if (![0, 1, 2].includes(track) || !(analysis ? [0, 1] : [0, 1, 2]).includes(stage) ||
      !(header instanceof Uint8Array) || header.length !== 128) {
    throw new Error("Invalid theorem or attribution header.");
  }
  if (!(term instanceof Uint8Array) || term.length < 5 || term.length > 4 + (analysis ? 16384 : 1024) ||
      new DataView(term.buffer, term.byteOffset, 4).getUint32(0, true) !== term.length - 4) {
    throw new Error("Select a length-prefixed .in proof term exported from Lean.");
  }
  if (stage === 0 ? parentReceipt !== null : !(parentReceipt instanceof Uint8Array) ||
      !parentReceipt.length || parentReceipt.length > (analysis ? 64 : 16) * 1024 * 1024) {
    throw new Error("This theorem requires a matching parent receipt.");
  }
  const input = new Uint8Array(header.length + term.length);
  input.set(header);
  input.set(term, header.length);
  return runWorker({ track, stage, input, parentReceipt }, onProgress, signal);
}

// Each callback gets a single bincode SegmentReceipt. The caller must verify
// the pinned image, signed journal, ordered assumptions and continuation,
// including any persisted prefix. Completion alone is not a certificate.
export async function proveGraph({ guest, header, term, parents, onSegment, onProgress, signal, skip = 0, checkpoint = false }) {
  signal?.throwIfAborted();
  if (!(guest instanceof Uint8Array) || !guest.length || guest.length > 8 * 1024 * 1024 ||
      !Number.isInteger(skip) || skip < 0 || skip > 1024 || typeof onSegment !== "function") {
    throw new Error("Invalid guest or saved progress.");
  }
  if (skip && checkpoint !== true) throw new Error("Resuming requires the original browser checkpoint.");
  if (!Array.isArray(parents) || parents.length > 3) {
    throw new Error("Invalid parent claims.");
  }
  for (const parent of parents) {
    if (!(parent?.image instanceof Uint8Array) || parent.image.length !== 32 ||
        !(parent.journal instanceof Uint8Array) || !parent.journal.length || parent.journal.length > 16384) {
      throw new Error("Invalid parent claims.");
    }
  }
  // Issuer and direct citations, followed by the ordered parent headers.
  if (!(header instanceof Uint8Array) || header.length % 32 ||
      (header.length !== 32 * (2 + parents.length) &&
      (header.length < 32 * (1 + 2 * parents.length) || header.length > 32 * (1 + 5 * parents.length)))) {
    throw new Error("Invalid theorem or attribution header.");
  }
  if (!(term instanceof Uint8Array) || term.length < 5 || term.length > 16388 ||
      new DataView(term.buffer, term.byteOffset, 4).getUint32(0, true) !== term.length - 4) {
    throw new Error("Select a length-prefixed .in proof term exported from Lean.");
  }
  const key = checkpoint === true ? await traceKey({ guest, header, term, parents }) : null;
  signal?.throwIfAborted();
  return runWorker({ track: 3, key, stage: parents.length, guest, header, term, parents, skip },
    onProgress, signal, onSegment);
}

// Checkpoints include private terms and memory. Opt in only on a trusted
// origin and profile. Delete an abandoned checkpoint with the same inputs.
async function traceKey({ guest, header, term, parents }) {
  const parts = [guest, header, term, ...parents.flatMap(({ image, journal }) => [image, journal])];
  const framed = new Blob(parts.flatMap(part => [new Uint32Array([part.length]), part]));
  const hash = await crypto.subtle.digest("SHA-256", await framed.arrayBuffer());
  return "lemma-trace-v1-" + Array.from(new Uint8Array(hash), n => n.toString(16).padStart(2, "0")).join("");
}

export async function discardGraph(inputs) {
  const dir = await navigator.storage.getDirectory();
  try {
    await dir.removeEntry(await traceKey(inputs));
  } catch (error) {
    if (error.name !== "NotFoundError") throw error;
  }
}

async function runWorker(request, onProgress, signal, onSegment) {
  if (!globalThis.crossOriginIsolated || typeof SharedArrayBuffer === "undefined") {
    throw new Error("Shared memory is unavailable. Open this page directly in a desktop browser.");
  }

  const ack = onSegment && new Int32Array(new SharedArrayBuffer(4));
  let next = request.skip;
  const worker = new Worker(new URL("./worker.js", import.meta.url));
  let cancel;
  try {
    return await new Promise((resolve, reject) => {
      cancel = () => reject(signal.reason);
      signal?.addEventListener("abort", cancel, { once: true });
      worker.onerror = worker.onmessageerror = () => reject(new Error("Could not run the prover worker."));
      worker.onmessage = async ({ data }) => {
        try {
          if (data.ready) {
            worker.postMessage({ ...request, ack }, request.input ? [request.input.buffer] : []);
          } else if (data.segment instanceof Uint8Array && onSegment) {
            if (data.index !== next || next >= data.total) throw new Error("Out-of-order proof segment.");
            await onSegment(data.segment, next, data.total);
            next++;
            Atomics.store(ack, 0, 1);
            Atomics.notify(ack, 0);
          } else if (data.streamed && onSegment) {
            if (next !== data.streamed) throw new Error("Incomplete proof segment stream.");
            resolve(next);
          } else if (data.failure) {
            reject(new Error(data.failure));
          } else if (!onSegment && data.receipt instanceof Uint8Array) {
            resolve(data.receipt);
          } else if (data.progress) {
            onProgress?.(data.progress);
          }
        } catch (error) {
          reject(error);
        }
      };
      onProgress?.({ message: "Loading the WebAssembly prover", completed: 0, total: 0 });
    });
  } finally {
    signal?.removeEventListener("abort", cancel);
    worker.terminate();
  }
}
