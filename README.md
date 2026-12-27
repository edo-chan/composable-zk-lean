# Composable ZK Lean

Verify a Lean theorem and use it as a lemma in another proof without sharing the original proof term.

This is the certificate engine behind [Lemma](https://lemma.edochan.dev). It uses Lean 4.19.0 and RISC Zero 3.2.0. The [Developers page](https://lemma.edochan.dev/tools.html) has packaged tools for working with certificates.

## Verify a certificate

Use Node.js 22.12 or later and Rust with rustup. The verifier builds locally from locked Cargo dependencies. No npm packages are required.

```sh
rustup target add wasm32-unknown-unknown
npm run build
npm test
```

Sign in to Lemma to download the [Transitivity certificate](https://lemma.edochan.dev/library.html?certificate=f17bad07e62e7af22e96fbba210aca00f14d58caded11a092b8172bfa2a5f5cc). Save it as `transitivity.lemma` in this directory. The following commands work offline.

```sh
npm run lemma -- verify transitivity.lemma
npm run lemma -- extract transitivity.lemma 0 reflexivity.lemma
npm run lemma -- verify reflexivity.lemma
```

The first command verifies three signed entries. Index `0` extracts the first certificate into a new file. Its signature and identifier stay intact.

## How composition works

```text
Reflexivity ──▶ Symmetry ──▶ Transitivity
```

1. The [Lean example](compose/guest/foundations/Export.lean) proves reflexivity. Its elaborated proof term goes into the guest as a private input. Lean’s C++ kernel checks it inside RISC Zero.
2. The symmetry proof takes reflexivity as a hypothesis. The [guest](compose/guest/main.rs) requires a receipt for the expected parent program and public output. The [native issuer](compose/guest/native/src/main.rs) supplies that receipt. The transitivity proof uses symmetry the same way.
3. The [verifier](compose/verifier/src) checks the receipt against pinned program IDs and theorem statements. The [certificate code](compose/site/public/certificate.js) checks signatures and citation links. A signature identifies a key. The issuer chooses the displayed name.

The public certificate reveals the statement, issuer information and citations. The sample Lean sources are public so you can inspect the example end to end.

## Scope

This research prototype supports specific theorem statements, dependency graphs and Lean environments. It uses a restricted expression decoder and an adapted runtime. It cannot certify arbitrary Lean projects. The implementation has not been independently audited.

- [Lean kernel build](receipts/lean-risc0-4.19.0/probe) contains the adapter, runtime support and instructions for linking upstream Lean into a RISC-V guest.
- [Real Analysis](compose/analysis) contains 25 checked results. The [selected graph](compose/analysis/selection.json) connects 19 of them through 17 direct citations. With Lean and Lake 4.19.0 on your path, run `bash compose/analysis/check.sh` to check the source against pinned Mathlib. This checks the mathematics without issuing certificates.
- [Graph guest](compose/guest/analysis/graph) and [browser prover](compose/wasm) contain experimental code. They require separate guest builds and toolchains.

<details>
<summary>Build and issue the three local example certificates</summary>

Run the verifier build above first. The native example was tested on Apple silicon with Rust 1.94, Lean 4.19.0, RISC Zero guest Rust 1.88.0-dev (de85b1d3d), RISC Zero RV32 GCC 13.2.0 and r0vm 3.2.0. The build compares all three guest IDs and exported statements with the pins in this repository. Changing a compiler can change a guest ID.

Set these variables to absolute paths on your machine.

- `RISC0_RUST` points to the RISC Zero Rust toolchain directory containing `bin/rustc` and `bin/cargo`.
- `RISC0_GCC` points to the cross-compiler directory containing `bin/riscv32-unknown-elf-g++`.
- `RISC0_SERVER_PATH` points to the executable `r0vm` file.

Run from the repository root in Bash with `lean` on your path.

```bash
set -eu
unset RISC0_DEV_MODE
export RISC0_SERVER_PATH
work=$(mktemp -d)
src=receipts/lean-risc0-4.19.0
cp -R "$src/probe/." "$work/"
cp "$src/claim.bin" "$work/"
ln -s "$RISC0_RUST" "$work/rust"
ln -s "$RISC0_GCC" "$work/riscv32im-osx-arm64"
mkdir "$work/rz"
ln -s "$RISC0_SERVER_PATH" "$work/rz/r0vm"
git -C "$work" clone --branch v4.19.0 --depth 1 --filter=blob:none --sparse https://github.com/leanprover/lean4.git lean4
git -C "$work/lean4" sparse-checkout set src stage0/src
(cd "$work" && ./rebuild.sh)
bash compose/guest/foundations/build.sh "$work"
export CARGO_TARGET_DIR="$PWD/compose/guest/native/target"
cargo build --release --locked --manifest-path compose/guest/native/Cargo.toml
bash compose/guest/foundations/test.sh
```

The test executes the guests and checks rejection of invalid inputs. To generate actual certificates, run the following in the same shell. Proving can use substantial CPU time and memory.

```sh
LEAN_PO2=17 node compose/guest/foundations/issue.mjs "$CARGO_TARGET_DIR/release/lean-issue"
```

The example generates an ephemeral signing key, verifies each certificate and prints the temporary output directory. It publishes nothing. Copy any certificates you want to keep to a permanent location.

</details>

## License

Original Lemma code is available under the [MIT license](LICENSE). See [NOTICE](NOTICE) for third-party terms. The license does not cover independently submitted proofs or certificates.
