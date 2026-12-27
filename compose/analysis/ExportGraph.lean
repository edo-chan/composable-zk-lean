/- Desktop export for Lemma graph certificates.
   From a prepared Mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b
   with Lean 4.19.0, run this command, choosing a new private output directory:

   LEMMA_OUTPUT="$HOME/lemma-terms" lake env lean --root="$HOME/my-proof" "$HOME/my-proof/Sequences.lean"

   Save this file as Sequences.lean directly in the --root directory.
   Keep it and your output directory outside any publicly served folder.

   Prefix with LEMMA_STAGE=5 to export only shiftLimit, for example. Change
   only the proof body. Keep the same statement and cite every listed parent.
   A different proof may use only imports present in that guest. Each term-N.in
   contains your proof, so keep it private. Select it locally in the browser.
   This file does not issue certificates or contact a server.
-/

def stages : Array (Nat × Name × Array Name × String × String) := #[
-- STAGES
]

def hexExpr (e : Expr) : CommandElabM String := do
  let .ok (_, s) := (encode e).run {} | throwError "cannot encode statement"
  return s.bytes.foldl (fun str b =>
    (str.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))) ""

set_option maxHeartbeats 200000000 in
run_cmd do
  if (← get).messages.hasErrors then return
  unless Lean.versionString == "4.19.0" do throwError "expected Lean 4.19.0"
  let some path ← IO.getEnv "LEMMA_OUTPUT" | throwError "set LEMMA_OUTPUT to a new private directory"
  let out := System.FilePath.mk path
  if path.isEmpty || (← out.pathExists) then throwError "choose a new output directory"
  let stage ← IO.getEnv "LEMMA_STAGE"
  let env ← getEnv
  unless env.mainModule == `Sequences do throwError "use --root pointing at the directory containing Sequences.lean"
  let some imported := env.importEnv? | throwError "missing imports"
  let mut base := imported
  for (n, ty, body) in #[
-- DEFINITIONS
  ] do
    let some (.defnInfo d) := env.find? n | throwError "missing definition {n}"
    unless (← hexExpr d.type) == ty && (← hexExpr d.value) == body do
      throwError "changed definition {n}"
    let .ok checked := base.addDeclCore 0 (.defnDecl d) none true | throwError "invalid definition {n}"
    base := checked
  let mut outputs := #[]
  for (i, n, citations, claim, imports) in stages do
    if stage.isSome && stage != some (toString i) then continue
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    unless th.levelParams.isEmpty do throwError "unexpected universe parameters for {n}"
    let mut value := th.value
    for arg in th.value.getUsedConstants do
      if th.name.isPrefixOf arg && (base.find? arg).isNone then
        let some (.thmInfo aux) := env.find? arg | throwError "invalid helper {arg}"
        unless (base.addDeclCore 0 (.thmDecl aux) none true).isOk do throwError "invalid helper {arg}"
        value := value.replace fun e =>
          if e.isConstOf arg then some (aux.value.instantiateLevelParams aux.levelParams e.constLevels!) else none
    let mut parents := #[]
    for p in citations do
      let some (.thmInfo parent) := env.find? p | throwError "missing parent {p}"
      unless value.getUsedConstants.contains p do throwError "{n} must cite {p}"
      parents := parents.push parent
    let checked := abstractParents { th with value } parents
    unless (← hexExpr checked.type) == claim do throwError "changed statement or premise for {n}"
    let mut minimal := (← mkEmptyEnvironment).toKernelEnv
    for key in imports.splitOn "\n" do
      let k := fromDotted key
      let some c := base.find? k | throwError "missing pinned import {k}"
      if c.isUnsafe || c.isPartial then throwError "unsafe import {k}"
      if let .axiomInfo _ := c then
        unless allowedAxioms.contains k do throwError "unexpected axiom {k}"
      minimal := Lean.Kernel.Environment.add minimal c
    match (Environment.ofKernelEnv minimal).addDeclCore 0 (.thmDecl checked) none true with
    | .ok _ => pure ()
    | .error (.unknownConstant _ k) => throwError "{n}: {k} is unavailable in this guest"
    | .error _ => throwError "{n}: proof failed in this guest's restricted environment"
    let .ok (_, s) := (encode checked.value).run {} | throwError "cannot encode {n}"
    let len := s.bytes.size
    unless len > 0 && len ≤ 16384 do throwError "proof exceeds 16384 bytes for {n}"
    let header := ByteArray.mk #[len.toUInt8, (len / 256).toUInt8, 0, 0]
    outputs := outputs.push (s!"term-{i}.in", header ++ s.bytes)
  if outputs.isEmpty then throwError "unsupported graph stage"
  IO.FS.createDir out
  for (file, bytes) in outputs do IO.FS.writeBinFile (out / file) bytes
  IO.println s!"Wrote {outputs.size} private proof input(s) to {out}."

end CourseReplay
