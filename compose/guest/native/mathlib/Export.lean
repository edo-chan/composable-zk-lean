-- Run after the requested file and CourseReplay's encoder, in the same Lean process.
set_option maxHeartbeats 200000000 in
run_cmd do
  let some dir ← IO.getEnv "LEMMA_OUT" | throwError "missing export directory"
  let some requested ← IO.getEnv "LEMMA_NAMES" | throwError "missing selection"
  let parents := ((← IO.getEnv "LEMMA_PARENTS").getD "").splitOn "," |>.filter (· != "")
  let out := System.FilePath.mk dir
  let env ← getEnv
  let some base := env.importEnv? | throwError "missing imported environment"
  let mut seen : NameSet := {}
  let mut selected := #[]
  for label in requested.splitOn "," do
    let n := label.toName
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    if (base.find? n).isSome then throwError "{n} must be defined in the input"
    unless th.levelParams.isEmpty do throwError "guest requires a closed universe for {n}"
    for a in ← Lean.collectAxioms n do
      unless allowedAxioms.contains a do throwError "unapproved axiom {a} in {n}"
    unless (base.addDeclCore 0 (.thmDecl th) none true).isOk do
      throwError "cannot independently replay {n} against imports. Check local dependencies"
    let mut claim := th.type
    let mut proof := th.value
    for p in parents do
      let .forallE _ ty rest .default := claim | throwError "missing premise {p}"
      let .lam _ arg body .default := proof | throwError "missing binder {p}"
      unless ty.equal arg do throwError "unexpected domain for {p}"
      let .ok (_, s) := (encode ty).run {} | throwError "cannot encode premise {p}"
      let expected ← IO.FS.readBinFile (out / s!"{p}.type")
      unless s.bytes == expected do throwError "different premise {p}"
      claim := rest
      proof := body
    if claim.hasLooseBVars then throwError "dependent conclusion"
    for i in [:parents.length] do
      unless proof.hasLooseBVar i do throwError "unused premise"
    writeExpr (out / s!"{label}.type") claim
    writeExpr (out / "witness" / s!"{label}.term") proof
    for c in ← slice base th do
      if seen.contains c.name then continue
      seen := seen.insert c.name
      selected := selected.push c
  -- The stock type checker's warm-up in this image reads Nat and Prop.
  unless seen.contains ``Nat do
    let some c := base.find? ``Nat | throwError "missing Nat"
    selected := selected.push c
  writeSlice (out / "imports.env") selected
end CourseReplay
