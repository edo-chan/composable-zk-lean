
-- Run after the reviewed course and Replay.lean in the same Lean 4.19 module.
-- Import only public declarations used in *types*. Never add a course theorem
-- to the environment. Witnesses must obtain those solely via verified receipts.
namespace CourseReplay
open Lean Elab Command
run_cmd do
  let some dir ← IO.getEnv "LEMMA_UPLOAD_ENV" | throwError "missing upload environment path"
  let env ← getEnv
  let mut constants := #[`True, `True.intro, `False, `False.elim, `Not, `And, `And.intro,
    `And.left, `And.right, `Or, `Or.inl, `Or.inr, `Iff, `Iff.intro, `Iff.mp, `Iff.mpr, `Eq,
    `Eq.refl, `Eq.symm, `Eq.trans, `Nat, `Nat.zero, `Nat.succ, `Add, `outParam]
  for line in (← getFileMap).source.splitOn "\n" do
    if !line.startsWith "theorem " then continue
    let name := Name.str `RealAnalysisI ((line.splitOn " ")[1]!)
    let some (.thmInfo th) := env.find? name | throwError "missing statement {name}"
    constants := constants ++ th.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut selected := #[]
  for n in constants do
    if seen.contains n then continue
    let some info := env.find? n | throwError "missing import {n}"
    if info.isUnsafe || info.isPartial || info.isTheorem && n.getPrefix == `RealAnalysisI then
      throwError "unexpected import {n}"
    if let .axiomInfo _ := info then
      unless allowedAxioms.contains n do throwError "unapproved axiom {n}"
    if n.getPrefix == `RealAnalysisI && ! [`RealAnalysisI.ConvergesTo, `RealAnalysisI.CauchySequence].contains n then
      throwError "unexpected course definition {n}"
    seen := seen.insert n
    selected := selected.push info
  writeSlice dir selected
end CourseReplay
