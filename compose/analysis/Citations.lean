
-- List local constants referenced by each elaborated type and proof term.
open Lean in
run_cmd do
  (← getEnv).constants.map₂.forM fun name info => do
    if name.getPrefix == `RealAnalysisI then
      let refs := info.type.getUsedConstants ++
        ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let localRefs := (refs.toList.filter (·.getPrefix == `RealAnalysisI)).eraseDups
      IO.println s!"Uses {name} {String.intercalate " " (localRefs.map (·.toString))}"
