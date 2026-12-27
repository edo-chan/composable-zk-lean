
/-
Adapted from Lean 4.19.0 src/Lean/Replay.lean.
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0, see ../../receipts/lean-risc0-4.19.0/probe/LICENSE-Lean.

Modified to check the reachable declarations in a fresh Kernel.Environment.
The elaborator's declaration tracker normalizes private names across modules,
so replaying imported declarations through it causes spurious name collisions.
Imports supply the declarations to check. The kernel starts empty.
-/
namespace CourseClosure
open Lean

structure State where
  kernel : Kernel.Environment
  dependencies : Std.HashMap Name NameSet := {}

abbrev M := ReaderT Environment (StateRefT State IO)

def lookup (n : Name) : M ConstantInfo := do
  let some c := (← read).find? n | throw <| IO.userError s!"Missing declaration {n}"
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unchecked declaration {n}"
  if c.isAxiom && !([``propext, ``Quot.sound, ``Classical.choice].contains n) then
    throw <| IO.userError s!"Unapproved axiom {n}"
  return c

def add (d : Declaration) : M Unit := do
  match (← get).kernel.addDeclCore 0 d none with
  | .ok kernel => modify fun s => {s with kernel}
  | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)

partial def check (n : Name) : M Unit := do
  if (← get).dependencies.contains n then return
  let c ← lookup n
  let mut deps := c.getUsedConstantsAsSet
  if let .inductInfo i := c then
    for member in i.all do deps := deps.insert member
  modify fun s => {s with dependencies := s.dependencies.insert n deps}
  for d in deps do check d
  match c with
  | .thmInfo t => add (.thmDecl t)
  | .defnInfo d => add (.defnDecl d)
  | .opaqueInfo o => add (.opaqueDecl o)
  | .axiomInfo a => add (.axiomDecl a)
  | .quotInfo _ =>
    unless (← get).kernel.quotInit do add .quotDecl
  | .inductInfo i =>
    if ((← get).kernel.find? n).isSome then return
    let types ← i.all.mapM fun member => do
      let .inductInfo info ← lookup member | throw <| IO.userError s!"Invalid inductive {member}"
      let ctors ← info.ctors.mapM fun ctor => do
        let val ← lookup ctor
        for d in val.getUsedConstantsAsSet do check d
        pure ({name := ctor, type := val.type} : Constructor)
      pure ({name := member, type := info.type, ctors} : InductiveType)
    add (.inductDecl i.levelParams i.numParams types false)
  -- The kernel generates these. Compare after the entire mutual block is present.
  | .ctorInfo _ | .recInfo _ => pure ()

partial def visit (deps : Std.HashMap Name NameSet) (n : Name) :
    StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some children := deps[n]? | throw <| IO.userError s!"Unvisited dependency {n}"
  for d in children do visit deps d

-- Withhold one direct dependency. Check the exact error before restoring
-- it, substituting an unrelated proof, then checking the original term.
def testDependency (target missing : Name) : M Unit := do
  let .thmInfo t ← lookup target | throw <| IO.userError s!"Expected theorem {target}"
  for n in (ConstantInfo.thmInfo t).getUsedConstantsAsSet do
    unless n == missing do check n
  let .error (.unknownConstant _ absent) := (← get).kernel.addDeclCore 0 (.thmDecl t) none
    | throw <| IO.userError s!"Expected missing {missing} in {target}"
  unless absent == missing do throw <| IO.userError s!"Unexpected missing {absent}"
  check missing
  let wrong := {t with value := mkConst `True.intro}
  let .error (.declTypeMismatch ..) := (← get).kernel.addDeclCore 0 (.thmDecl wrong) none
    | throw <| IO.userError s!"Expected proof type mismatch in {target}"
  check target
  IO.println s!"Rejected {target} without {missing} and with a proof of True."

def verify (names : List Name) : M Unit := do
  testDependency `RealAnalysisI.halfBound `Real.field
  testDependency `RealAnalysisI.shiftLimit `RealAnalysisI.addLimit
  testDependency `RealAnalysisI.notTendstoOfFrequentError `RealAnalysisI.tendstoIff
  for n in names do check n
  let {kernel, dependencies} ← get
  let some imports := (← read).importEnv? | throw <| IO.userError "No lesson imports"
  let mut axioms := #[]
  let mut numImports := 0
  for (n, _) in dependencies do
    let some actual := kernel.find? n | throw <| IO.userError s!"Missing checked constant {n}"
    let expected ← lookup n
    if (imports.find? n).isSome then numImports := numImports + 1
    if expected.isAxiom then axioms := axioms.push n
    let same := match expected, actual with
      | .ctorInfo a, .ctorInfo b => a == b
      | .recInfo a, .recInfo b => a == b
      | .quotInfo a, .quotInfo b => match a.kind, b.kind with
        | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
        | _, _ => false
      | .inductInfo _, .inductInfo _ | .axiomInfo _, .axiomInfo _ => true
      | .thmInfo a, .thmInfo b => a.value == b.value
      | .defnInfo a, .defnInfo b => a.value == b.value
      | .opaqueInfo a, .opaqueInfo b => a.value == b.value
      | _, _ => false
    unless same && expected.type == actual.type && expected.levelParams == actual.levelParams do
      throw <| IO.userError s!"Kernel generated a different declaration for {n}"
  unless axioms.size == 3 do throw <| IO.userError s!"Unexpected axioms {axioms}"
  for n in names do
    let some direct := dependencies[n]? | throw <| IO.userError s!"No dependencies for {n}"
    let (_, reachable) ← (visit dependencies n).run {}
    let locals := direct.toList.filter fun d => (imports.find? d).isNone
    let imported := reachable.toList.countP fun d => (imports.find? d).isSome
    IO.println s!"{n} directImports={direct.toList.length - locals.length} local={locals} transitiveImports={imported} closure={reachable.toList.length}"
  IO.println s!"Desktop kernel checked {names.length} theorems from empty, {dependencies.size} reachable constants including {numImports} imports. Axioms {axioms}."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := env.constants.map₂.toList.filterMap fun (n,c) =>
    if n.getPrefix == `RealAnalysisI && c.isTheorem then some n else none
  unless names.length == 26 && names.contains `RealAnalysisI.notTendstoOfFrequentError do
    throwError "Expected the 25 RealAnalysisI theorems and the limit test"
  let kernel := (← mkEmptyEnvironment).toKernelEnv
  let _ ← ((verify (names.mergeSort Name.lt)).run env).run {kernel}

end CourseClosure
