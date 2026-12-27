
-- Appended to the reviewed course by replay.sh. Keep the lesson module name stable.
namespace CourseReplay
open Lean Elab Command

-- Version 1. Unsigned LEB128 integers, byte-counted UTF-8 strings, typed name
-- components. Expression nodes are emitted in postorder with zero-based child
-- indices, so sharing is independent of allocation order. The last node is the root.
partial def nat (n : Nat) : ByteArray :=
  if n < 128 then ⟨#[n.toUInt8]⟩ else ⟨#[(128 + n % 128).toUInt8]⟩ ++ nat (n / 128)

def string (s : String) : ByteArray := nat s.utf8ByteSize ++ s.toUTF8

def name : Name → ByteArray
  | .anonymous => nat 0
  | .str p s => nat 1 ++ name p ++ string s
  | .num p i => nat 2 ++ name p ++ nat i

def level : Level → Except String ByteArray
  | .zero => pure (nat 0)
  | .succ u => do return nat 1 ++ (← level u)
  | .max u v => do return nat 2 ++ (← level u) ++ (← level v)
  | .imax u v => do return nat 3 ++ (← level u) ++ (← level v)
  | .param n => pure (nat 4 ++ name n)
  | .mvar _ => throw "unresolved universe"

def binder : BinderInfo → ByteArray
  | .default => nat 0
  | .implicit => nat 1
  | .strictImplicit => nat 2
  | .instImplicit => nat 3

def metadata (m : MData) : Except String ByteArray := do
  let mut bytes := nat m.entries.length
  for (k, v) in m.entries do
    bytes := bytes ++ name k
    match v with
    | .ofString s => bytes := bytes ++ nat 0 ++ string s
    | .ofBool b => bytes := bytes ++ nat 1 ++ nat b.toNat
    | .ofName n => bytes := bytes ++ nat 2 ++ name n
    | .ofNat n => bytes := bytes ++ nat 3 ++ nat n
    | .ofInt i => bytes := bytes ++ nat 4 ++ string (toString i)
    | .ofSyntax _ => throw "unsupported syntax metadata"
  return bytes

structure Encoding where
  ids : Std.HashMap ExprStructEq Nat := {}
  bytes : ByteArray := "Lean.Expr/1".toUTF8

partial def encode (e : Expr) : StateT Encoding (Except String) ByteArray := do
  if let some i := (← get).ids[ExprStructEq.mk e]? then return nat i
  let node ← match e with
    | .bvar i => pure (nat 0 ++ nat i)
    | .sort u => do pure (nat 1 ++ (← level u))
    | .const n us => do
      let mut bytes := nat 2 ++ name n ++ nat us.length
      for u in us do bytes := bytes ++ (← level u)
      pure bytes
    | .app f a => do pure (nat 3 ++ (← encode f) ++ (← encode a))
    | .lam n t b bi => do pure (nat 4 ++ name n ++ binder bi ++ (← encode t) ++ (← encode b))
    | .forallE n t b bi => do pure (nat 5 ++ name n ++ binder bi ++ (← encode t) ++ (← encode b))
    | .letE n t v b nd => do
      pure (nat 6 ++ name n ++ nat nd.toNat ++ (← encode t) ++ (← encode v) ++ (← encode b))
    | .lit (.natVal n) => pure (nat 7 ++ nat n)
    | .lit (.strVal s) => pure (nat 8 ++ string s)
    | .mdata m b => do pure (nat 9 ++ (← metadata m) ++ (← encode b))
    | .proj n i b => do pure (nat 10 ++ name n ++ nat i ++ (← encode b))
    | .fvar _ | .mvar _ => throw "open expression"
  let i := (← get).ids.size
  modify fun s => { ids := s.ids.insert ⟨e⟩ i, bytes := s.bytes ++ node }
  return nat i

def writeExpr (path : System.FilePath) (e : Expr) : CommandElabM Unit := do
  match (encode e).run {} with
  | .error msg => throwError "{path}: {msg}"
  | .ok (_, s) => IO.FS.writeBinFile path s.bytes

def abstractParents (th : TheoremVal) (parents : Array TheoremVal) : TheoremVal := Id.run do
  let mut body := th.value
  let mut ty := th.type
  for p in parents.reverse do
    let fv := mkFVar ⟨p.name⟩
    body := body.replace fun e => if e.isConstOf p.name then some fv else none
    body := mkLambda p.name .default p.type (body.abstract #[fv])
    ty := mkForall p.name .default p.type ty
  return { th with type := ty, value := body }

-- Only copy trusted, already imported constants and the two independently
-- checked predicates. Never insert a course theorem into a replay environment.
open private Lean.Kernel.Environment.add from Lean.Environment

def allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]

def slice (base : Environment) (th : TheoremVal) : CommandElabM (Array ConstantInfo) := do
  let mut minimal := (← mkEmptyEnvironment).toKernelEnv
  let mut used := #[]
  let mut needed := th.type.getUsedConstants ++ th.value.getUsedConstants
  let mut expanded := 0
  repeat
    for n in needed do
      if minimal.constants.contains n then continue
      let some c := base.find? n | throwError "not imported: {n}"
      if c.isUnsafe || c.isPartial || (n.getPrefix == `RealAnalysisI && c.isTheorem) then
        throwError "unexpected import: {n}"
      if let .axiomInfo _ := c then
        unless allowedAxioms.contains n do throwError "unapproved imported axiom {n}"
      used := used.push c
      minimal := Lean.Kernel.Environment.add minimal c
    match (Environment.ofKernelEnv minimal).addDeclCore 0 (.thmDecl th) none true with
    | .ok _ => return used
    | .error (.unknownConstant _ n) =>
      if minimal.constants.contains n then throwError "already loaded: {n}"
      needed := #[n]
    | .error ex =>
      -- A missing reduction can appear as a type mismatch rather than an
      -- unknown constant. Include the next layer of types and reducible bodies.
      if expanded == used.size then throwError "slice failure {th.name}: {ex.toMessageData (← getOptions)}"
      needed := #[]
      for c in used[expanded:] do
        needed := needed ++ c.type.getUsedConstants
        if let .defnInfo d := c then needed := needed ++ d.value.getUsedConstants
        if let .recInfo d := c then
          for r in d.rules do needed := needed.push r.ctor ++ r.rhs.getUsedConstants
        if let .inductInfo d := c then needed := needed ++ d.ctors.toArray
      expanded := used.size
  throwError "unexpected exit"

def names (ns : List Name) : ByteArray :=
  ns.foldl (fun b n => b ++ name n) (nat ns.length)

def declaration (c : ConstantInfo) : StateT Encoding (Except String) ByteArray := do
  let common := name c.name ++ names c.levelParams ++ (← encode c.type)
  match c with
  | .axiomInfo _ => return common ++ nat 0
  | .defnInfo d =>
    let hint := match d.hints with
      | .opaque => nat 0
      | .abbrev => nat 1
      | .regular h => nat 2 ++ nat h.toNat
    return common ++ nat 1 ++ (← encode d.value) ++ hint ++ names d.all
  | .thmInfo d => return common ++ nat 2 ++ (← encode d.value) ++ names d.all
  | .opaqueInfo d => return common ++ nat 3 ++ (← encode d.value) ++ names d.all
  | .quotInfo d =>
    let tag := match d.kind with
      | .type => 0
      | .ctor => 1
      | .lift => 2
      | .ind => 3
    return common ++ nat 4 ++ nat tag
  | .inductInfo d =>
    return common ++ nat 5 ++ nat d.numParams ++ nat d.numIndices ++ names d.all ++ names d.ctors
      ++ nat d.numNested ++ nat d.isRec.toNat ++ nat d.isReflexive.toNat
  | .ctorInfo d =>
    return common ++ nat 6 ++ name d.induct ++ nat d.cidx ++ nat d.numParams ++ nat d.numFields
  | .recInfo d =>
    let mut b := common ++ nat 7 ++ names d.all ++ nat d.numParams ++ nat d.numIndices
      ++ nat d.numMotives ++ nat d.numMinors ++ nat d.rules.length
    for r in d.rules do
      b := b ++ name r.ctor ++ nat r.nfields ++ (← encode r.rhs)
    return b ++ nat d.k.toNat

def writeSlice (path : System.FilePath) (cs : Array ConstantInfo) : CommandElabM Unit := do
  match (cs.mapM declaration).run {} with
  | .error msg => throwError "{path}: {msg}"
  | .ok (decls, s) =>
    let header := "Lean.Env/2".toUTF8 ++ nat s.bytes.size ++ s.bytes ++ nat decls.size
    let bytes := decls.foldl (· ++ ·) header
    IO.FS.writeBinFile path bytes
    IO.println s!"{path.fileName.getD ""} {cs.size} imports, {bytes.size} bytes"

set_option maxHeartbeats 200000000 in
run_cmd do
  let dir ← IO.getEnv "LEAN_REPLAY_OUT"
  let out := System.FilePath.mk (dir.getD ".")
  let env ← getEnv
  let some imported := env.importEnv? | throwError "missing imports"
  let mut base := imported
  let mut proofs : Array TheoremVal := #[]
  for line in (← getFileMap).source.splitOn "\n" do
    if !line.startsWith "theorem " then continue
    let n := Name.str `RealAnalysisI ((line.splitOn " ")[1]!)
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    proofs := proofs.push th
  let defs := [`RealAnalysisI.ConvergesTo, `RealAnalysisI.CauchySequence]
  for (n, info) in env.constants.map₂.toList do
    if n.getPrefix != `RealAnalysisI then continue
    let axs ← collectAxioms n
    unless axs.size == allowedAxioms.length && allowedAxioms.all axs.contains do
      throwError "unexpected axiom set for {n}: {axs}"
    if info.isUnsafe || info.isPartial || !info.levelParams.isEmpty || (base.find? n).isSome then
      throwError "invalid course declaration {n}"
    if defs.contains n then continue
    unless proofs.any (fun p => p.name == n) do throwError "unexpected declaration {n}"
  unless proofs.size == 26 && proofs[0]!.name == `RealAnalysisI.tendstoIff &&
      proofs[25]!.name == `RealAnalysisI.notTendstoOfFrequentError do
    throwError "expected 25 course theorems followed by the new consequence"
  for n in defs do
    let some (.defnInfo d) := env.find? n | throwError "missing definition {n}"
    let .ok checked := base.addDeclCore 0 (.defnDecl d) none true | throwError "invalid definition {n}"
    base := checked
    if dir.isSome then
      writeExpr (out / s!"{n.getString!}.type") d.type
      writeExpr (out / s!"{n.getString!}.term") d.value
  let mut seen : NameSet := {}
  let mut imports := #[]
  let mut graph := #[]
  let mut edges := 0
  for i in [:proofs.size] do
    let th := proofs[i]!
    let mut value := th.value
    -- Lean generates a private simp proof for tendstoIff. Check it against
    -- imports and the two definitions, then inline it instead of trusting it.
    for arg in th.value.getUsedConstants do
      if th.name.isPrefixOf arg && (base.find? arg).isNone then
        let some (.thmInfo aux) := env.find? arg | throwError "invalid helper {arg}"
        unless (base.addDeclCore 0 (.thmDecl aux) none true).isOk do throwError "invalid helper {arg}"
        value := value.replace fun e =>
          if e.isConstOf arg then some (aux.value.instantiateLevelParams aux.levelParams e.constLevels!) else none
    let th := { th with value }
    let direct := value.getUsedConstants
    let ids := (Array.range i).filter fun j => direct.contains proofs[j]!.name
    if i == 25 && (edges != 30 || ids != #[0]) then
      throwError "expected 30 course citations and only tendstoIff for the consequence"
    let parents := ids.map fun j => proofs[j]!
    let checked := abstractParents th parents
    let mut claim := checked.type
    let mut proof := checked.value
    for p in parents do
      let .forallE n ty rest .default := claim | throwError "missing type binder for {p.name}"
      let .lam m arg body .default := proof | throwError "missing proof binder for {p.name}"
      unless n == p.name && m == p.name && ty.equal p.type && arg.equal p.type do
        throwError "citation binder differs from {p.name}"
      claim := rest
      proof := body
    unless claim.equal th.type do throwError "wrong conclusion for {th.name}"
    unless (base.addDeclCore 0 (.thmDecl checked) none true).isOk do
      throwError "independent replay failed for {th.name}"
    let reapplied := { th with
      name := th.name ++ `reapplied
      value := mkAppN checked.value (parents.map fun p => mkConst p.name) }
    unless (env.addDeclCore 0 (.thmDecl reapplied) none true).isOk do
      throwError "original conclusion failed for {th.name}"
    for p in parents do
      let missing := abstractParents th (parents.filter fun q => q.name != p.name)
      let .error (.unknownConstant _ n) := base.addDeclCore 0 (.thmDecl missing) none true
        | throwError "expected missing premise {p.name} in {th.name}"
      unless n == p.name do throwError "unexpected missing constant {n}"
      let wrong := abstractParents th (parents.map fun q =>
        if q.name == p.name then { q with type := mkConst `False } else q)
      let .error (.declTypeMismatch ..) := base.addDeclCore 0 (.thmDecl { checked with type := wrong.type }) none true
        | throwError "expected type mismatch for {p.name} in {th.name}"
      edges := edges + 1
    if i == 0 || i == 25 then
      let stage := if i == 0 then 0 else 1
      let .ok (_, s) := (encode checked.value).run {} | throwError "cannot encode proof {th.name}"
      let len := s.bytes.size
      unless len > 0 && len ≤ 16384 do throwError "unsupported witness size for {th.name}"
      let header := ByteArray.mk #[len.toUInt8, (len / 256).toUInt8, 0, 0]
      IO.FS.writeBinFile (out / s!"term-{stage}.in") (header ++ s.bytes)
    if dir.isNone then continue
    let used ← slice base checked
    for c in used do
      if seen.contains c.name then continue
      seen := seen.insert c.name
      imports := imports.push c
    writeSlice (out / s!"{i}.env") used
    writeExpr (out / s!"{i}.term") checked.value
    writeExpr (out / s!"{i}.type") th.type
    writeExpr (out / s!"{i}.check") checked.type
    graph := graph.push (Json.mkObj [("name", toJson th.name.getString!), ("parents", toJson ids)])
  if dir.isNone then
    IO.println "Wrote term-0.in and term-1.in"
    return
  writeSlice (out / "union.env") imports
  IO.FS.writeFile (out / "graph.json") (Json.arr graph).compress
  IO.println s!"Checked {proofs.size} proofs, reapplied at original types. Rejected {edges} missing and {edges} mistyped premises."

end CourseReplay
