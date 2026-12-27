import Lean
open Lean Elab Command

theorem chain (A B D : Prop) (f : A → B) (g : B → D) : A → D := by
  intro a
  exact g (f a)

theorem bob
    (alice : ∀ (A B D : Prop), (A → B) → (B → D) → A → D)
    (A B D E : Prop) (f : A → B) (g : B → D) (h : D → E) : A → E :=
  fun a => h (alice A B D f g a)

theorem carol
    (bob : ∀ (A B D E : Prop), (A → B) → (B → D) → (D → E) → A → E)
    (A B D E F : Prop) (f : A → B) (g : B → D) (h : D → E) (i : E → F) : A → F :=
  fun a => i (bob A B D E f g h a)

#print axioms chain
#print axioms bob
#print axioms carol
def nameBytes (n : Name) : Except String ByteArray := do
  match n with
  | .anonymous => return ⟨#[0]⟩
  | .str parent s =>
    let b := s.toUTF8
    if b.size == 0 || b.size > 64 || b.data.contains 0 then throw "unsupported name"
    return ByteArray.mk #[1] ++ (← nameBytes parent) ++ ByteArray.mk #[b.size.toUInt8] ++ b
  | .num parent k =>
    if k > 255 then throw "number out of range"
    return ByteArray.mk #[2] ++ (← nameBytes parent) ++ ByteArray.mk #[k.toUInt8]

partial def pack (e : Expr) : Except String ByteArray := do
  match e with
  | .bvar i =>
    if i > 63 then throw "index"
    return ⟨#[0, i.toUInt8]⟩
  | .sort .zero => return ⟨#[1]⟩
  | .app f a => return ByteArray.mk #[2] ++ (← pack f) ++ (← pack a)
  | .lam n t b .default => return ByteArray.mk #[3] ++ (← nameBytes n) ++ (← pack t) ++ (← pack b)
  | .forallE n t b .default => return ByteArray.mk #[4] ++ (← nameBytes n) ++ (← pack t) ++ (← pack b)
  | _ => throw s!"unsupported {repr e}"

run_cmd do
  let env ← getEnv
  let mut previous := mkSort .zero
  for (s, name) in [(0, `chain), (1, `bob), (2, `carol)] do
    let some (.thmInfo th) := env.find? name | throwError "missing {name}"
    let mut statement := th.type
    let mut conclusion := th.type
    if s != 0 then
      let .forallE binder premise result info := th.type | throwError "missing premise"
      unless premise == previous do throwError "different parent in {name}"
      if result.hasLooseBVars then throwError "dependent conclusion"
      -- Reuse the exact parent bytes, including Lean's generated binder names.
      statement := mkForall binder info previous result
      conclusion := result
    let .ok check := pack statement | throwError "unsupported type in {name}"
    let .ok claim := pack conclusion | throwError "unsupported result in {name}"
    let .ok term := pack th.value | throwError "unsupported witness in {name}"
    unless (env.addDeclCore 0 (.thmDecl {th with name := `checked, type := statement}) none true).isOk do
      throwError "kernel rejected {name}"
    unless term.size > 0 && term.size ≤ 1024 do throwError "invalid term length"
    let length := ByteArray.mk ((#[0,1,2,3] : Array Nat).map fun n => (term.size >>> (8*n)).toUInt8)
    IO.FS.writeBinFile s!"claim-{s}.bin" claim
    IO.FS.writeBinFile s!"check-{s}.bin" check
    IO.FS.writeBinFile s!"term-{s}.in" (length ++ term)
    logInfo m!"{name} checked, {check.size} type bytes, {claim.size} conclusion bytes, {term.size} proof bytes"
    previous := conclusion
