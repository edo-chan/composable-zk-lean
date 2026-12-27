import Lean
open Lean Elab Command

-- Read “A ≈ B” as “every predicate of propositions that holds at A holds at B”.
-- Each statement expands this relation so the guest needs no imported definitions.
theorem leibnizRefl (A : Prop) (P : Prop → Prop) : P A → P A :=
  fun pa => pa

theorem leibnizSymm
    (refl : ∀ (A : Prop) (P : Prop → Prop), P A → P A)
    (A B : Prop) (ab : ∀ P : Prop → Prop, P A → P B) :
    ∀ P : Prop → Prop, P B → P A :=
  ab (fun X => ∀ P : Prop → Prop, P X → P A) (refl A)

theorem leibnizTrans
    (symm : ∀ (A B : Prop), (∀ P : Prop → Prop, P A → P B) → ∀ P : Prop → Prop, P B → P A)
    (A B C : Prop) (ab : ∀ P : Prop → Prop, P A → P B)
    (bc : ∀ P : Prop → Prop, P B → P C) :
    ∀ P : Prop → Prop, P A → P C :=
  symm A B ab (fun X => ∀ P : Prop → Prop, P X → P C) bc

#print axioms leibnizRefl
#print axioms leibnizSymm
#print axioms leibnizTrans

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
  for (s, name) in [(0, `leibnizRefl), (1, `leibnizSymm), (2, `leibnizTrans)] do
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
