import Lean
open Lean Elab Command

theorem chain (A B D : Prop) (f : A → B) (g : B → D) : A → D := by
  intro a
  exact g (f a)

#print chain
#print axioms chain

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
  let some (.thmInfo th) := env.find? `chain | throwError "missing theorem"
  let val := th.value
  let badApp := val.replace fun e =>
    if e == mkApp (.bvar 2) (.bvar 0) then some (.bvar 0) else none
  let badType := val.replace fun e =>
    if e == mkApp (.bvar 1) (mkApp (.bvar 2) (.bvar 0)) then some (mkApp (.bvar 2) (.bvar 0)) else none
  let .ok claim := pack th.type | throwError "type: {repr th.type}"
  IO.FS.writeBinFile "claim.bin" claim
  for (nm,v) in [("valid",val),("wrongapp",badApp),("wrongtype",badType)] do
    let ok := (env.addDeclCore 0 (.thmDecl {th with name := `freshChain, value := v}) none true).isOk
    logInfo m!"{nm}, official host kernel acceptance = {ok}"
    unless ok == (nm == "valid") do throwError "unexpected verdict"
    let .ok witness := pack v | throwError "proof: {repr v}"
    IO.FS.writeBinFile s!"{nm}.raw" witness
