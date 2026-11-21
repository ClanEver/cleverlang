import Clever.Core.Core
import Clever.Core.MapGen

/-!
# Clever.Kernel.Rec.CoreTy — Core types as the data kernel's translation reads them

Two functions on Core types shared by the translation (`Clever/Kernel/Rec/FromCore.lean`) and
the semantics it is proven to preserve (`Clever/Kernel/Rec/CoreSem.lean`):

* `tyEq`, structural equality. The derived `BEq` of `Ty` is the same function, but it is made by
  `partial` (`Ty` is a nested inductive), so it is opaque to proofs; the translation finds a
  datatype by its Core type, and the soundness proof needs `tyEq t t` (`tyEq_refl`).
* `eraseTyT`, `Clever.Core.Strings.eraseTy` (`String`, `Map` and `Set` are `Bytes`) written as
  a total function, for the same reason.
-/

namespace Clever.Kernel.Rec

open Clever.Core

mutual
/-- Structural equality of Core types. -/
def tyEq : Ty → Ty → Bool
  | .bool, .bool | .unit, .unit | .str, .str | .rawPtr, .rawPtr => true
  | .uint a, .uint b | .sint a, .sint b => decide (a = b)
  | .float a f, .float b g => decide (a = b) && f == g
  | .array e n, .array e' n' => tyEq e e' && n == n'
  | .record a, .record b => a == b
  | .vec a n, .vec b m => decide (a = b) && n == m
  | .slice a, .slice b | .buf a, .buf b => tyEq a b
  | .tuple as, .tuple bs => tysEq as bs
  | .adt n as, .adt m bs => n == m && tysEq as bs
  | .tvar a, .tvar b => a == b
  | _, _ => false
def tysEq : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => tyEq a b && tysEq as bs
  | _, _ => false
end

/-- `Clever.Core.Strings.eraseTy`, total. -/
def eraseTyT : Ty → Ty
  | .adt "std$Map" [k, v] =>
    if MapGen.wide (MapGen.tyText v) then .record (MapGen.wideRec (toString k) (MapGen.tyText v))
    else .buf .u8
  | .str | .adt "std$Set" _ => .buf .u8
  | .array e n => .array (eraseTyT e) n
  | .slice e => .slice (eraseTyT e)
  | .tuple ts => .tuple (ts.map eraseTyT)
  | .adt n as => .adt n (as.map eraseTyT)
  | .buf e => .buf (eraseTyT e)
  | t => t

mutual
theorem tyEq_refl : ∀ t : Ty, tyEq t t = true
  | .bool | .unit | .str | .rawPtr => rfl
  | .uint _ | .sint _ => by simp [tyEq]
  | .float _ _ => by simp [tyEq]
  | .array e _ => by simp [tyEq, tyEq_refl e]
  | .record _ => by simp [tyEq]
  | .vec _ _ => by simp [tyEq]
  | .slice e | .buf e => by simp [tyEq, tyEq_refl e]
  | .tuple ts => by simp [tyEq, tysEq_refl ts]
  | .adt _ ts => by simp [tyEq, tysEq_refl ts]
  | .tvar _ => by simp [tyEq]
theorem tysEq_refl : ∀ ts : List Ty, tysEq ts ts = true
  | [] => rfl
  | t :: ts => by simp [tysEq, tyEq_refl t, tysEq_refl ts]
end

mutual
theorem tyEq_sound : ∀ a b : Ty, tyEq a b = true → a = b
  | .bool, .bool, _ | .unit, .unit, _ | .str, .str, _ | .rawPtr, .rawPtr, _ => rfl
  | .uint _, .uint _, h | .sint _, .sint _, h => by simp [tyEq] at h; rw [h]
  | .float _ _, .float _ _, h => by simp [tyEq] at h; rw [h.1, h.2]
  | .array e n, .array e' n', h => by
    simp only [tyEq, Bool.and_eq_true, beq_iff_eq] at h; rw [tyEq_sound e e' h.1, h.2]
  | .record _, .record _, h => by simp [tyEq] at h; rw [h]
  | .vec _ _, .vec _ _, h => by simp [tyEq] at h; rw [h.1, h.2]
  | .slice a, .slice b, h => by simp only [tyEq] at h; rw [tyEq_sound a b h]
  | .buf a, .buf b, h => by simp only [tyEq] at h; rw [tyEq_sound a b h]
  | .tuple as, .tuple bs, h => by simp only [tyEq] at h; rw [tysEq_sound as bs h]
  | .adt n as, .adt m bs, h => by
    simp only [tyEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, tysEq_sound as bs h.2]
  | .tvar _, .tvar _, h => by simp [tyEq] at h; rw [h]
  | .bool, .uint _, h | .bool, .sint _, h | .bool, .float .., h | .bool, .unit, h
  | .bool, .array .., h | .bool, .record _, h | .bool, .vec .., h | .bool, .slice _, h
  | .bool, .tuple _, h | .bool, .adt .., h | .bool, .buf _, h | .bool, .tvar _, h
  | .bool, .str, h | .bool, .rawPtr, h => by simp [tyEq] at h
  | .uint _, .bool, h | .uint _, .sint _, h | .uint _, .float .., h | .uint _, .unit, h
  | .uint _, .array .., h | .uint _, .record _, h | .uint _, .vec .., h | .uint _, .slice _, h
  | .uint _, .tuple _, h | .uint _, .adt .., h | .uint _, .buf _, h | .uint _, .tvar _, h
  | .uint _, .str, h | .uint _, .rawPtr, h => by simp [tyEq] at h
  | .sint _, .bool, h | .sint _, .uint _, h | .sint _, .float .., h | .sint _, .unit, h
  | .sint _, .array .., h | .sint _, .record _, h | .sint _, .vec .., h | .sint _, .slice _, h
  | .sint _, .tuple _, h | .sint _, .adt .., h | .sint _, .buf _, h | .sint _, .tvar _, h
  | .sint _, .str, h | .sint _, .rawPtr, h => by simp [tyEq] at h
  | .float .., .bool, h | .float .., .uint _, h | .float .., .sint _, h | .float .., .unit, h
  | .float .., .array .., h | .float .., .record _, h | .float .., .vec .., h
  | .float .., .slice _, h | .float .., .tuple _, h | .float .., .adt .., h
  | .float .., .buf _, h | .float .., .tvar _, h | .float .., .str, h
  | .float .., .rawPtr, h => by simp [tyEq] at h
  | .unit, .bool, h | .unit, .uint _, h | .unit, .sint _, h | .unit, .float .., h
  | .unit, .array .., h | .unit, .record _, h | .unit, .vec .., h | .unit, .slice _, h
  | .unit, .tuple _, h | .unit, .adt .., h | .unit, .buf _, h | .unit, .tvar _, h
  | .unit, .str, h | .unit, .rawPtr, h => by simp [tyEq] at h
  | .array .., .bool, h | .array .., .uint _, h | .array .., .sint _, h
  | .array .., .float .., h | .array .., .unit, h | .array .., .record _, h
  | .array .., .vec .., h | .array .., .slice _, h | .array .., .tuple _, h
  | .array .., .adt .., h | .array .., .buf _, h | .array .., .tvar _, h | .array .., .str, h
  | .array .., .rawPtr, h => by simp [tyEq] at h
  | .record _, .bool, h | .record _, .uint _, h | .record _, .sint _, h
  | .record _, .float .., h | .record _, .unit, h | .record _, .array .., h
  | .record _, .vec .., h | .record _, .slice _, h | .record _, .tuple _, h
  | .record _, .adt .., h | .record _, .buf _, h | .record _, .tvar _, h | .record _, .str, h
  | .record _, .rawPtr, h => by simp [tyEq] at h
  | .vec .., .bool, h | .vec .., .uint _, h | .vec .., .sint _, h | .vec .., .float .., h
  | .vec .., .unit, h | .vec .., .array .., h | .vec .., .record _, h | .vec .., .slice _, h
  | .vec .., .tuple _, h | .vec .., .adt .., h | .vec .., .buf _, h | .vec .., .tvar _, h
  | .vec .., .str, h | .vec .., .rawPtr, h => by simp [tyEq] at h
  | .slice _, .bool, h | .slice _, .uint _, h | .slice _, .sint _, h
  | .slice _, .float .., h | .slice _, .unit, h | .slice _, .array .., h
  | .slice _, .record _, h | .slice _, .vec .., h | .slice _, .tuple _, h
  | .slice _, .adt .., h | .slice _, .buf _, h | .slice _, .tvar _, h | .slice _, .str, h
  | .slice _, .rawPtr, h => by simp [tyEq] at h
  | .tuple _, .bool, h | .tuple _, .uint _, h | .tuple _, .sint _, h
  | .tuple _, .float .., h | .tuple _, .unit, h | .tuple _, .array .., h
  | .tuple _, .record _, h | .tuple _, .vec .., h | .tuple _, .slice _, h
  | .tuple _, .adt .., h | .tuple _, .buf _, h | .tuple _, .tvar _, h | .tuple _, .str, h
  | .tuple _, .rawPtr, h => by simp [tyEq] at h
  | .adt .., .bool, h | .adt .., .uint _, h | .adt .., .sint _, h | .adt .., .float .., h
  | .adt .., .unit, h | .adt .., .array .., h | .adt .., .record _, h | .adt .., .vec .., h
  | .adt .., .slice _, h | .adt .., .tuple _, h | .adt .., .buf _, h | .adt .., .tvar _, h
  | .adt .., .str, h | .adt .., .rawPtr, h => by simp [tyEq] at h
  | .buf _, .bool, h | .buf _, .uint _, h | .buf _, .sint _, h | .buf _, .float .., h
  | .buf _, .unit, h | .buf _, .array .., h | .buf _, .record _, h | .buf _, .vec .., h
  | .buf _, .slice _, h | .buf _, .tuple _, h | .buf _, .adt .., h | .buf _, .tvar _, h
  | .buf _, .str, h | .buf _, .rawPtr, h => by simp [tyEq] at h
  | .tvar _, .bool, h | .tvar _, .uint _, h | .tvar _, .sint _, h | .tvar _, .float .., h
  | .tvar _, .unit, h | .tvar _, .array .., h | .tvar _, .record _, h | .tvar _, .vec .., h
  | .tvar _, .slice _, h | .tvar _, .tuple _, h | .tvar _, .adt .., h | .tvar _, .buf _, h
  | .tvar _, .str, h | .tvar _, .rawPtr, h => by simp [tyEq] at h
  | .str, .bool, h | .str, .uint _, h | .str, .sint _, h | .str, .float .., h
  | .str, .unit, h | .str, .array .., h | .str, .record _, h | .str, .vec .., h
  | .str, .slice _, h | .str, .tuple _, h | .str, .adt .., h | .str, .buf _, h
  | .str, .tvar _, h | .str, .rawPtr, h => by simp [tyEq] at h
  | .rawPtr, .bool, h | .rawPtr, .uint _, h | .rawPtr, .sint _, h | .rawPtr, .float .., h
  | .rawPtr, .unit, h | .rawPtr, .array .., h | .rawPtr, .record _, h | .rawPtr, .vec .., h
  | .rawPtr, .slice _, h | .rawPtr, .tuple _, h | .rawPtr, .adt .., h | .rawPtr, .buf _, h
  | .rawPtr, .tvar _, h | .rawPtr, .str, h => by simp [tyEq] at h
theorem tysEq_sound : ∀ as bs : List Ty, tysEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [tysEq, Bool.and_eq_true] at h; rw [tyEq_sound a b h.1, tysEq_sound as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tysEq] at h
end

theorem tyEq_iff (a b : Ty) : tyEq a b = true ↔ a = b :=
  ⟨tyEq_sound a b, fun h => h ▸ tyEq_refl a⟩

end Clever.Kernel.Rec
