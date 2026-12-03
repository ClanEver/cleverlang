/-
Gate 0, part 4: the "accelerate" step of define / accelerate / represent (docs/VISION.md), and why it leaves consistency alone.

The accelerated evaluator `denA` runs on a faster *representation* of values (`AVal`): naturals
in binary (`Bin`), U64 values as machine words (`UInt64`, a `BitVec 64`), and byte strings as
`ByteArray` buffers. `AVal.decode` says what each representation means as a reference `Val`.

An `Accelerator` replaces the evaluation of one definition *body* by a fast function. It is
keyed by the body itself (in the real kernel: the hash of the elaborated Core), never by the
name alone, so a user definition that happens to be called `u64.add` but means something
else is evaluated by its body. It carries its agreement proof (`agree`): the fast function
computes the meaning of the body, for every input, through `decode`.

Results:
* `decode_denA`: the accelerated evaluator computes the reference meaning (any table);
* `evAcc_eq_evRef`: as evaluators they are *equal*, so `check` with either accepts exactly
  the same proofs (`check_acc_eq_ref`);
* `consistent_acc`: consistency of the accelerated kernel is the *same* theorem
  `Gate0.consistent`, applied to `evAcc_sound`. No new consistency argument.
-/
import Gate0.Kernel

namespace Gate0

/-! ## Fast representations -/

inductive AVal where
  | nat (n : Bin)
  | w64 (x : UInt64)
  | bool (b : Bool)
  | unit
  | pair (a b : AVal)
  | list (vs : List AVal)
  | bytes (b : ByteArray)
  deriving Inhabited

mutual
/-- The meaning of a fast representation. -/
def AVal.decode : AVal → Val
  | .nat n => .nat n.val
  | .w64 x => .nat x.toNat
  | .bool b => .bool b
  | .unit => .unit
  | .pair a b => .pair a.decode b.decode
  | .list vs => .list (AVal.decodeList vs)
  | .bytes b => .list (b.data.toList.map (fun u => .nat u.toNat))
/-- `decode` on each element (structural, so the kernel can run it). -/
def AVal.decodeList : List AVal → List Val
  | [] => []
  | v :: vs => v.decode :: AVal.decodeList vs
end

@[simp] theorem AVal.decodeList_eq (vs : List AVal) : AVal.decodeList vs = vs.map AVal.decode := by
  induction vs with
  | nil => simp [AVal.decodeList]
  | cons v vs ih => simp [AVal.decodeList, ih]

namespace AVal

def toBin : AVal → Bin
  | .nat n => n
  | .w64 x => Bin.ofNat x.toNat
  | _ => []
def toBool : AVal → Bool
  | .bool b => b
  | _ => false
def fst : AVal → AVal
  | .pair a _ => a
  | _ => .unit
def snd : AVal → AVal
  | .pair _ b => b
  | _ => .unit
def toList : AVal → List AVal
  | .list vs => vs
  | .bytes b => b.data.toList.map (fun u => .nat (Bin.ofNat u.toNat))
  | _ => []

theorem val_toBin (v : AVal) : v.toBin.val = v.decode.toNat := by
  cases v <;> simp [toBin, decode, Val.toNat, Bin.val_ofNat]

theorem toBool_decode (v : AVal) : v.toBool = v.decode.toBool := by
  cases v <;> simp [toBool, decode, Val.toBool]

theorem fst_decode (v : AVal) : v.fst.decode = v.decode.fst := by
  cases v <;> simp [fst, decode, Val.fst]

theorem snd_decode (v : AVal) : v.snd.decode = v.decode.snd := by
  cases v <;> simp [snd, decode, Val.snd]

theorem toList_decode (v : AVal) : v.toList.map decode = v.decode.toList := by
  cases v <;> simp [toList, decode, Val.toList, Bin.val_ofNat]

end AVal

/-! ## The accelerated evaluator -/

abbrev AFns := String → AVal → AVal → AVal

/-- Mirrors `den` on the fast representation. -/
def denA (G : AFns) : Tm → (Nat → AVal) → AVal
  | .var i, ρ => ρ i
  | .lit n, _ => .nat (Bin.ofNat n)
  | .succ t, ρ => .nat (Bin.inc (denA G t ρ).toBin)
  | .natRec n z s, ρ =>
      natIter (denA G z ρ) (fun m r => denA G s (scons r (scons (.nat (Bin.ofNat m)) ρ)))
        (denA G n ρ).toBin.val
  | .tt, _ => .bool true
  | .ff, _ => .bool false
  | .ite c a b, ρ => if (denA G c ρ).toBool then denA G a ρ else denA G b ρ
  | .unit, _ => .unit
  | .pair a b, ρ => .pair (denA G a ρ) (denA G b ρ)
  | .fst p, ρ => (denA G p ρ).fst
  | .snd p, ρ => (denA G p ρ).snd
  | .nil _, _ => .list []
  | .cons h t, ρ => .list (denA G h ρ :: (denA G t ρ).toList)
  | .listRec l z s, ρ =>
      listIter (denA G z ρ) (fun h t r => denA G s (scons r (scons (.list t) (scons h ρ))))
        (denA G l ρ).toList
  | .call k a b, ρ => G k (denA G a ρ) (denA G b ρ)

theorem natIter_decode {zA : AVal} {sA : Nat → AVal → AVal} {s : Nat → Val → Val}
    (hs : ∀ m r, (sA m r).decode = s m r.decode) :
    ∀ n, (natIter zA sA n).decode = natIter zA.decode s n
  | 0 => rfl
  | n + 1 => by simp [hs, natIter_decode hs n]

theorem listIter_decode {zA : AVal} {sA : AVal → List AVal → AVal → AVal}
    {s : Val → List Val → Val → Val}
    (hs : ∀ h t r, (sA h t r).decode = s h.decode (t.map AVal.decode) r.decode) :
    ∀ l, (listIter zA sA l).decode = listIter zA.decode s (l.map AVal.decode)
  | [] => rfl
  | h :: t => by simp [hs, listIter_decode hs t]

theorem decode_scons (v : AVal) (ρ : Nat → AVal) :
    (fun i => (scons v ρ i).decode) = scons v.decode (fun i => (ρ i).decode) := by
  funext i; cases i <;> rfl

/-- The accelerated evaluator computes the reference semantics, given definitions that do. -/
theorem decode_denA (G : AFns) (F : Fns)
    (hG : ∀ k a b, (G k a b).decode = F k a.decode b.decode) (t : Tm) :
    ∀ ρ, (denA G t ρ).decode = den F t (fun i => (ρ i).decode) := by
  induction t with
  | var i => intro ρ; rfl
  | lit n => intro ρ; simp [denA, den, AVal.decode, Bin.val_ofNat]
  | succ t ih => intro ρ; simp [denA, den, AVal.decode, Bin.val_inc, AVal.val_toBin, ih]
  | natRec n z s ihn ihz ihs =>
    intro ρ
    simp only [denA, den, AVal.val_toBin, ihn, ← ihz]
    apply natIter_decode
    intro m r
    rw [ihs, decode_scons, decode_scons]
    simp [AVal.decode, Bin.val_ofNat]
  | tt => intro ρ; simp [denA, den, AVal.decode]
  | ff => intro ρ; simp [denA, den, AVal.decode]
  | ite c a b ihc iha ihb =>
    intro ρ; simp only [denA, den, AVal.toBool_decode, ihc]; split <;> simp [iha, ihb]
  | unit => intro ρ; simp [denA, den, AVal.decode]
  | pair a b iha ihb => intro ρ; simp [denA, den, AVal.decode, iha, ihb]
  | fst p ih => intro ρ; simp [denA, den, AVal.fst_decode, ih]
  | snd p ih => intro ρ; simp [denA, den, AVal.snd_decode, ih]
  | nil τ => intro ρ; simp [denA, den, AVal.decode]
  | cons h t ihh iht =>
    intro ρ; simp [denA, den, AVal.decode, ihh, ← iht, AVal.toList_decode]
  | listRec l z s ihl ihz ihs =>
    intro ρ
    simp only [denA, den]
    rw [← ihl, ← AVal.toList_decode, ← ihz]
    apply listIter_decode
    intro h t r
    rw [ihs, decode_scons, decode_scons, decode_scons]
    simp [AVal.decode]
  | call k a b iha ihb => intro ρ; simp [denA, den, hG, iha, ihb]

/-! ## Accelerators and the accelerated book -/

/-- One accelerated definition: its body (the key), a fast function, and the agreement
proof. The agreement is quantified over `F`, the meaning of the other definitions, so it
can only be proved for a body whose meaning does not depend on them (e.g. a call-free
body, as all of `Gate0.Std`'s are). -/
structure Accelerator where
  name : String
  body : Tm
  fast : AVal → AVal → AVal
  agree : ∀ (F : Fns) (a b : AVal), (fast a b).decode = den F body (env2 a.decode b.decode)

def aenv2 (a b : AVal) : Nat → AVal := scons b (scons a (fun _ => .unit))

theorem decode_aenv2 (a b : AVal) : (fun i => (aenv2 a b i).decode) = env2 a.decode b.decode := by
  funext i; rcases i with _ | _ | i <;> simp [aenv2, env2, junk, AVal.decode]

/-- The accelerated meaning of a book: an accelerated body runs its fast function; any other
body runs on `denA`. -/
def fnsA (T : List Accelerator) : Book → AFns
  | [] => fun _ _ _ => .unit
  | d :: ds => fun k a b =>
    if k = d.name then
      match T.find? (fun acc => acc.body == d.body) with
      | some acc => acc.fast a b
      | none => denA (fnsA T ds) d.body (aenv2 a b)
    else fnsA T ds k a b

theorem decode_fnsA (T : List Accelerator) (bk : Book) :
    ∀ k a b, (fnsA T bk k a b).decode = Book.fns bk k a.decode b.decode := by
  induction bk with
  | nil => intro k a b; simp [fnsA, Book.fns, AVal.decode]
  | cons d ds ih =>
    intro k a b
    simp only [fnsA, Book.fns]
    split
    · split
      · rename_i acc hacc
        have := List.find?_some hacc
        simp only [beq_iff_eq] at this
        rw [acc.agree (Book.fns ds), this]
      · rw [decode_denA _ _ ih, decode_aenv2]
    · exact ih k a b

/-- The accelerated evaluator. -/
def evAcc (T : List Accelerator) (bk : Book) (t : Tm) : Option Val :=
  if t.closedAt 0 then some (denA (fnsA T bk) t (fun _ => .unit)).decode else none

/-- **The accelerated evaluator equals the reference evaluator**, for any accelerator table. -/
theorem evAcc_eq_evRef (T : List Accelerator) (bk : Book) : evAcc T bk = evRef bk := by
  funext t
  simp only [evAcc, evRef]
  split
  · rw [decode_denA _ _ (decode_fnsA T bk)]
    have : (fun _ : Nat => AVal.unit.decode) = junk := by funext i; simp [AVal.decode, junk]
    rw [this]
  · rfl

theorem evAcc_sound (T : List Accelerator) (bk : Book) : EvSound bk (evAcc T bk) := by
  rw [evAcc_eq_evRef]; exact evRef_sound bk

/-- The accelerated kernel accepts exactly the proofs the reference kernel accepts. -/
theorem check_acc_eq_ref (T : List Accelerator) (bk : Book) :
    check bk (evAcc T bk) = check bk (evRef bk) := by
  rw [evAcc_eq_evRef]

/-- **Consistency of the accelerated kernel: the same theorem, unchanged.** -/
theorem consistent_acc (T : List Accelerator) (bk : Book) (hbk : bk.wf = true) (p : Prf) :
    check bk (evAcc T bk) [] [] p ≠ some .fls :=
  consistent bk hbk (evAcc T bk) (evAcc_sound T bk) p

/-! ## The accelerators for Nat (binary), U64 (machine words) and Bytes (buffers) -/

def toU64 (v : AVal) : UInt64 :=
  match v with
  | .w64 x => x
  | v => UInt64.ofNat v.toBin.val

theorem W_eq : W = 2 ^ 64 := rfl

theorem toNat_toU64 (v : AVal) : (toU64 v).toNat = v.decode.toNat % W := by
  cases v with
  | w64 x =>
    simp only [toU64, AVal.decode, Val.toNat_nat, W_eq]
    exact (Nat.mod_eq_of_lt x.toNat_lt).symm
  | _ => simp [toU64, AVal.val_toBin, W_eq]

def natAddAcc : Accelerator where
  name := "nat.add"
  body := natAddBody
  fast a b := .nat (Bin.add a.toBin b.toBin)
  agree F a b := by simp [den_natAddBody, AVal.decode, Bin.val_add, AVal.val_toBin]

def natMulAcc : Accelerator where
  name := "nat.mul"
  body := natMulBody
  fast a b := .nat (Bin.mul a.toBin b.toBin)
  agree F a b := by simp [den_natMulBody, AVal.decode, Bin.val_mul, AVal.val_toBin]

def u64AddAcc : Accelerator where
  name := "u64.add"
  body := u64AddBody
  fast a b := .w64 (toU64 a + toU64 b)
  agree F a b := by
    simp only [den_u64AddBody, AVal.decode, UInt64.toNat_add, toNat_toU64]
    rw [← W_eq, ← Nat.add_mod]

def u64MulAcc : Accelerator where
  name := "u64.mul"
  body := u64MulBody
  fast a b := .w64 (toU64 a * toU64 b)
  agree F a b := by
    simp only [den_u64MulBody, AVal.decode, UInt64.toNat_mul, toNat_toU64]
    rw [← W_eq, ← Nat.mul_mod]

/-- A value that is a byte (a nat below 256), as a `UInt8`. -/
def byte? : AVal → Option UInt8
  | .nat n => if n.val < 256 then some (UInt8.ofNat n.val) else none
  | .w64 x => if x.toNat < 256 then some (UInt8.ofNat x.toNat) else none
  | _ => none

/-- A list of bytes (or a buffer), as a buffer. -/
def bytes? (v : AVal) : Option ByteArray :=
  match v with
  | .bytes b => some b
  | .list vs => (vs.mapM byte?).map List.toByteArray
  | _ => none

theorem byte?_decode {v : AVal} {u : UInt8} (h : byte? v = some u) : v.decode = .nat u.toNat := by
  cases v <;> simp [byte?] at h
  all_goals
    obtain ⟨hlt, rfl⟩ := h
    simp [AVal.decode, Nat.mod_eq_of_lt hlt]

theorem mapM_byte? {vs : List AVal} {us : List UInt8} (h : vs.mapM byte? = some us) :
    vs.map AVal.decode = us.map (fun u => .nat u.toNat) := by
  induction vs generalizing us with
  | nil => simp at h; subst h; rfl
  | cons v vs ih =>
    rw [List.mapM_cons] at h
    cases hb : byte? v with
    | none => simp [hb] at h
    | some u =>
      cases hm : vs.mapM byte? with
      | none => simp [hb, hm] at h
      | some us' =>
        simp [hb, hm] at h; subst h
        simp [byte?_decode hb, ih hm]

theorem bytes?_decode {v : AVal} {b : ByteArray} (h : bytes? v = some b) :
    v.decode.toList = b.data.toList.map (fun u => .nat u.toNat) := by
  cases v <;> simp [bytes?] at h
  · rename_i vs
    obtain ⟨us, hus, rfl⟩ := h
    simp [AVal.decode, mapM_byte? hus]
  · subst h; simp [AVal.decode]

def bytesAppendAcc : Accelerator where
  name := "bytes.append"
  body := bytesAppendBody
  fast a b :=
    match bytes? a, bytes? b with
    | some x, some y => .bytes (x ++ y)
    | _, _ => .list (a.toList ++ b.toList)
  agree F a b := by
    rw [den_bytesAppendBody]
    split
    · rename_i x y hx hy
      simp [AVal.decode, bytes?_decode hx, bytes?_decode hy]
    · simp [AVal.decode, ← AVal.toList_decode]

def AVal.len : AVal → Nat
  | .list vs => vs.length
  | .bytes b => b.size
  | _ => 0

theorem AVal.len_decode (v : AVal) : v.len = v.decode.toList.length := by
  cases v with
  | bytes b =>
    simp only [AVal.len, AVal.decode, Val.toList_list, List.length_map, Array.length_toList]
    rfl
  | _ => simp [AVal.len, AVal.decode, Val.toList]

def bytesLengthAcc : Accelerator where
  name := "bytes.length"
  body := bytesLengthBody
  fast a _ := .nat (Bin.ofNat a.len)
  agree F a b := by simp [den_bytesLengthBody, AVal.decode, Bin.val_ofNat, AVal.len_decode]

/-- The accelerator table of the model. -/
def stdAccel : List Accelerator :=
  [natAddAcc, natMulAcc, u64AddAcc, u64MulAcc, bytesAppendAcc, bytesLengthAcc]

end Gate0
