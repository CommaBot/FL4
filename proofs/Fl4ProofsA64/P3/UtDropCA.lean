/-
P3 (aarch64, A64-P3 Untyped; lead 04:55Z): **`UtDropG` derived** for a childless untyped (`utDropG_of`, RAM or device) and `UtDropC` for the childless RAM untyped being retyped (`utDropC_of`), with
the removed set `D = utDA p sb` (spec `delete_objects`' set).

The one placement fact behind most of it is `ut_jointA`: by `ObjAllocA` (J1) every joint object (P1 heap object,
typed-heap object, relation page, root pair, the idle-SC anchor) is off the untyped's block or inside its used
prefix, so all of its addresses are removed together.

Inputs: the unified record at concrete J5 / J7, A64 P1's decode facts (`DecPre`, `SysPlace`, the slot's cap), the
successful `ensure_no_children`, and the platform's IPA width `hn`.

Named premises:
* [J] `symL`: A64 P1's `SymL` (producer: the P1 completion wave).
* [S] `othT`, `othC`: B, another core's current thread and current SC are not in the retyped block.
-/
import Fl4ProofsA64.P3.UtDropTopA
import Fl4ProofsA64.P3.UtVsConvA
import Fl4ProofsA64.P3.UtIdleAllA
import Fl4ProofsA64.P3.CnodeCopyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

/-! ## Placement -/

/-- **A joint object is removed or kept as a whole** (module docstring). -/
theorem ut_jointA {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S} (hA : ObjAllocA (st := st) Z H OS s)
    {x p sb fi : U64} {dev : Bool} (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi dev) (hfi : fi.val ≤ 2 ^ sb.val)
    {D : Set ObjRef} (hD : ∀ z : U64, specPtr z ∈ D ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val)
    {q : U64} {bytes : Nat} (hj : JointObjectA Z H q bytes) {a b : U64}
    (a1 : q.val ≤ a.val) (a2 : a.val < q.val + bytes) (b1 : q.val ≤ b.val) (b2 : b.val < q.val + bytes)
    (ka : specPtr a ∉ D) : specPtr b ∉ D := fun hb => by
  refine ka ((hD a).2 ?_)
  have hb' := (hD b).1 hb
  rcases hA q bytes hj x hx p sb fi dev hc with o | o | o <;> omega

/-- A slot of a (sub-)typed heap lies in its object. -/
theorem ut_ownerA {th th' : TypedHeapA} {kb : U64} (P : PlaceA th kb) (sub : ∀ q k, th' q = some k → th q = some k)
    {y : U64} (h : IsSlotA th' y) : ∃ q k, th' q = some k ∧ q.val ≤ y.val ∧ y.val + 32 ≤ q.val + k.size := by
  obtain ⟨q, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := h
  · obtain ⟨k, hk, hj, hv⟩ := slotVA_of P (sub _ _ hr) (j := i) (by rw [cnode_size]; omega)
    have e : k = .cnode r := Option.some.inj (hk.symm.trans (sub _ _ hr))
    subst e
    exact ⟨q, _, hr, by omega, by omega⟩
  · obtain ⟨k, hk, hj, hv⟩ := tcb_slotV P (sub _ _ ht) hi
    have e : k = .tcb := Option.some.inj (hk.symm.trans (sub _ _ ht))
    subst e
    exact ⟨q, _, ht, by omega, by omega⟩

/-- A retained slot address is a slot of the dropped typed heap, when its owner is kept. -/
theorem ut_slotKeepA {th : TypedHeapA} {D : Set ObjRef} {y : U64} (h : IsSlotA th y)
    (keep : ∀ q k, th q = some k → q.val ≤ y.val → y.val + 32 ≤ q.val + k.size → specPtr q ∉ D)
    {kb : U64} (P : PlaceA th kb) : IsSlotA (dropThA D th) y := by
  obtain ⟨q, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := h
  · obtain ⟨k, hk, hj, hv⟩ := slotVA_of P hr (j := i) (by rw [cnode_size]; omega)
    have e : k = .cnode r := Option.some.inj (hk.symm.trans hr)
    subst e
    exact ⟨q, Or.inl ⟨r, dropThA_someA.2 ⟨keep q _ hr (by omega) (by omega), hr⟩, i, hi, rfl⟩⟩
  · obtain ⟨k, hk, hj, hv⟩ := tcb_slotV P ht hi
    have e : k = .tcb := Option.some.inj (hk.symm.trans ht)
    subst e
    exact ⟨q, Or.inr ⟨dropThA_someA.2 ⟨keep q _ ht (by omega) (by omega), ht⟩, i, hi, rfl⟩⟩

/-- An abstract slot's cap in the spec is related to the FL4 slot's. -/
theorem ut_absRelA {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (hR : StateRelA th mem σ) {sl : CslotPtr}
    (h : AbsSlotA th sl) : ∃ a, specCapAtA σ sl = some a ∧ CapRelA (capAtA mem (cslotAddrA sl)) a := by
  obtain ⟨q, e, hc | ⟨ht, i, hi, e2⟩⟩ := h
  · obtain ⟨cs, hk, hwf, hs⟩ := hR.cnode q _ hc
    obtain ⟨a, ha, hr⟩ := hs sl.2 rfl
    refine ⟨a, ?_, ?_⟩
    · unfold specCapAtA
      rw [e, hk]
      simp only [hwf, ↓reduceIte]
      exact ha
    · unfold cslotAddrA
      rw [e]
      exact hr
  · obtain ⟨x, hk, hs⟩ := hR.tcb q ht
    obtain ⟨a, ha, hr⟩ := hs i hi
    refine ⟨a, ?_, ?_⟩
    · unfold specCapAtA
      rw [e, hk, e2]
      exact ha
    · unfold cslotAddrA
      rw [e, e2, ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]
      exact hr

/-- A slot of a sub-typed heap is a slot of the typed heap. -/
theorem utSlot_subA {th th' : TypedHeapA} {kb : U64} (sub : ∀ q k, th' q = some k → th q = some k)
    (_ : PlaceA th kb) {y : U64} (h : IsSlotA th' y) : IsSlotA th y := by
  obtain ⟨q, ⟨r, hr, rest⟩ | ⟨ht, rest⟩⟩ := h
  · exact ⟨q, Or.inl ⟨r, sub _ _ hr, rest⟩⟩
  · exact ⟨q, Or.inr ⟨sub _ _ ht, rest⟩⟩

/-- An abstract slot whose address is retained belongs to a retained object. -/
theorem utAbs_keptA {Z : XSetsA} {H : Heap} {D : Set ObjRef} {kb : U64}
    (tj : ∀ q k, Z.th q = some k → JointObjectA Z H q k.size)
    (joint : ∀ (q : U64) (bytes : Nat), JointObjectA Z H q bytes → ∀ a b : U64, q.val ≤ a.val →
      a.val < q.val + bytes → q.val ≤ b.val → b.val < q.val + bytes → specPtr a ∉ D → specPtr b ∉ D)
    (P : PlaceA Z.th kb) {sl : CslotPtr} (h : AbsSlotA Z.th sl) (k : specPtr (cslotAddrA sl) ∉ D) : sl.1 ∉ D := by
  obtain ⟨q, e, hv⟩ := AbsSlotA.v P h
  obtain ⟨j, kd, hk, hj, hval⟩ : ∃ j, SlotVA Z.th (cslotAddrA sl) q j := by
    rcases hv with ⟨-, hv⟩ | ⟨-, i, -, -, hv⟩
    · exact ⟨_, hv⟩
    · exact ⟨_, hv⟩
  rw [e]
  exact joint q _ (tj q kd hk) (cslotAddrA sl) q (by omega) (by omega) (le_refl _) (by omega) k

/-- `SpNoOvA` as a bound. -/
theorem ut_spNoOvA {p : U64} {n : Nat} (hn : n < 64) (h : SpNoOvA p n) : (specPtr p).toNat + 2 ^ n ≤ 2 ^ 64 := by
  unfold SpNoOvA at h
  have hk : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  have h1 : (1 : Nat) ≤ 2 ^ n := Nat.one_le_two_pow
  have e1 : ((1 : BitVec 64) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt hk]
  have ha := (specPtr p).isLt
  generalize (1 : BitVec 64) <<< n = y at h e1
  by_contra hc
  have e2 : (specPtr p + y).toNat = (specPtr p).toNat + 2 ^ n - 2 ^ 64 := by
    rw [BitVec.toNat_add, e1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e3 : (specPtr p + y - 1).toNat = (specPtr p + y).toNat - 1 :=
    BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, e2]
      show 1 ≤ (specPtr p).toNat + 2 ^ n - 2 ^ 64
      omega)
  rw [BitVec.le_def, e3, e2] at h
  omega

/-- **A thread's IPC buffer lies, 1024 bytes of it, in one frame object**. -/
theorem utBuf_addrA {H : Heap} {s : S} (hH : HeapOK H) {t w : U64} {rcv : Bool}
    (hF : ∀ ptr size rights x1 x2 x3 x4, capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 →
      FrObj H ptr size)
    (hbc : BufCap (capA st s (sbWordA t))) (hl : msg.lookup_ipc_buffer st s rcv t = ok w) (hw : w ≠ 0#u64)
    (hal : (L.mem s (ibWordA t)).val % 1024 = 0) :
    ∃ ptr bits, H ptr = some (.other bits) ∧ ptr.val ≤ w.val ∧ w.val + 1024 ≤ ptr.val + 2 ^ bits ∧
      ptr.val + 2 ^ bits ≤ 2 ^ 64 := by
  have hs : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  unfold msg.lookup_ipc_buffer at hl
  rw [ipc_buffer_word, bind_ok, hs, bind_ok, capA_eq, bind_ok] at hl
  rcases hbc with hn | ⟨ptr, size, rights, x1, x2, x3, x4, hc⟩
  · rw [hn] at hl
    exact absurd (okinj hl).symm hw
  have hobj := hF ptr size rights x1 x2 x3 x4 hc
  rw [hc] at hl
  simp only [Bool.false_eq_true, ↓reduceIte] at hl
  obtain ⟨bits, hbits⟩ : ∃ bits, size.bits = ok bits := by
    cases size <;> exact ⟨_, rfl⟩
  have hqH := hobj bits hbits
  have hfit := hH.fits ptr _ hqH
  simp only [HKind.bits] at hfit
  have h30 : bits.val < 31 ∧ 10 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  have addr : ∀ r : Result U64, (do
        let bits ← capability.FrameSize.bits size
        let i ← lift (bits &&& 63#u64)
        let i1 ← 1#u64 <<< i
        let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
        let i3 ← lift (L.mem s (ibWordA t) &&& i2)
        ok (core.num.U64.wrapping_add ptr i3)) = r → r = ok w →
      ptr.val ≤ w.val ∧ w.val + 1024 ≤ ptr.val + 2 ^ bits.val := by
    intro r hr hrw
    rw [hrw] at hr
    have h63 : (bits &&& 63#u64).val = bits.val := by
      rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨i1, e1, h1⟩ : ∃ i1 : U64, (1#u64 <<< (bits &&& 63#u64) : Result U64) = ok i1 ∧ i1.val = 2 ^ bits.val := by
      have : (1#u64 <<< (bits &&& 63#u64) : Result U64) ⦃ z => z.val = 2 ^ bits.val ⦄ := by
        step as ⟨z, hz1, hz2⟩
        rw [h63] at hz1
        have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        simpa [Nat.shiftLeft_eq, U64.size_def, U64.numBits, Nat.mod_eq_of_lt hlt] using hz1
      exact spec_exists_dut this
    rw [hbits, bind_ok] at hr
    simp only [lift, bind_ok] at hr
    rw [e1, bind_ok] at hr
    have e := congrArg UScalar.val (okinj hr)
    have hpos : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
    have hm : (core.num.U64.wrapping_sub i1 1#u64).val = 2 ^ bits.val - 1 := by
      have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have h1v : (1#u64 : U64).val = 1 := rfl
      have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [core.num.U64.wrapping_sub_val_eq, h1, h1v, hsz]
      omega
    have ha : (L.mem s (ibWordA t) &&& core.num.U64.wrapping_sub i1 1#u64).val =
        (L.mem s (ibWordA t)).val % 2 ^ bits.val := by
      rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 1024 ∣ 2 ^ bits.val := by
      rw [show (1024 : Nat) = 2 ^ 10 by norm_num]
      exact Nat.pow_dvd_pow 2 h30.2
    have hmod : (L.mem s (ibWordA t)).val % 2 ^ bits.val % 1024 = 0 := by
      rw [Nat.mod_mod_of_dvd _ hdvd, hal]
    have hlt : (L.mem s (ibWordA t)).val % 2 ^ bits.val < 2 ^ bits.val := Nat.mod_lt _ hpos
    have hle : (L.mem s (ibWordA t)).val % 2 ^ bits.val + 1024 ≤ 2 ^ bits.val := by
      obtain ⟨c, hc'⟩ := hdvd
      have g := Nat.div_add_mod ((L.mem s (ibWordA t)).val % 2 ^ bits.val) 1024
      rw [hmod] at g
      omega
    rw [wa_valP, ha, Nat.mod_eq_of_lt (by omega)] at e
    omega
  have hin : ptr.val ≤ w.val ∧ w.val + 1024 ≤ ptr.val + 2 ^ bits.val := by
    split at hl
    · exact addr _ rfl hl
    · split at hl
      · exact absurd (okinj hl).symm hw
      · split at hl
        · exact addr _ rfl hl
        · exact absurd (okinj hl).symm hw
  exact ⟨ptr, bits.val, hqH, hin.1, hin.2, hfit⟩

/-! ## The derivation -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {p sb fi : U64}

set_option maxHeartbeats 2000000 in
/-- **`UtDropG` at a childless untyped**, RAM or device: from the region's `DropOK`, `RegionIn`, and its distance
from the state block and the idle area. -/
theorem utDropG_of {dev : Bool}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi dev)
    (hcx : capA st s x = .Untyped p sb fi dev)
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (DK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Z.Cs s)
    (hRin : RegionIn H p.val (p.val + 2 ^ sb.val))
    (hks : (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val)
    (hio : ie ≤ p.val ∨ p.val + 2 ^ sb.val ≤ ia)
    (hact : L.actionW s = 0#u64)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) :
    UtDropG st (utDA p sb.val) Z H OS Ac N E Rp Bf stack nA s σ m p sb fi := by
  obtain ⟨-, h47, hfi⟩ := R.utv
  have hsb : sb.val < 64 := by omega
  have hH : HeapOK H := R.heap
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have htr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hrev : obj.Slot.revocable st x s = ok true := R.stz.1.2.1 x R.src (by rw [hcx]; rfl)
  have hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y x := cdt.ensure_no_children.noDesc R.os htr R.src hcx hrev he
  have hnk : ∀ c ∈ OS, RngKeyA (capA st s c) →
      ¬ (p.val ≤ (ptrA (capA st s c)).val ∧ (ptrA (capA st s c)).val < p.val + 2 ^ sb.val) :=
    cdt.ensure_no_children.noKey R.os htr.utRangeOrd R.stz.1.2.1 R.src hcx he
  have P3 : PlaceA Z.th (L.ksb s) := J.j.1.place
  -- the slot's block under `specPtr`
  have hxs : IsSlotA Z.th x := by
    by_contra h
    rw [hnul x R.src h] at hcx
    cases hcx
  have hwf : SpNoOvA p sb.val := by
    obtain ⟨sl, habs, esl⟩ := IsSlotA.absA P3 hxs
    obtain ⟨ac, -, hr⟩ := ut_absRelA J.j.1.st habs
    have e : capAtA (L.mem s) (cslotAddrA sl) = capA st s x := by rw [esl]; rfl
    have h1 := hr.1
    rw [e, hcx] at h1
    exact h1
  have hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64 := ut_spNoOvA hsb hwf
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 :=
    al_fit R.utv.1 (by omega) p.bv.isLt
  have hD : ∀ z : U64, specPtr z ∈ utDA p sb.val ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val :=
    utD_memA hsb hpfit hsp
  have hbr := utD_bridgeA (H := H) hsb hpfit hsp hRin
  -- the state block is off the untyped
  have ksKeep : ∀ b : U64, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + 788736 → specPtr b ∉ utDA p sb.val := by
    intro b h1 h2 hb
    have := (hD b).1 hb
    omega
  -- objects removed or kept as a whole
  have joint : ∀ (q : U64) (bytes : Nat), JointObjectA Z H q bytes → ∀ a b : U64, q.val ≤ a.val →
      a.val < q.val + bytes → q.val ≤ b.val → b.val < q.val + bytes → specPtr a ∉ utDA p sb.val →
      specPtr b ∉ utDA p sb.val := fun q bytes hj a b a1 a2 b1 b2 ka =>
    ut_jointA J.objAlloc R.src hcx hfi hD hj a1 a2 b1 b2 ka
  have hj : ∀ q k, H q = some k → JointObjectA Z H q (2 ^ k.bits) := fun q k h =>
    Or.inr (Or.inr (Or.inr ⟨k, h, rfl⟩))
  have tj : ∀ q k, Z.th q = some k → JointObjectA Z H q k.size := fun q k h =>
    Or.inr (Or.inr (Or.inl ⟨k, h, rfl⟩))
  have keepH : ∀ q k, H q = some k → ∀ b : U64, q.val ≤ b.val → b.val < q.val + 2 ^ k.bits →
      specPtr b ∉ utDA p sb.val → dropHA (utDA p sb.val) H q = some k := by
    intro q k h b h1 h2 kb
    have hpos : 0 < 2 ^ k.bits := Nat.two_pow_pos _
    exact dropHA_someA.2 ⟨joint q _ (hj q k h) b q h1 h2 (le_refl _) (by omega) kb, h⟩
  have omegaKeep : ∀ b : U64, b ∈ H.omega → specPtr b ∉ utDA p sb.val → b ∈ (dropHA (utDA p sb.val) H).omega := by
    rintro b ⟨al, q, k, h, hk, hin⟩ kb
    exact ⟨al, q, k, keepH q k h b hin.1 hin.2 kb, hk, hin⟩
  have frameSub : ∀ b, b ∈ (dropHA (utDA p sb.val) H).frame → b ∈ H.frame := by
    rintro b ⟨al, q, k, h, rest⟩
    exact ⟨al, q, k, (dropHA_someA.1 h).2, rest⟩
  -- slots
  have thSub : ∀ q k, dropThA (utDA p sb.val) Z.th q = some k → Z.th q = some k :=
    fun q k h => (dropThA_someA.1 h).2
  have slotOff : ∀ y, IsSlotA (dropThA (utDA p sb.val) Z.th) y → specPtr y ∉ utDA p sb.val := by
    intro y hy
    obtain ⟨q, k, hq, h1, h2⟩ := ut_ownerA P3 thSub hy
    obtain ⟨kq, hq'⟩ := dropThA_someA.1 hq
    exact joint q _ (tj q k hq') q y (le_refl _) (by omega) h1 (by omega) kq
  have slotKeep : ∀ y, IsSlotA Z.th y → specPtr y ∉ utDA p sb.val → IsSlotA (dropThA (utDA p sb.val) Z.th) y :=
    fun y hy ky => ut_slotKeepA hy (fun q k hq h1 h2 =>
      joint q _ (tj q k hq) y q h1 (by omega) (le_refl _) (by omega) ky) P3
  have hfit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64 := J.j.1.ksFit
  have hoff : p.val + 2 ^ sb.val ≤ (L.ksb s).val ∨ (L.ksb s).val + 223488 ≤ p.val := by
    rcases hks with g | g
    · exact Or.inr (by omega)
    · exact Or.inl g
  have goneR : ∀ y ∈ OS, p.val ≤ y.val → y.val < p.val + 2 ^ sb.val → capA st s y = .Null :=
    utClos_goneNullA htr.ut R.cz R.src hcx hnd hfit hoff
  have goneNull : ∀ y ∈ OS, specPtr y ∈ utDA p sb.val → capA st s y = .Null := fun y hy h =>
    goneR y hy ((hD y).1 h).1 ((hD y).1 h).2
  have nonnull : ∀ y ∈ OS, capA st s y ≠ .Null → y ∈ dropSetA (utDA p sb.val) OS := fun y hy h =>
    ⟨hy, fun hd => h (goneNull y hy hd)⟩
  have nkD : ∀ c ∈ OS, RngKeyA (capA st s c) → specPtr (ptrA (capA st s c)) ∉ utDA p sb.val := fun c hc k hd =>
    hnk c hc k ((hD _).1 hd)
  have key : ∀ y ∈ OS, ∀ (c : capability.Cap) (t : U64), capA st s y = c → RngKeyA c → ptrA c = t →
      specPtr t ∉ utDA p sb.val := by
    intro y hy c t hc k e
    have := nkD y hy (by rw [hc]; exact k)
    rwa [hc, e] at this
  have kPool : ∀ y ∈ OS, ∀ t b, capA st s y = .AsidPool t b → specPtr t ∉ utDA p sb.val := fun y hy t b hc =>
    key y hy _ t hc (RngKeyA.ap _ _) (ptrA_ap _ _)
  have kPT : ∀ y ∈ OS, ∀ t mp asid va, capA st s y = .PageTable t mp asid va → specPtr t ∉ utDA p sb.val :=
    fun y hy t mp asid va hc => key y hy _ t hc (RngKeyA.pt _ _ _ _) (ptrA_pt _ _ _ _)
  have kPml : ∀ y ∈ OS, ∀ t mp asid, capA st s y = .Pml4 t mp asid → specPtr t ∉ utDA p sb.val :=
    fun y hy t mp asid hc => key y hy _ t hc (RngKeyA.pml4 _ _ _) (ptrA_pml4 _ _ _)
  have kEpt : ∀ y ∈ OS, ∀ t l mp asid va, capA st s y = .Ept t l mp asid va → specPtr t ∉ utDA p sb.val :=
    fun y hy t l mp asid va hc => key y hy _ t hc (RngKeyA.ept _ _ _ _ _) (ptrA_ept _ _ _ _ _)
  have kHv : ∀ y ∈ OS, ∀ t mp asid, capA st s y = .HighVSpace t mp asid → specPtr t ∉ utDA p sb.val :=
    fun y hy t mp asid hc => key y hy _ t hc (RngKeyA.hv _ _ _) (ptrA_hv _ _ _)
  have kVc : ∀ y ∈ OS, ∀ v, capA st s y = .Vcpu v → specPtr v ∉ utDA p sb.val := fun y hy v hc =>
    key y hy _ v hc (RngKeyA.vcpu _) (ptrA_vcpu _)
  -- J7
  obtain ⟨Pt, Ub7, vr, pool, armc, capc, vcc, frd, hic, sched, apart, frub, alub, vcub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2, kt, ktab, hkl⟩ :=
    J.j7
  have hVs : UtVsClosA (utDA p sb.val) Z.Pp Z.S1 Z.Y Z.X Z.T2 Z.Sh2 (L.mem s) (L.ksb s) σ := by
    refine utVsClos_of_r2A r2 J.j.1.vs J.j.1.ext hn ?_
    intro y hy t h
    rcases h with ⟨b, hc⟩ | ⟨mp, asd, v, hc⟩ | ⟨mp, asd, hc⟩ | ⟨l, mp, asd, v, hc⟩ | ⟨mp, asd, hc⟩
    · exact kPool y hy _ _ hc
    · exact kPT y hy _ _ _ _ hc
    · exact kPml y hy _ _ _ hc
    · exact kEpt y hy _ _ _ _ _ hc
    · exact kHv y hy _ _ _ hc
  -- current objects
  have hcpu : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have hcsc : L.cscW s ∈ H.scs := by
    rw [J.scs]
    exact J.j.1.cscC _ hcpu
  have cur := utClos_curA DK hbr J.sq hcsc
  have curT : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val := by
    intro c hc
    by_cases e : c = L.cpu s
    · rw [e]; exact cur.1
    · exact othT c hc e
  have curC : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val := by
    intro c hc
    by_cases e : c = L.cpu s
    · rw [e]; exact cur.2.1
    · exact othC c hc e
  have idl := utIdleAll_dropA J.idleAll (D := utDA p sb.val) (p := p) (sb := sb)
    hio (fun z hz => (hD z).1 hz)
  have anchor : idleScPtr ∉ utDA p sb.val := by
    intro h
    have e : specPtr (fl4Ptr idleScPtr) = idleScPtr := specPtr_fl4Ptr _
    rw [← e] at h
    have h' := (hD _).1 h
    rcases J.idleAnchor x R.src p sb fi dev hcx with g | g <;> omega
  have irqSlot := utClos_irqA (p := p) hsb hpfit hsp hfit hoff
  have hTc : Z.T = H.tcbs := J.tcbs.symm
  have hCc : Z.C = H.scs := J.scs.symm
  have hrpH : ∀ r ∈ Rp, H r = some .reply := J.utIpc.reply
  have queues := utClos_queuesA DK hbr J.sq
  -- the ASID table
  have tpool := hVs.tpool
  have poolK : ∀ i, L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64 →
      specPtr (L.mem s (wa (L.ksb s) (AtOff i))) ∉ utDA p sb.val := by
    intro i hne
    have h0 := pool i
    rw [vspace.asid_table.eq] at h0
    obtain ⟨y, hy, b, hc⟩ := (WP.spec_ok _).1 h0 hne
    exact kPool y hy _ _ hc
  refine
    { dropOK := DK
      regionIn := hRin
      heapB := ?heapB
      slotsB := ?slotsB
      vsClos := hVs
      tbl := ?tbl
      gone := ?gone
      cdt := ?cdt
      par := ?par
      anchor := anchor
      tcbSc := ?tcbSc
      irqSlot := irqSlot
      idleT := idl.1
      idleC := idl.2.1
      curT := curT
      curC := curC
      noCap := utClos_noCapA hsb hpfit hsp hsub hnk
      nkey := nkD
      pmlN := fun y hy q mp asd hc => kPml y (hsub y (utSlot_subA thSub P3 hy)) _ _ _ hc
      eptN := fun y hy q l mp asd va hc => kEpt y (hsub y (utSlot_subA thSub P3 hy)) _ _ _ _ _ hc
      hvN := fun y hy q mp asd hc => kHv y (hsub y (utSlot_subA thSub P3 hy)) _ _ _ hc
      spec := utClos_specA DK hbr hTc hCc rfl J.sq J.sr J.scCov anchor
      queues := queues.1
      releases := queues.2
      curW := cur.1
      act := ?act
      refills := J.sinv.rpos
      ren := ?ren
      live := ?live
      recvReply := ?recvReply
      bound := ?bound
      stackKept := ?stackKept
      links := ?links
      yieldTo := ?yieldTo
      yieldFrom := ?yieldFrom
      bufPlace := ?bufPlace
      bufCover := ?bufCover
      curThread := ?curThread
      curSc := ?curSc
      idleThread := ?idleThread
      irqNode := ?irqNode
      idleOf := idl.2.2
      whole := ?whole
      dead := utClos_deadA goneNull
      asidPools := ?asidPools
      unmObj := ?unmObj
      poolWords := ?poolWords
      nullSlots := ?nullSlots
      slotOff := slotOff
      own := fun y _ ky hy => slotKeep y hy ky
      restr := ?restr
      kinds := ?kinds
      frames := ?frames
      arm := ?arm
      omega := ?omega
      vcpuN := fun y hy v hc => kVc y hy.1 v hc
      pages := ?pages }
  case heapB =>
    funext q
    unfold Heap.drop dropHA
    cases hq : H q with
    | none => split_ifs <;> rfl
    | some k =>
      have h := hbr q k hq
      by_cases hR : RegionD H p.val (p.val + 2 ^ sb.val) q
      · rw [ite_eq_left hR, ite_eq_left (h.2 hR)]
      · rw [ite_eq_right hR, ite_eq_right (fun d => hR (h.1 d))]
  case slotsB =>
    have SP := armc.case.slot
    ext y
    refine and_congr_right fun hy => ?_
    obtain ⟨-, q, k, hq, h1, h2, -, -⟩ := SP y hy
    constructor
    · intro h hd
      have := (hD y).1 hd
      omega
    · intro ky
      by_contra hc
      have hky := (not_congr (hD y)).1 ky
      have kq := keepH q k hq y h1 (by omega) ky
      have hlt : y.val < p.val := by omega
      have kp : specPtr p ∈ utDA p sb.val := (hD p).2 ⟨le_refl _, by have := Nat.two_pow_pos sb.val; omega⟩
      have hp1 : p.val < q.val + 2 ^ k.bits := by omega
      exact joint q _ (hj q k hq) y p h1 (by omega) (by omega) hp1 ky kp
  case tbl =>
    intro o h1 h2 h8 hne
    have hi128 : (o.val - 772352) / 8 < 128 := by omega
    let hi : U64 := ⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩
    have hiv : hi.val = (o.val - 772352) / 8 := by
      show (BitVec.ofNat 64 ((o.val - 772352) / 8)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have e : atAF (L.ksb s) hi = wa (L.ksb s) o := by
      unfold atAF
      congr 1
      apply UScalar.eq_of_val_eq
      have e8 : (8#u64 : U64).val = 8 := rfl
      have e7 : (772352#u64 : U64).val = 772352 := rfl
      rw [wa_valP, core.num.U64.wrapping_mul_val_eq, hiv, e7, e8]
      have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [hsz]
      omega
    rw [← e] at hne ⊢
    exact tpool hi (by omega) hne
  case gone =>
    intro y hy h1 h2
    by_contra hc
    exact h2 (slotKeep y h1 (nonnull y hy hc).2)
  case cdt =>
    refine (utClos_linksCdtA (lo := p.val) (hi := p.val + 2 ^ sb.val) J.j.1.cdt ?_ ?_).1
    · exact fun y hy h1 h2 => goneR y (hsub y hy) h1 h2
    · intro sl h hd
      exact (hD _).1 (by_contra fun k => (utAbs_keptA tj joint P3 h k) hd)
  case par =>
    refine (utClos_linksCdtA (lo := p.val) (hi := p.val + 2 ^ sb.val) J.j.1.cdt ?_ ?_).2
    · exact fun y hy h1 h2 => goneR y (hsub y hy) h1 h2
    · intro sl h hd
      exact (hD _).1 (by_contra fun k => (utAbs_keptA tj joint P3 h k) hd)
  case tcbSc =>
    intro t ht
    rw [hTc] at ht
    intro _
    exact utClos_scA DK hbr J.sys.ent.bxi t ht
  case act =>
    intro u hu _
    have h := J.j.1.sch.act
    rw [hu, hact] at h
    simp [actOfA] at h
  case ren =>
    intro c _ e
    have h : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC)) := by
      rw [J.j.1.sch.core]
      exact J.j.1.sch.idleScOf _ hcpu
    rw [e, h]
    exact idl.2.1 _ hcpu
  case live =>
    intro t ht h
    rw [hTc] at ht
    exact utClos_liveA DK hbr t ht h
  case recvReply =>
    intro t ht _
    rw [hTc] at ht
    exact utClos_recvA DK hbr J.sys.ent.bxi t ht
  case bound =>
    intro q hq kq h
    rw [hTc] at h
    exact utClos_ntfnBoundA DK hbr q (J.utIpc.ntfn q hq) kq h
  case stackKept =>
    have h := J.reply
    have h' := J.sr.scr
    rw [hCc] at h h' ⊢
    exact utClos_stackA DK hbr J.sys.sysl.vr hrpH h h'
  case links =>
    intro r hr kr w hw hwR
    exact utClos_linksA DK hbr r (hrpH r hr) kr w hw (hrpH w hwR)
  case yieldTo =>
    intro t ht kt' h
    rw [hTc] at ht
    rw [hCc] at h
    exact utClos_yieldToA DK hbr t ht kt' h
  case yieldFrom =>
    have h := J.yieldRel
    rw [hTc, hCc] at h
    rw [hCc]
    exact utClos_yieldFromA DK hbr h
  case bufPlace =>
    rintro b ⟨bp, hbp, k, hk, rfl⟩ q len hq h1 h2
    exact joint q _ (tj q _ hq) _ q h1 h2 (le_refl _) (by show q.val < q.val + len; omega) (hbp.2 k hk)
  case bufCover =>
    intro t ht kt' w hl hw k hk
    rw [hTc] at ht
    have htH : H t = some .tcb := ht
    have htf := hH.fits t _ htH
    have hsbS : sbWordA t = slotIdx t layout.tcb.SLOT_BUFFER := by
      simp [sbWordA, slotIdx, layout.tcb.SLOT_BUFFER, layout.cte.SIZE]
    have hsbi : (layout.tcb.SLOT_BUFFER : U64).val < 7 := by simp [layout.tcb.SLOT_BUFFER]
    have hsbO : sbWordA t ∈ OS := by
      rw [hsbS]
      exact armc.case.ts t ht _ hsbi
    have hbc : BufCap (capA st s (sbWordA t)) := J.sys.sysl.bh _ hsbO ⟨t, ht, rfl⟩
    have hsbK : sbWordA t ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
      refine ⟨hsbO, ?_⟩
      obtain ⟨-, q, kd, hq, h1, h2, -, -⟩ := armc.case.slot _ hsbO
      have hnR : ¬ RegionD H p.val (p.val + 2 ^ sb.val) t := fun h => kt' ((hbr t _ htH).2 h)
      have hout : t.val + 2 ^ HKind.tcb.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
        unfold RegionD MeetsR at hnR
        rw [htH] at hnR
        simp only [Option.elim] at hnR
        have hpos : 0 < 2 ^ sb.val := Nat.two_pow_pos _
        have hpos' : 0 < 2 ^ HKind.tcb.bits := Nat.two_pow_pos _
        omega
      have hbits : 224 ≤ 2 ^ HKind.tcb.bits := by simp [HKind.bits]
      have hv : (sbWordA t).val = t.val + 32 * (layout.tcb.SLOT_BUFFER : U64).val := by
        rw [hsbS]
        unfold slotIdx
        have e32 : (32#u64 : U64).val = 32 := rfl
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e32, hsz]
        omega
      omega
    have main : ∀ rcv, msg.lookup_ipc_buffer st s rcv t = ok w → specPtr (bufW w k) ∉ utDA p sb.val := by
      intro rcv hl'
      have kw : specPtr w ∉ utDA p sb.val :=
        utClos_bufA hH R.fr htr.ut R.src hcx hnd hsb hpfit hsp hsbK hbc hl' hw
      obtain ⟨ptr, b, hq, h1, h2, h3⟩ := utBuf_addrA hH (fun ptr size rights x1 x2 x3 x4 hc =>
        R.fr _ hsbO ptr size rights x1 x2 x3 x4 hc) hbc hl' hw (J.sys.sysl.ipc t ht)
      have hv : (bufW w k).val = w.val + 8 * k.val := by
        unfold bufW
        have e8 : (8#u64 : U64).val = 8 := rfl
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e8, hsz]
        omega
      exact joint ptr _ (hj ptr _ hq) w _ h1 (by simp only [HKind.bits]; omega) (by omega)
        (by simp only [HKind.bits]; omega) kw
    rcases hl with h | h
    · exact main _ h
    · exact main _ h
  case curThread =>
    have h := J.j.1.sch
    rw [← h.cur, h.core, h.curOfW _ hcpu]
    exact curT _ hcpu
  case curSc =>
    have h := J.j.1.sch
    rw [← h.csc, h.core, h.curScOfW _ hcpu]
    unfold scRenA
    split_ifs
    · exact anchor
    · exact curC _ hcpu
  case idleThread =>
    rw [J.j.1.sch.idle]
    exact cur.2.2.1
  case irqNode =>
    intro irq hirq
    have h5 : irq.toNat < 5376 := hirq
    let i : U64 := ⟨BitVec.ofNat 64 irq.toNat⟩
    have hiv : i.val = irq.toNat := by
      show (BitVec.ofNat 64 irq.toNat).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have e : BitVec.ofNat 13 i.val = irq := by
      rw [hiv]
      refine BitVec.eq_of_toNat_eq (n := 13) ?_
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt (w := 13) irq)
    rw [← e, J.j.1.irq.node i (by omega)]
    exact irqSlot i (by omega)
  case whole =>
    intro q z hq hd b h1 h2
    by_contra kb
    have hpos : 0 < 2 ^ z := Nat.two_pow_pos _
    exact joint q _ (hj q _ hq) b q h1 h2 (le_refl _) (by simp only [HKind.bits]; omega) kb hd
  case asidPools =>
    intro i q hq
    let hi : U64 := ⟨BitVec.ofNat 64 i.toNat⟩
    have hlt : i.toNat < 128 := i.isLt
    have hiv : hi.val = i.toNat := by
      show (BitVec.ofNat 64 i.toNat).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have e : BitVec.ofNat 7 hi.val = i := by
      rw [hiv]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h := J.j.1.vs.table hi (by omega)
    rw [e, hq] at h
    unfold optPtrA at h
    split_ifs at h with h0
    rw [specPtr_inj (Option.some.inj h)]
    exact tpool hi (by omega) h0
  case unmObj =>
    intro u hu q h
    rcases h with ⟨asd, va, hc⟩ | ⟨asd, hc⟩ | ⟨asd, va, hc⟩ | ⟨asd, hc⟩
    · exact kPT u hu.1 _ _ _ _ hc
    · exact kPml u hu.1 _ _ _ hc
    · exact kEpt u hu.1 _ _ _ _ _ hc
    · exact kHv u hu.1 _ _ _ hc
  case poolWords =>
    intro i
    rw [vspace.asid_table.eq]
    refine (WP.spec_ok _).2 fun hne asid q k hq hin => ?_
    have h0 := armc.case.pobj i
    rw [vspace.asid_table.eq] at h0
    have hp12 := (WP.spec_ok _).1 h0 hne
    have kp := poolK i hne
    have hfit' := hH.fits _ _ hp12
    simp only [HKind.bits] at hfit'
    have h4 : (2 : Nat) ^ 12 = 4096 := by norm_num
    have hw : (wa (L.mem s (wa (L.ksb s) (AtOff i))) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val =
        (L.mem s (wa (L.ksb s) (AtOff i))).val + 8 * (asid &&& 511#u64).val := by
      have h511 : (asid &&& 511#u64).val < 512 := by
        rw [UScalar.val_and, show (511#u64 : U64).val = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by norm_num)
      have e8 : (8#u64 : U64).val = 8 := rfl
      have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e8, hsz]
      omega
    have h511 : (asid &&& 511#u64).val < 512 := by
      rw [UScalar.val_and, show (511#u64 : U64).val = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by norm_num)
    have kw := joint _ _ (hj _ _ hp12) (L.mem s (wa (L.ksb s) (AtOff i)))
      (wa (L.mem s (wa (L.ksb s) (AtOff i))) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64))
      (le_refl _) (by simp only [HKind.bits]; omega) (by omega) (by simp only [HKind.bits]; omega) kp
    exact joint q _ (hj q k hq) _ q hin.1 hin.2 (le_refl _) (by have := Nat.two_pow_pos k.bits; omega) kw
  case nullSlots =>
    intro sl h hd
    obtain ⟨ac, e, hr⟩ := ut_absRelA J.j.1.st h
    have hs := AbsSlotA.isSlot P3 h
    have kd : specPtr (cslotAddrA sl) ∈ utDA p sb.val := by_contra fun k => utAbs_keptA tj joint P3 h k hd
    have hnull : capAtA (L.mem s) (cslotAddrA sl) = .Null := goneNull _ (hsub _ hs) kd
    have h2 := hr.2
    rw [hnull] at h2
    rw [e, ← show absCapA .Null = ac from h2]
    rfl
  case restr =>
    intro Kt' hkt
    refine
      { heap := hH
        sub := fun t k h => (dropHA_someA.1 h).2
        slots := fun y hy => hy.1
        nonnull := nonnull
        survive := fun t k ht h => ?_ }
    have kt' : specPtr t ∉ utDA p sb.val := by
      rcases h with h | ⟨y, hy, hk, e⟩
      · intro hd
        have h1 := (hD t).1 hd
        rcases hkt t h x R.src p sb fi dev hcx with g | g <;> omega
      · rw [← e]; exact nkD y hy hk
    exact dropHA_someA.2 ⟨kt', ht⟩
  case kinds =>
    obtain ⟨_, _, -, -, k, -⟩ := R.stz.1.1
    exact k
  case frames =>
    have h := FrameOK.reset R.fr htr.ut R.src hcx hnd (OS' := OffR p.val (p.val + 2 ^ sb.val) OS)
      (fun y hy => hy.1) (s' := s) (i' := fi) hcx (fun _ _ _ => rfl)
    have eH : H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = dropHA (utDA p sb.val) H := by
      funext q
      unfold Heap.drop dropHA
      cases hq : H q with
      | none => split_ifs <;> rfl
      | some k =>
        have h := hbr q k hq
        by_cases hR : RegionD H p.val (p.val + 2 ^ sb.val) q
        · rw [ite_eq_left hR, ite_eq_left (h.2 hR)]
        · rw [ite_eq_right hR, ite_eq_right (fun d => hR (h.1 d))]
    rw [eH] at h
    intro y hy ptr size rights x1 x2 x3 x4 hc
    refine h y ⟨hy.1, ?_⟩ ptr size rights x1 x2 x3 x4 hc
    obtain ⟨-, q, k, hq, h1, h2, -, -⟩ := armc.case.slot y hy.1
    have kq := (dropHA_someA.1 (keepH q k hq y h1 (by omega) hy.2)).1
    have hnR : ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := fun h => kq ((hbr q k hq).2 h)
    have hy' := (not_congr (hD y)).1 hy.2
    unfold RegionD MeetsR at hnR
    rw [hq] at hnR
    simp only [Option.elim] at hnR
    have hpos : 0 < 2 ^ sb.val := Nat.two_pow_pos _
    omega
  case arm =>
    intro Ub C
    have slotK : ∀ y ∈ OS, specPtr y ∉ utDA p sb.val → ∃ q k, dropHA (utDA p sb.val) H q = some k ∧
        q.val ≤ y.val ∧ y.val + 32 ≤ q.val + 2 ^ k.bits ∧ (k = .tcb → y.val + 32 ≤ q.val + 224) ∧
        (k = .tcb ∨ ∃ z, k = .other z) := by
      intro y hy ky
      obtain ⟨-, q, k, hq, h1, h2, h3, h4⟩ := C.case.slot y hy
      exact ⟨q, k, keepH q k hq y h1 (by omega) ky, h1, h2, h3, h4⟩
    refine
      { case := { slot := ?_, ts := ?_, po := ?_, pobj := ?_ }
        kb := { ks := ?_, ksIn := ?_, slotKs := ?_, ksU := C.kb.ksU, hT := ?_ }
        nt := fun b hb q hq => C.nt b hb q (dropHA_someA.1 hq).2
        pool := C.pool
        vh := fun v hv => dropHA_someA.2 ⟨hv.2, C.vh v hv.1⟩ }
    · intro y hy
      exact ⟨(C.case.slot y hy.1).1, slotK y hy.1 hy.2⟩
    · intro t ht i hi
      have ht' := dropHA_someA.1 (show dropHA (utDA p sb.val) H t = some .tcb from ht)
      have hmem := C.case.ts t ht'.2 i hi
      refine ⟨hmem, ?_⟩
      have htf := hH.fits t _ ht'.2
      have hbits : 224 ≤ 2 ^ HKind.tcb.bits := by simp [HKind.bits]
      have hv : (slotIdx t i).val = t.val + 32 * i.val := by
        unfold slotIdx
        have e32 : (32#u64 : U64).val = 32 := rfl
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e32, hsz]
        omega
      exact joint t _ (hj t _ ht'.2) t _ (le_refl _) (by omega) (by omega) (by omega) ht'.1
    · intro i
      have h0 := C.case.po i
      have h1 := C.case.pobj i
      rw [vspace.asid_table.eq] at h0 h1 ⊢
      refine (WP.spec_ok _).2 fun hne asid => ?_
      have W := (WP.spec_ok _).1 h0 hne asid
      have hp12 := (WP.spec_ok _).1 h1 hne
      have kp := poolK i hne
      have hfit' := hH.fits _ _ hp12
      simp only [HKind.bits] at hfit'
      have h4 : (2 : Nat) ^ 12 = 4096 := by norm_num
      have h511 : (asid &&& 511#u64).val < 512 := by
        rw [UScalar.val_and, show (511#u64 : U64).val = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by norm_num)
      have hw : (wa (L.mem s (wa (L.ksb s) (AtOff i))) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val =
          (L.mem s (wa (L.ksb s) (AtOff i))).val + 8 * (asid &&& 511#u64).val := by
        have e8 : (8#u64 : U64).val = 8 := rfl
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e8, hsz]
        omega
      have kw := joint _ _ (hj _ _ hp12) (L.mem s (wa (L.ksb s) (AtOff i)))
        (wa (L.mem s (wa (L.ksb s) (AtOff i))) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64))
        (le_refl _) (by simp only [HKind.bits]; omega) (by omega) (by simp only [HKind.bits]; omega) kp
      exact { al := W.al, om := omegaKeep _ W.om kw, sg := fun h => W.sg (frameSub _ h),
              os := fun y hy => W.os y hy.1, ks := W.ks }
    · intro i
      have h1 := C.case.pobj i
      rw [vspace.asid_table.eq] at h1 ⊢
      refine (WP.spec_ok _).2 fun hne => ?_
      exact dropHA_someA.2 ⟨poolK i hne, (WP.spec_ok _).1 h1 hne⟩
    · exact fun q k h hk => C.kb.ks q k (dropHA_someA.1 h).2 hk
    · exact fun q z h => C.kb.ksIn q z (dropHA_someA.1 h).2
    · exact fun y hy => C.kb.slotKs y hy.1
    · intro hi hlt
      have h := C.kb.hT hi hlt
      have hv : (atAF (L.ksb s) hi).val = (L.ksb s).val + (772352 + 8 * hi.val) := by
        unfold atAF
        have e8 : (8#u64 : U64).val = 8 := rfl
        have e7 : (772352#u64 : U64).val = 772352 := rfl
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        have := J.sys.ent.ksw
        rw [wa_valP, wa_valP, core.num.U64.wrapping_mul_val_eq, e7, e8, hsz]
        omega
      exact omegaKeep _ h (ksKeep _ (by omega) (by omega))
  case omega =>
    intro Pt' b hb hom
    refine omegaKeep b hom ?_
    rcases hb with ⟨t, ht, o, ho, -, rfl⟩ | ⟨o, h1, h2, -, rfl⟩
    · obtain ⟨-, q, z, hq, g1, g2⟩ := ht.2 t rfl
      obtain ⟨kq, hq'⟩ := dropHA_someA.1 hq
      have hqf := hH.fits q _ hq'
      simp only [HKind.bits] at hqf
      have hv : (wa t o).val = t.val + o.val := by
        rw [wa_valP]
        exact Nat.mod_eq_of_lt (by omega)
      exact joint q _ (hj q _ hq') q _ (le_refl _) (by simp only [HKind.bits]; omega) (by omega)
        (by simp only [HKind.bits]; omega) kq
    · have := J.sys.ent.ksw
      have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
        rw [wa_valP]
        exact Nat.mod_eq_of_lt (by omega)
      exact ksKeep _ (by omega) (by omega)
  case pages =>
    intro q hq t ht
    have e : t = q := ht
    subst e
    have hq0 : SchedPageA st Z OS s t := by
      rcases hq with h | h | h | h | ⟨r, hr, e⟩ | h | ⟨y, hy, e⟩ | ⟨u, hu, h⟩
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr.1, e⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy.1, e⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu.1, h⟩))))))
    obtain ⟨hal, r, z, hr, g1, g2⟩ := r2.footprint t (sched t hq0)
    have hrf := hH.fits r _ hr
    simp only [HKind.bits] at hrf
    -- the page itself is retained
    have second : ∀ (b : U64) (bytes : Nat), JointObjectA Z H b bytes → bytes = 8192 → b.val + 8192 ≤ 2 ^ 64 →
        specPtr b ∉ utDA p sb.val → t = wa b 4096#u64 → specPtr t ∉ utDA p sb.val := by
      intro b bytes hjb eb hf kb et
      have e4 : (4096#u64 : U64).val = 4096 := rfl
      have hv : t.val = b.val + 4096 := by
        rw [et, wa_valP, e4]
        exact Nat.mod_eq_of_lt (by omega)
      exact joint b _ hjb b t (le_refl _) (by omega) (by omega) (by omega) kb
    have rootPair : ∀ b ∈ Z.X ∪ Z.Y, specPtr b ∉ utDA p sb.val → t = wa b 4096#u64 →
        specPtr t ∉ utDA p sb.val := by
      intro b hb kb et
      obtain ⟨r', z', hr', k1, k2⟩ := J.setsInH.roots b hb
      have := hH.fits r' _ hr'
      simp only [HKind.bits] at this
      exact second b 8192 (Or.inr (Or.inl ⟨rfl, hb⟩)) rfl (by omega) kb et
    have obj13 : ∀ b, H b = some (.other 13) → specPtr b ∉ utDA p sb.val → t = wa b 4096#u64 →
        specPtr t ∉ utDA p sb.val := by
      intro b hb kb et
      have := hH.fits b _ hb
      simp only [HKind.bits] at this
      exact second b _ (hj b _ hb) (by simp [HKind.bits]) (by omega) kb et
    have kt' : specPtr t ∉ utDA p sb.val := by
      rcases hq with h | h | h | h | ⟨b, hb, et⟩ | h | ⟨b, hb, et⟩ | ⟨u, hu, h⟩
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact rootPair b (Or.inl hb.1) hb.2 et
      · exact h.2
      · exact rootPair b (Or.inr hb.1) hb.2 et
      · rcases h with ⟨mp, asd, v, hc⟩ | ⟨mp, asd, hc⟩ | ⟨asd, v, hc⟩ | ⟨b, asd, v, hc, et⟩ | ⟨b, asd, hc, et⟩
        · exact kPT u hu.1 _ _ _ _ hc
        · exact kPml u hu.1 _ _ _ hc
        · exact kEpt u hu.1 _ _ _ _ _ hc
        · exact obj13 b (r2.eptRoots u hu.1 _ _ _ _ _ (by rw [hc])).1 (kEpt u hu.1 _ _ _ _ _ hc) et
        · exact obj13 b (r2.highObjects u hu.1 _ _ _ (by rw [hc])) (kHv u hu.1 _ _ _ hc) et
    refine ⟨hal, r, z, ?_, g1, g2⟩
    exact keepH r _ hr t g1 (by simp only [HKind.bits]; omega) kt'

/-- **`UtDropC` at the retyped childless RAM untyped** (module docstring). -/
theorem utDropC_of
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) :
    UtDropC st (utDA p sb.val) Z H OS Ac N E Rp Bf stack nA s σ m p sb fi := by
  have hcx : capA st s x = .Untyped p sb fi false := okinj ((capA_eq s x).symm.trans hcap)
  have R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi false :=
    UtDecP.of_live Dp J.sys.sysl.sys P hcap J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  have G := utDropG_of J R hcx he (R.drop rfl ⟨(), he⟩) (R.ur.rin R.src R.cap) (R.stz.2.2 x R.src p sb fi hcx).2
    (J.sys.sysl.ly.idleOff x R.src p sb fi hcx) Dp.act othT othC hn
  obtain ⟨-, -, hfi⟩ := R.utv
  exact
    { toUtDropG := G
      place := ⟨Rq, Nt, ex, x, P, hcx, fun G par h y =>
        cdt.ensure_no_children.noDesc R.os h R.src hcx (R.stz.1.2.1 x R.src (by rw [hcx]; rfl)) he y⟩
      blk := J.sys.ent.bxi.blk
      symL := symL
      run := Dp.run
      fiLe := hfi
      utZero := R.stz.1.2.2.2.1 }

end

end

end Fl4ProofsA64.P3
