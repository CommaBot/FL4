/-
P3 (aarch64, A64-P3-IPC gen 9, ruling item 2): **the cap-fault message of `set_mrs_fault`** (x86 `P3/EpFault`'s
`makeFaultMsg_cap`, `decode_rel`, `set_mrs_lookup_failure_rel`, `snd_word_eq`, `set_mrs_fault_cap` and
`P3/EpFaultNone`'s `…N` twins, ported once for both receivers: with a tracked IPC buffer (gen 7's `MrInvA`) and without
one (`EpSetMrsNA.MrInvNA`)).

* `SetMrLawA I rcv buf g`: `set_mr` of the next word keeps the message invariant `I`, returning `g (i + 1)`;
  **`setMrLaw_buf`** (`MrInvA`, `g = id`) and **`setMrLaw_nobuf`** (`MrInvNA`, `g = min · 4`).
* Spec: `capFaultMsgA`, **`makeFaultMsg_capA`** (one outcome).
* FL4: `fl4LfMsgA`, **`decode_relA`** (`LookupFault::decode` of `LfRel`-related words gives l4v's
  `msg_from_lookup_failure`), **`set_mrs_lookup_failure_genA`**, `snd_word_eqA` (the sender's TCB words are kept while
  the message is written), **`set_mrs_fault_capA`**: FL4's `set_mrs_fault` of a cap fault writes l4v's
  `make_fault_msg` words under `I`, count `g |msg|`.

Hypotheses: `EPlaced`, `snd rcv ∈ T`, `snd ≠ rcv`, the sender's cap fault; the invariant's law and start. No named
premise.
-/
import Fl4ProofsA64.P3.EpSetMrsNA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64

/-- The fault message of a cap fault (l4v `make_fault_msg`). -/
def capFaultMsgA (pc : Word) (c : ObjRef) (rp : Bool) (lf : LookupFailure) : List Word :=
  pc :: c :: (if rp then 1 else 0) :: msgFromLookupFailure lf

theorem makeFaultMsg_capA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (c : ObjRef) (rp : Bool) (lf : LookupFailure) :
    makeFaultMsg (Z := Unit) (.capFault c rp lf) t σ =
      ({((1, capFaultMsgA (x.tcbArch.tcbContext.userRegs .faultIP) c rp lf), σ)}, False) := by
  rw [makeFaultMsg]
  rw [show getRestartPC = getRegister .faultIP from rfl, nd_bind_one (asUser_getRegister_eqA hk .faultIP)]
  rfl

end Spec

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st) in
/-- `set_mr` of the next word keeps the message invariant `I` of the receiver `rcv` (buffer word `buf`), returning
`g (i + 1)`. -/
def SetMrLawA (I : S → List Fl4SpecA64.Word → Prop) (rcv buf : U64) (g : Nat → Nat) : Prop :=
  ∀ s ms, I s ms → ∀ i : U64, i.val = ms.length → i.val < 120 → ∀ v : U64,
    msg.set_mr st s rcv buf i v ⦃ r => r.1.val = g (i.val + 1) ∧ I r.2 (ms ++ [v.bv]) ⦄

theorem setMrLaw_buf (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} {rcv : U64} (hr : rcv ∈ T) (x0 : Fl4SpecA64.Tcb) {bp : U64 × Fl4SpecA64.Word}
    (hb : bp ∈ Bf) (hb0 : bp.1 ≠ 0#u64) :
    SetMrLawA st (MrInvA (L := L) T E R Bf SR s0 σ0 rcv x0 bp.2) rcv bp.1 id :=
  fun _ _ hI i hi hi' v => set_mr_inv hO hP hr hb hb0 hI i hi hi' v

theorem setMrLaw_nobuf (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} {rcv : U64} (hr : rcv ∈ T) (x0 : Fl4SpecA64.Tcb) :
    SetMrLawA st (MrInvNA (L := L) T E R Bf SR s0 σ0 rcv x0) rcv 0#u64 (fun n => min n 4) :=
  fun _ _ hI i hi _ v => set_mr_invNA hO hP hr hI i hi v

/-- The words of a lookup failure, as FL4 writes them. -/
def fl4LfMsgA : error.LookupFault → List U64
  | .InvalidRoot => [1#u64]
  | .MissingCapability bl => [2#u64, bl]
  | .DepthMismatch bf bl => [3#u64, bl, bf]
  | .GuardMismatch g bl gs => [4#u64, bl, g, gs]

theorem bv_ofNat_valA (x : U64) {n : Nat} (h : x.val = n) : x.bv = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  show x.val = n % 2 ^ 64
  rw [← h, Nat.mod_eq_of_lt (by have := x.hBounds; simpa [U64.size_def, U64.numBits] using this)]

/-- `LookupFault::decode` of related words gives l4v's `msg_from_lookup_failure` (x86 `decode_rel`). -/
theorem decode_relA {lt l0 l1 : U64} {lf : Fl4SpecA64.LookupFailure} (h : LfRel lt l0 l1 lf) :
    error.LookupFault.decode lt l0 l1 ⦃ v => (fl4LfMsgA v).map UScalar.bv = Fl4SpecA64.msgFromLookupFailure lf ⦄ := by
  unfold error.LookupFault.decode
  cases lf with
  | invalidRoot =>
    have : lt = 1#u64 := h
    subst this
    simp only [show (1#u64 : U64) ≠ 2#u64 by decide, show (1#u64 : U64) ≠ 3#u64 by decide,
      show (1#u64 : U64) ≠ 4#u64 by decide, ↓reduceIte, WP.spec_ok]
    rfl
  | missingCapability n =>
    obtain ⟨rfl, h0⟩ := h
    simp only [↓reduceIte, WP.spec_ok, fl4LfMsgA, List.map_cons, List.map_nil, Fl4SpecA64.msgFromLookupFailure]
    simp only [List.cons.injEq, and_true]
    exact ⟨rfl, bv_ofNat_valA l0 h0⟩
  | depthMismatch bl bf =>
    obtain ⟨rfl, h0, h1⟩ := h
    simp only [show (3#u64 : U64) ≠ 2#u64 by decide, ↓reduceIte, WP.spec_ok, fl4LfMsgA, List.map_cons, List.map_nil,
      Fl4SpecA64.msgFromLookupFailure]
    simp only [List.cons.injEq, and_true]
    exact ⟨rfl, bv_ofNat_valA l1 h1, bv_ofNat_valA l0 h0⟩
  | guardMismatch bl g =>
    obtain ⟨rfl, h0, h1, h2⟩ := h
    simp only [show (4#u64 : U64) ≠ 2#u64 by decide, show (4#u64 : U64) ≠ 3#u64 by decide, ↓reduceIte]
    step as ⟨i, hi, hi'⟩
    simp only [lift, bind_ok, WP.spec_ok, fl4LfMsgA, List.map_cons, List.map_nil, Fl4SpecA64.msgFromLookupFailure,
      List.cons.injEq, and_true]
    refine ⟨rfl, bv_ofNat_valA i (by rw [hi]; exact h1), h0, bv_ofNat_valA _ ?_⟩
    show (l1 &&& 255#u64).bv.toNat = _
    rw [UScalar.bv_and, BitVec.toNat_and, show (UScalar.bv (255#u64 : U64)).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h2

theorem wadd_valA (x : U64) (k : Nat) (hk : x.val + k < 2 ^ 64) (K : U64) (hK : K.val = k) :
    (core.num.U64.wrapping_add x K).val = x.val + k := by
  rw [core.num.U64.wrapping_add_val_eq, hK]; simp [U64.size_def, U64.numBits]; omega

/-- **`set_mrs_lookup_failure`**: the lookup-failure words appended under `I` (x86 `set_mrs_lookup_failure_rel` /
`_relN`). -/
theorem set_mrs_lookup_failure_genA {I : S → List Fl4SpecA64.Word → Prop} {rcv buf : U64} {g : Nat → Nat}
    (hset : SetMrLawA st I rcv buf g) {s : S} {ms : List Fl4SpecA64.Word} (hI : I s ms) (off : U64)
    (hoff : off.val = ms.length) (hlen : ms.length + 4 ≤ 120) (lfv : error.LookupFault) :
    faults.set_mrs_lookup_failure st s rcv buf lfv off ⦃ r => r.1.val = g (ms.length + (fl4LfMsgA lfv).length) ∧
      I r.2 (ms ++ ((fl4LfMsgA lfv).map UScalar.bv : List Fl4SpecA64.Word)) ⦄ := by
  unfold faults.set_mrs_lookup_failure error.LookupFault.type_code
  cases lfv with
  | InvalidRoot =>
    simp only [bind_ok]
    refine WP.spec_bind (hset _ _ hI off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    show (ok (i1, s1)) ⦃ _ ⦄
    simp only [WP.spec_ok]
    refine ⟨by simp only at h1; rw [h1, hoff]; rfl, ?_⟩
    simpa [fl4LfMsgA, fl4_abi.consts.lookup.InvalidRoot] using h2
  | MissingCapability bl =>
    simp only [bind_ok]
    refine WP.spec_bind (hset _ _ hI off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    try simp only [lift, bind_ok]
    refine WP.spec_mono (hset _ _ h2 (core.num.U64.wrapping_add off 1#u64)
      (by rw [wadd_valA off 1 (by omega) _ rfl]; simp; omega) (by rw [wadd_valA off 1 (by omega) _ rfl]; omega) bl) ?_
    rintro ⟨i2, s2⟩ ⟨g1, g2⟩
    refine ⟨by simp only at g1 ⊢; rw [g1, wadd_valA off 1 (by omega) _ rfl, hoff]; rfl, ?_⟩
    simpa [fl4LfMsgA, fl4_abi.consts.lookup.MissingCapability] using g2
  | DepthMismatch bf bl =>
    simp only [bind_ok]
    refine WP.spec_bind (hset _ _ hI off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    try simp only [lift, bind_ok]
    refine WP.spec_bind (hset _ _ h2 (core.num.U64.wrapping_add off 1#u64)
      (by rw [wadd_valA off 1 (by omega) _ rfl]; simp; omega) (by rw [wadd_valA off 1 (by omega) _ rfl]; omega) bl) ?_
    rintro ⟨i2, s2⟩ ⟨g1, g2⟩
    try simp only [lift, bind_ok]
    refine WP.spec_mono (hset _ _ g2 (core.num.U64.wrapping_add off 2#u64)
      (by rw [wadd_valA off 2 (by omega) _ rfl]; simp; omega) (by rw [wadd_valA off 2 (by omega) _ rfl]; omega) bf) ?_
    rintro ⟨i3, s3⟩ ⟨k1, k2⟩
    refine ⟨by simp only at k1 ⊢; rw [k1, wadd_valA off 2 (by omega) _ rfl, hoff]; rfl, ?_⟩
    simpa [fl4LfMsgA, fl4_abi.consts.lookup.DepthMismatch] using k2
  | GuardMismatch gd bl gs =>
    simp only [bind_ok]
    refine WP.spec_bind (hset _ _ hI off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    try simp only [lift, bind_ok]
    refine WP.spec_bind (hset _ _ h2 (core.num.U64.wrapping_add off 1#u64)
      (by rw [wadd_valA off 1 (by omega) _ rfl]; simp; omega) (by rw [wadd_valA off 1 (by omega) _ rfl]; omega) bl) ?_
    rintro ⟨i2, s2⟩ ⟨g1, g2⟩
    try simp only [lift, bind_ok]
    refine WP.spec_bind (hset _ _ g2 (core.num.U64.wrapping_add off 2#u64)
      (by rw [wadd_valA off 2 (by omega) _ rfl]; simp; omega) (by rw [wadd_valA off 2 (by omega) _ rfl]; omega) gd) ?_
    rintro ⟨i3, s3⟩ ⟨k1, k2⟩
    try simp only [lift, bind_ok]
    refine WP.spec_mono (hset _ _ k2 (core.num.U64.wrapping_add off 3#u64)
      (by rw [wadd_valA off 3 (by omega) _ rfl]; simp; omega) (by rw [wadd_valA off 3 (by omega) _ rfl]; omega) gs) ?_
    rintro ⟨i4, s4⟩ ⟨l1, l2⟩
    refine ⟨by simp only at l1 ⊢; rw [l1, wadd_valA off 3 (by omega) _ rfl, hoff]; rfl, ?_⟩
    simpa [fl4LfMsgA, fl4_abi.consts.lookup.GuardMismatch] using l2

/-- The sender's TCB words do not change while the message is written (x86 `snd_word_eq`). -/
theorem snd_word_eqA {s0 s : S} (hP : EPlaced T E R Bf) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) (hA : Agree (L.mem s0) (L.mem s) (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)) {a : U64}
    (ha : Aligned a ∧ TF snd a) : L.mem s a = L.mem s0 a := by
  refine hA a ha.1 ⟨?_, ?_⟩
  · rintro ⟨r', hr'⟩
    have := tcb_disj hP hr hs hne; have := ha.2.range
    rw [regA_val (hP.tcb rcv hr) (regIdxA_lt r')] at hr'; have := regIdxA_lt r'; omega
  · rintro ⟨wp, hw, k, hk, he⟩
    have := hP.bt _ ⟨wp, hw, k, hk, he⟩ snd hs; have := ha.2.range; omega

variable {A : Type} {ar : machine.Arch A}

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a cap fault** (x86 `set_mrs_fault_cap` / `set_mrs_fault_capN`): l4v's `make_fault_msg`
words, written under the message invariant `I` from `I s []`, the count `g |msg|`. -/
theorem set_mrs_fault_capA (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {c : ObjRef} {rp : Bool} {lf : LookupFailure}
    (hf : xs.tcbFault = some (.capFault c rp lf)) {I : S → List Word → Prop} {buf : U64} {g : Nat → Nat}
    (hset : SetMrLawA st I rcv buf g) (h0 : I s [])
    (hag : ∀ s' ms, I s' ms → Agree (L.mem s) (L.mem s') (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r =>
      r.1.val = g (capFaultMsgA (xs.tcbArch.tcbContext.userRegs .faultIP) c rp lf).length ∧
      I r.2 (capFaultMsgA (xs.tcbArch.tcbContext.userRegs .faultIP) c rp lf) ⦄ := by
  have hsa := hP.tcb snd hs
  have hxs := hR.at_tcb hs hks
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0, hw1, hlf⟩ := hfr
  have hpc : (L.mem s (regWA snd layout.reg.FAULT_IP)).bv = xs.tcbArch.tcbContext.userRegs .faultIP := by
    rw [← regIdxA_faultIP]; exact hxs.regs _
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_pos (by unfold fl4_abi.consts.fault.CapFault; rfl)]
  refine WP.spec_bind (hset _ _ h0 0#u64 rfl (by decide) _) ?_
  rintro ⟨_, s1⟩ ⟨-, hI1⟩
  refine WP.spec_bind (hset _ _ hI1 1#u64 rfl (by decide) _) ?_
  rintro ⟨_, s2⟩ ⟨-, hI2⟩
  refine WP.spec_bind (hset _ _ hI2 2#u64 rfl (by decide) _) ?_
  rintro ⟨_, s3⟩ ⟨-, hI3⟩
  unfold faults.lookup_failure
  step with obj.Tcb.lf_type.spec as ⟨lt, hlt⟩
  step with obj.Tcb.lf_w0.spec as ⟨l0, hl0⟩
  step with obj.Tcb.lf_w1.spec as ⟨l1, hl1⟩
  rw [snd_word_eqA hP hs hr hne (hag _ _ hI3) (a_lf hsa)] at hlt
  rw [snd_word_eqA hP hs hr hne (hag _ _ hI3) (a_lf0 hsa)] at hl0
  rw [snd_word_eqA hP hs hr hne (hag _ _ hI3) (a_lf1 hsa)] at hl1
  subst hlt hl0 hl1
  refine WP.spec_bind (decode_relA hlf) ?_
  rintro lfv hlfv
  refine WP.spec_mono (set_mrs_lookup_failure_genA hset hI3 3#u64 rfl (by simp) lfv) ?_
  rintro ⟨n, s4⟩ ⟨hn, hI4⟩
  have hlist : [(L.mem s (regWA snd layout.reg.FAULT_IP)).bv, (L.mem s (tFw0A snd)).bv, (L.mem s (tFw1A snd)).bv] ++
      ((fl4LfMsgA lfv).map UScalar.bv : List Word) =
      capFaultMsgA (xs.tcbArch.tcbContext.userRegs .faultIP) c rp lf := by
    rw [hlfv, hpc, hw0, hw1]
    unfold capFaultMsgA
    cases rp <;> rfl
  rw [List.nil_append, List.singleton_append, List.cons_append, List.singleton_append] at hI4
  refine ⟨?_, ?_⟩
  · simp only at hn
    rw [hn]
    refine congrArg g ?_
    rw [← hlist]
    simp <;> omega
  · rw [← hlist]
    simpa using hI4

end Fl4

end

end Fl4ProofsA64.P3.Endp
