/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (ii)): **`do_ipc_transfer` with `VKeep` and `IrqN`** (prefix `rpwva_`).

`ipc.do_ipc_transfer.xjV` is MdbXferQ's `xjS` with the sidecar **`XSd`** beside the existing carry: `VKeep` (QueueVcTy: the VCPU
words, the TCBs' VCPU links and buffer caps), the IPC-buffer slots' caps kept, and `IrqN` (the IRQ-node slots hold a notification or
`Null`) as an implication from the start state. No new invariant: the destination of a transfer is `XD`'s `d ∉ BufS`, and
(`SlotCov.offs`) off the IRQ node (`¬ IslN`), carried as the loop's `hDI`; the source's `FullA` turn cannot touch a `BufHold` or
`IrqN` slot (a `Frame` / `Null` / notification cap is no `Untyped`).

Steps: **`XJX.regVK`** / **`XJX.fw1VK`** (`VKeep.ofDfW` on the `DF` footprint), **`msg.buf_set.vk`** (a buffer word is a `Ub` word:
`BufCw.bufOK` from `FrUb`, then `VKeep.userWr`), **`XJX.consVK`** (`VKeep.of_kwd8`), **`XJX.insVK`** (`cdt.insert`'s `CapW ∅ (InOS OS) ∅`
footprint: no VCPU word, no TCB field above 224; the caps by `others` / `FullA`).

Named premises: none new. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWK
import Fl4ProofsA64.P1.S1aCXferTy

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pt' Ub' Vc' : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop} {S0 : S} {Xq : Set U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **The sidecar of a transfer walk from `s` to `s2`**: `VKeep`, the IPC-buffer slots' caps kept, `IrqN` carried. -/
def XSd (H : Heap) (OS Vc : Set U64) (s s2 : S) : Prop :=
  VKeep st H.tcbs Vc s s2 ∧ (∀ z ∈ OS, z ∈ BufS H.tcbs → capA st s2 z = capA st s z) ∧
    (IrqN st (L.ksb s) s → IrqN st (L.ksb s2) s2)

theorem XSd.refl (s : S) : XSd st H OS Vc s s := ⟨VKeep.refl s, fun _ _ _ => rfl, id⟩

theorem XSd.trans {s s1 s2 : S} (h1 : XSd st H OS Vc s s1) (h2 : XSd st H OS Vc s1 s2) : XSd st H OS Vc s s2 :=
  ⟨h1.1.trans h2.1, fun z hz hb => (h2.2.1 z hz hb).trans (h1.2.1 z hz hb), fun hi => h2.2.2 (h1.2.2 hi)⟩

/-- A step keeping every `OS` word and the VCPU frame carries the sidecar. -/
theorem XSd.ofK (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) {s1 s2 : S} (vk0 : VKeep st H.tcbs Vc S0 s1)
    (vk : VKeep st H.tcbs Vc s1 s2) (k : OSKeep st OS s1 s2) : XSd st H OS Vc s1 s2 :=
  ⟨vk, fun z hz _ => k.capA hz, fun hi => by
    have hIO : IrqOK OS (OSN OS (L.ksb S0)) (L.ksb s1) := by rw [vk0.ksb]; exact I.del.irq
    rw [vk.ksb]; exact IrqN.oka hIO hi (OKA.of_osk k)⟩

/-- A word of a slot of `OS` is `slot + k`, `k < 32` a multiple of 8. -/
theorem inOS_word {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {y b : U64} (hy : y ∈ OS) (ha : Aligned b)
    (g1 : y.val ≤ b.val) (g2 : b.val < y.val + 32) : ∃ k : U64, k.val < 32 ∧ k.val % 8 = 0 ∧ b = wa y k := by
  have hy8 := hO.al0 hy
  have hf := hO.fit y hy
  have hs : (core.num.U64.wrapping_sub b y).val = b.val - y.val := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  refine ⟨core.num.U64.wrapping_sub b y, by rw [hs]; omega, by rw [hs]; unfold Aligned at ha hy8; omega, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [wv hf (by rw [hs]; omega), hs]; omega

/-- **A `BufIn ∧ BufK ∧ BufCw` buffer lies in `Ub`** (`BufAt.ofS1a`'s computation). -/
theorem BufCw.bufOK {s : S} {buf : U64} (hH : HeapOK H) (hb : BufIn H OS buf) (hK : BufK H buf)
    (hc : BufCw st OS s buf) (fu : FrUb st Ub OS s) : BufOK Ub buf := by
  intro _ i hi
  obtain ⟨h1024, -⟩ := hb
  obtain ⟨ptr0, z, hp0, -, hl0, hu0⟩ := hK
  have hfit := hH.fits ptr0 _ hp0
  simp only [HKind.bits] at hfit
  have hm : (core.num.U64.wrapping_mul i 8#u64).val = i.val * 8 := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  have hv : (wa buf (core.num.U64.wrapping_mul i 8#u64)).val = buf.val + i.val * 8 := by
    rw [wadd_val (by rw [hm]; omega), hm]
  obtain ⟨y', hy', ptr, size, rights, x1, x2, x3, x4, bits, hc', hbits, g1, g2⟩ := hc _ (by rw [hv]; omega)
    (by rw [hv]; omega)
  exact fu y' hy' ptr size rights x1 x2 x3 x4 hc' bits hbits _ (by unfold Aligned; rw [hv]; omega) g1 g2

/-! ## The steps -/

/-- A low state-block word (offset below 224) is an `Ω` word outside the frame words. -/
theorem ks_loX {s : S} (h : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s) {o : U64} (ho : o.val < 224) (h8 : o.val % 8 = 0) :
    wa (L.ksb s) o ∈ H.omega ∧ wa (L.ksb s) o ∉ H.frame := by
  have h0 := h.1.choose_spec.choose_spec
  have hSg := h.2.2.2.2
  have hN := h0.nodes _ h0.cur
  refine ⟨hSg.ksΩ _ (by omega) h8, fun hs => ?_⟩
  have hk := hSg.ks _ hs
  have hf := hN.fits
  simp only [LawfulStore.nodeBase] at hf
  have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  rw [hv] at hk; omega

set_option maxHeartbeats 4000000 in
/-- **`VKeep.ofDfW` over any queue exclusion `Xq`**: **A `DfW` footprint keeps the `VcTy` words** (QueueVcTy's `VKeep.of_kwd8` with the low state-block words: off the
VCPU words by `VcTy.ks`, off the TCBs as `Ω` words, off the slots by `A64Layout.kslo`). -/
theorem VKeep.ofDfWX {Ko : Set Nat} {OS Vc Ub : Set U64} {s s' : S} (h : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hA : ScApart H.scs H.scBits OS)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (w : WritesIn st s s' (DfW st H.tcbs Cs H.frame H.scBits Ko s)) : VKeep st H.tcbs Vc s s' := by
  obtain ⟨Q, R, q⟩ := h.1
  have hob := h.2.2.1.1
  have hsub := h.2.2.2.2.sub
  have hE : ∀ e ∈ (∅ : Set U64), H e = some .ep ∨ H e = some .ntfn := fun _ he => he.elim
  have ksΩ : ∀ o : U64, o.val < 224 → o.val % 8 = 0 → OutsideObjs st H.tcbs Cs s (wa (L.ksb s) o) :=
    fun o ho h8 => q.omega _ (ks_loX h ho h8).1
  have lk : ∀ t ∈ H.tcbs, ∀ K' : U64, (K'.val = 3664 ∨ K'.val = 3672) → L.mem s' (wa t K') = L.mem s (wa t K') :=
    fun t ht K' hK => by
      have hn := lnk_not_kw8 (Scs := H.scs) (Es := ∅) q hob hsub hE ht hK
      refine WritesIn.mem_eq w (field_aligned (q.tcbs t ht) (by omega) (by omega)) fun hF => ?_
      rcases hF with hk | ⟨o, -, ho, h8, e⟩
      · exact hn.1 (kw8_scsE hk)
      · have hK1 : K'.val < 4096 := by omega
        exact out_ne_field (ksΩ o ho h8) ht (q.tcbs t ht) hK1 (by rw [e])
  have cw : ∀ y ∈ OS, ∀ b, W7.CapW H.tcbs H.omega H.frame b → y.val ≤ b.val → b.val < y.val + 32 → Aligned b →
      L.mem s' b = L.mem s b := fun y hy b hb h1 h2 hal =>
    WritesIn.mem_eq w hal fun hF => by
      rcases hF with hk | ⟨o, -, ho, h8, e⟩
      · exact kw7_not_os (Es := ∅) q hsub hA hE hy hb h1 h2 (K8.KW.to7 (kw8_scsE hk))
      · subst e; exact kslo o ho y hy ⟨h1, h2⟩
  refine ⟨w.1, fun b hb => ?_, fun t ht => lk t ht _ (Or.inl (by simp)),
    fun t ht => lk t ht 3672#u64 (Or.inr (by simp)), fun t ht => Or.inl ?_⟩
  · obtain ⟨hal, hΩ, hS⟩ := hv.w hb
    have hn := vcw_not_kw8 (Scs := H.scs) (Es := ∅) q hV hE ⟨hΩ, hS⟩ hb
    refine WritesIn.mem_eq w hal fun hF => ?_
    rcases hF with hk | ⟨o, -, ho, h8, e⟩
    · exact hn.1 (kw8_scsE hk)
    · exact hv.ks b hb o (by omega) e.symm
  · have hy := hV.bcov t ht
    obtain ⟨v8, -, -⟩ := vals hO hy
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, cw _ hy _ (hO.cw0 hy) (by omega) (by omega) (hO.al0 hy),
      cw _ hy _ (hO.cw hy (k := 8#u64) (by simp) (by simp)) (by omega) (by omega)
        (hO.al hy (k := 8#u64) (by simp) (by simp))]



/-- A register of a thread keeps the VCPU frame. -/
theorem XJX.regVK {s0 s1 : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s1)
    (h : XJX st H Cs OS ia ie Ac Xq s0 s1) {t r v : U64} (ht : t ∈ H.tcbs) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s1 r v ⦃ s2 => VKeep st H.tcbs Vc s1 s2 ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.dfX (c := L.curW s1) (Ko := ∅) (v := v) (LvC.of_blkX h.blk) ht hr)
    fun _ ⟨d, _⟩ => VKeep.ofDfWX h.blk I.del.os I.del.vc I.del.sca (I.vty.keep vk) h.sys.ly.kslo d.w

/-- A TCB's `FAULT_W1` word keeps the VCPU frame. -/
theorem XJX.fw1VK {s0 s1 : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s1)
    (h : XJX st H Cs OS ia ie Ac Xq s0 s1) {t v : U64} (ht : t ∈ H.tcbs) :
    VKeep st H.tcbs Vc s1 (L.wr s1 (wa t 3392#u64) v) :=
  VKeep.ofDfWX h.blk I.del.os I.del.vc I.del.sca (I.vty.keep vk) h.sys.ly.kslo
    (tcb_wr_df (c := L.curW s1) (Ko := ∅) (K := 3392#u64) (v := v) (LvC.of_blkX h.blk) ht (by simp) (by simp)
      (by simp) (by simp) (by unfold LvO; simp)).w

/-- A buffer word keeps the VCPU frame. -/
theorem msg.buf_set.vk {s : S} {buf j v : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s)
    (hTp : TcbPlaced H.tcbs) (hB : BufOK Uq buf) (h0 : buf ≠ 0#u64) (hj : j.val < 128) :
    msg.buf_set st s buf j v ⦃ s' => VKeep st H.tcbs Vc s s' ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s2 e => ?_
  subst e
  have hm := hB h0 j hj
  have hv := I.vty.keep vk
  exact VKeep.userWr hv hTp (hv.usr _ hm) (I.del.vc.ubv _ hm) v

/-- `update_consumed` of a heap SC at the start state keeps the VCPU frame. -/
theorem XJX.consVK (hA : P0.ArchTotal ar) (a : A) {s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {c : U64} (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => VKeep st H.tcbs Vc s r.2 ⦄ :=
  WP.spec_mono (K8.schedcontext.update_consumed.blkX hA s a c h.blk hc) fun _ h' =>
    VKeep.of_kwd8 I.del.os I.del.vc I.del.sca h.blk.1.choose_spec.choose_spec h.blk.2.2.1.1 h.blk.2.2.2.2.sub
      (fun e he => absurd he (Set.notMem_empty e)) I.vty (K8.Foot.d h'.2.1)

set_option maxHeartbeats 4000000 in
/-- **`cdt.insert` into a transfer's destination keeps the sidecar** (module docstring). -/
theorem XJX.insVK {s0 s1 : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s1)
    (h : XJX st H Cs OS ia ie Ac Xq s0 s1) (hW : WinOK H.tcbs H.omega) {x d : U64} (hx : x ∈ OS) (hdO : d ∈ OS)
    (hxd : x ≠ d) (hdB : d ∉ BufS H.tcbs) (hdI : ¬ IslN (L.ksb s1) d) (hirq : IrqN st (L.ksb s1) s1)
    {nc : capability.Cap} (hw : CapRt.EncWf nc) (hsc0 : capA st s1 x ≠ .Null) :
    cdt.insert st s1 nc x d ⦃ s2 => XSd st H OS Vc s1 s2 ⦄ := by
  have hO := I.del.os
  have hm : MdbS st OS s1 := h.sys.sys.stz.1.1.mdbS
  have next := (hm.lnk hO hx).2
  obtain ⟨Q, R, q⟩ := h.blk.1
  have hv := I.vty.keep vk
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF hO.inOS (LR.self s1) hx hdO hxd (hO.canon hW hdO) rfl
    hsc0 hw next) (cdt.insert_with_cap.srcF hO hx hdO hxd rfl hw next)) ?_
  rintro s2 ⟨⟨W, -, -, -, -, others, -⟩, turned⟩
  have hn : ∀ t ∈ H.tcbs, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
      L.mem s2 (wa t K) = L.mem s1 (wa t K) := by
    intro t ht K k1 k2 k3
    have ha : Aligned (wa t K) := field_aligned (q.tcbs t ht) k2 k3
    refine WritesIn.mem_eq W ha fun hF => ?_
    rcases hF with ⟨t', ht', -⟩ | ⟨⟨y, hy, g1, g2⟩, -⟩
    · exact absurd ht' (Set.notMem_empty _)
    · obtain ⟨k, hk, hk8, e⟩ := inOS_word hO hy ha g1 g2
      exact capw_ne_hi q (hO.cw hy hk hk8) ht k1 k2 e.symm
  have hbuf : ∀ z ∈ OS, z ∈ BufS H.tcbs → capA st s2 z = capA st s1 z := fun z hz hzB => by
    by_cases e1 : z = d
    · exact absurd (e1 ▸ hzB) hdB
    by_cases e2 : z = x
    · subst e2
      rcases turned with e | ⟨p, b, i, e', i1, hc, -⟩
      · exact e
      · have hb := h.sys.bh z hz hzB
        rw [hc] at hb
        rcases hb with hb | ⟨_, _, _, _, _, _, _, hb⟩ <;> cases hb
    · exact others z hz e2 e1
  have vk' : VKeep st H.tcbs Vc s1 s2 := by
    refine ⟨W.1, fun b hb => ?_, fun t ht => hn t ht _ (by simp) (by simp) (by simp),
      fun t ht => hn t ht 3672#u64 (by simp) (by simp) (by simp), fun t ht => Or.inl ?_⟩
    · refine WritesIn.mem_eq W (hv.w hb).1 fun hF => ?_
      rcases hF with ⟨t', ht', -⟩ | ⟨hin, -⟩
      · exact absurd ht' (Set.notMem_empty _)
      · exact I.del.vc.os b hb hin
    · have hsb : sbWordA t ∈ OS := by
        have := I.ts t ht 2#u64 (by simp)
        rw [← sbA_slotIdx] at this
        exact this
      rw [capA_eq s2 (sbWordA t), capA_eq s1 (sbWordA t), hbuf _ hsb ⟨t, ht, rfl⟩]
  refine ⟨vk', hbuf, fun hi => ?_⟩
  rw [vk'.ksb]
  intro i hi' c hc
  have hz : irqSlotA (L.ksb s1) i ∈ OS := by rw [vk.ksb]; exact I.del.irq.1 i hi'
  have e : capA st s2 (irqSlotA (L.ksb s1) i) = c := okinj ((capA_eq s2 _).symm.trans hc)
  have hIs : IslN (L.ksb s1) (irqSlotA (L.ksb s1) i) := ⟨i, hi', rfl⟩
  rw [← e]
  by_cases e1 : irqSlotA (L.ksb s1) i = d
  · exact absurd (e1 ▸ hIs) hdI
  by_cases e2 : irqSlotA (L.ksb s1) i = x
  · have h1 := hirq i hi' _ (capA_eq s1 _)
    rcases turned with e' | ⟨p, b, i2, e3, i1, hc', -⟩
    · rw [e2] at h1 ⊢; rw [e']; exact h1
    · rw [e2] at h1; rw [hc'] at h1
      rcases h1 with ⟨_, _, _, _, h1⟩ | h1 <;> cases h1
  · rw [others _ hz e2 e1]; exact hirq i hi' _ (capA_eq s1 _)

set_option maxHeartbeats 8000000 in
/-- **`transfer_caps`' loop with the carry, the slot fact and the sidecar** (MdbXferQ's `xjS` with `XSd`). -/
theorem ipc.transfer_caps_loop.xjV {s0 s : S} (hc0 : 0#u64 ∈ Cs) (hW : WinOK H.tcbs H.omega)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rb : U64} {out : msginfo.MessageInfo} {dest i : U64}
    (h : XJX st H Cs OS ia ie Ac Xq s0 s) (hD : XD st H OS s dest)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hb : BufIn H OS rb) (hK : BufK H rb) (h0 : rb ≠ 0#u64)
    (hcw : BufCw st OS s0 rb) (xv : XV st H OS Vc s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (x0 : XSd st H OS Vc S0 s) (hirq : IrqN st (L.ksb S0) S0)
    (hOK : BufOK Uq rb) (hDI : dest ≠ 0#u64 → ¬ IslN (L.ksb s) dest) :
    ipc.transfer_caps_loop st s extra ep rb out dest i ⦃ r =>
      XJX st H Cs OS ia ie Ac Xq s0 r.1 ∧ XC st OS Vc s r.1 ∧ XV st H OS Vc s0 r.1 ∧ XferSlots st OS s r.1 ∧
        XSd st H OS Vc S0 r.1 ⦄ := by
  have hH := I.del.heap
  have hO := I.del.os
  have hS : P0.StoreTotal st := L.total
  unfold ipc.transfer_caps_loop
  apply loop.spec_decr_nat (measure := fun y => 3 - y.2.2.2.val)
    (inv := fun y => (XJX st H Cs OS ia ie Ac Xq s0 y.1 ∧ XC st OS Vc s y.1 ∧ XV st H OS Vc s0 y.1) ∧
      XD st H OS y.1 y.2.2.1 ∧ (y.2.2.1 ≠ 0#u64 → ∀ z ∈ OS, capA st y.1 z = capA st s z) ∧
      XferSlots st OS s y.1 ∧ XSd st H OS Vc S0 y.1 ∧ (y.2.2.1 ≠ 0#u64 → ¬ IslN (L.ksb s) y.2.2.1))
  · rintro ⟨s1, o1, d1, j⟩ ⟨⟨h1, c1, x1⟩, hd1, w1, S1, sd1, hdi1⟩
    have hk1 : L.ksb s1 = L.ksb s := c1.2.2.1
    have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s1) Pt' := by rw [hk1]; exact hvr
    have hks1 : HeapKsOff H (L.ksb s1) := by rw [hk1]; exact hks
    have hTp : TcbPlaced H.tcbs := h1.blk.1.choose_spec.choose_spec.tcbs
    unfold ipc.transfer_caps_loop.body
    refine spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩
    have hj' : j.val < 3 := by simpa using hj
    have hl : (UScalar.cast .Usize j).val < extra.val.length := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> simp [e]
      rw [extra.property, UScalar.cast_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
    simp only [lift, bind_ok]
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra _ hl) fun sl hsl => ?_
    simp only [obj.Slot.is_null, bind_ok]
    refine spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩) fun hsl0 => ?_
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra _ hl) fun x hxs => ?_
    have hxO : x ∈ OS := hx x (hxs ▸ List.getElem_mem hl) (by rw [hxs, ← hsl]; simpa using hsl0)
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (P0.ipc.unwrapped_badge.p0 (capA st s1 x) ep) fun o _ => ?_
    rcases o with _ | badge
    · simp only [obj.Slot.is_null, bind_ok]
      refine spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩) fun hd0 => ?_
      have hd0' : d1 ≠ 0#u64 := by simpa using hd0
      obtain ⟨G, par, hT⟩ := h1.sys.sys.stz.1.1.tu
      refine WP.spec_bind (WP.spec_and (WP.spec_and (derive_insCU hO hT h1.sys.sys.stz.1.2.1 hxO)
        (objects.derive_cap.apE s1 x (capA st s1 x)))
        (spec_eqv (P0.objects.derive_cap.p0 st s1 x (capA st s1 x) L.total))) fun r ⟨⟨hr, hra⟩, eq, _⟩ => ?_
      rcases r with c | _
      · simp only
        by_cases hc0' : c = .Null
        · subst hc0'
          rw [is_null_t, bind_ok]
          simp only [↓reduceIte]
          exact (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩
        rw [is_null_f hc0', bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨C, hw, hut⟩ := hr c rfl hc0'
        obtain ⟨hdO, hdN, -, hdB, -⟩ := hd1 hd0'
        have hxd : x ≠ d1 := fun e => C.nn (by rw [e]; exact hdN)
        have hdI : ¬ IslN (L.ksb s1) d1 := by rw [hk1]; exact hdi1 hd0'
        refine WP.spec_bind (WP.spec_and (WP.spec_and
          (XJX.insQ (Vc := Vc) hH hO hc0 hW h1 hvr1 hxO hd1 hd0' hT C hw hc0' hut (hra c rfl) x1)
          (cdt.insert.slots hO h1.sys.sys.stz.1.1.mdbS hxO hdO hxd (hO.canon hW hdO) C.nn hw))
          (XJX.insVK I sd1.1 h1 hW hxO hdO hxd hdB hdI (sd1.2.2 hirq) hw C.nn))
          fun s2 ⟨⟨⟨h2, c2, x2⟩, new, turned, others⟩, sdI⟩ => ?_
        have S2 : XferSlots st OS s s2 := XferSlots.before (w1 hd0')
          (Or.inr ⟨x, hxO, d1, hdO, hxd, hdN, ⟨s1, c, eq, new⟩, turned, others⟩)
        step
        exact ⟨h2, c1.trans c2, x2, fun h => absurd rfl h, fun h => absurd rfl h, S2, sd1.trans sdI,
          fun h => absurd rfl h, by omega⟩
      · exact (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩
    · simp only [msg.BUF_CAPS, msg.BUF_USER_DATA, msg.MSG_MAX_LENGTH]
      step
      step
      try simp only [lift, bind_ok]
      have hix : (core.num.U64.wrapping_add i3 j).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      refine WP.spec_bind (WP.spec_and (WP.spec_and
        (XJX.bufQ (Vc := Vc) hH hO hc0 h1 hks1 hvr1 hb hK h0 (v := badge) hix hcw x1)
        (XJX.buf hH hO h1 hb h0 (v := badge) hix)) (msg.buf_set.vk (v := badge) I sd1.1 hTp hOK h0 hix))
        fun s2 ⟨⟨⟨h2, c2, x2⟩, _, k2⟩, vk2⟩ => ?_
      step*
      exact ⟨h2, c1.trans c2, x2, hd1.keep k2, fun nz z hz => (k2.capA hz).trans (w1 nz z hz),
        S1.keep fun z hz => k2.capA hz, sd1.trans (XSd.ofK I sd1.1 vk2 k2), hdi1, by omega⟩
  · exact ⟨⟨h, XC.refl s, xv⟩, hD, fun _ _ _ => rfl, XferSlots.refl s, x0, hDI⟩

variable (st) in
/-- The normal transfer's copy-phase invariant with the sidecar. -/
abbrev XKV (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac Xq : Set U64) (S0 s s2 : S) : Prop :=
  (XKoQ st H Cs OS ia ie Ac Xq s s2 ∧ XV st H OS Vc s s2) ∧ XSd st H OS Vc S0 s2

set_option maxHeartbeats 8000000 in
/-- **`do_normal_transfer` with the carry, the slot fact and the sidecar** (MdbXferQ's `xjS` with `XSd`). -/
theorem ipc.do_normal_transfer.xjV {Rp Nt : Set U64} {s : S} (hc0 : 0#u64 ∈ Cs) (hW : WinOK H.tcbs H.omega)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hTy : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hTS : TcbSlotsOS H.tcbs OS)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {snd sb ep badge rcv rb : U64} {grant : Bool} (hs : snd ∈ H.tcbs)
    (hr : rcv ∈ H.tcbs) (hb : rb ≠ 0#u64 → BufIn H OS rb ∧ BufK H rb ∧ BufCw st OS s rb)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (x0 : XSd st H OS Vc S0 s) (hirq : IrqN st (L.ksb S0) S0)
    (hOK : BufOK Uq rb) :
    ipc.do_normal_transfer st s snd sb ep badge grant rcv rb ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ∧ XferSlots st OS s s' ∧
        XSd st H OS Vc S0 s' ⦄ := by
  have hP : P0.StoreTotal st := L.total
  have hH := I.del.heap
  have hO := I.del.os
  have hTp : TcbPlaced H.tcbs := h.blk.1.choose_spec.choose_spec.tcbs
  have hR : ∀ s2 r v, XKV st H Cs OS Vc ia ie Ac Xq S0 s s2 → r.val < 384 →
      obj.Tcb.set_reg st rcv s2 r v ⦃ s3 => XKV st H Cs OS Vc ia ie Ac Xq S0 s s3 ⦄ :=
    fun s2 _ _ ⟨⟨h2, x2⟩, d2⟩ hr' => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s2) Pt' := by rw [h2.2.1]; exact hvr
      exact WP.spec_mono (WP.spec_and (XJX.regT (Vc := Vc) hH hO hc0 h2.1.1 hvr2 hr hr')
        (XJX.regVK I d2.1 h2.1.1 hr hr'))
        fun _ ⟨⟨h3, k3, t3, a3⟩, vk3⟩ => ⟨⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x2.trans (XV.keep a3 k3)⟩,
          d2.trans (XSd.ofK I d2.1 vk3 k3)⟩
  have hB : rb ≠ 0#u64 → ∀ s2 j v, XKV st H Cs OS Vc ia ie Ac Xq S0 s s2 → j.val < 128 →
      msg.buf_set st s2 rb j v ⦃ s3 => XKV st H Cs OS Vc ia ie Ac Xq S0 s s3 ⦄ :=
    fun h0 s2 _ _ ⟨⟨h2, x2⟩, d2⟩ hj => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s2) Pt' := by rw [h2.2.1]; exact hvr
      have hks2 : HeapKsOff H (L.ksb s2) := by rw [h2.2.1]; exact hks
      exact WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (XJX.buf hH hO h2.1.1 (hb h0).1 h0 hj)
        (msg.buf_set.tabK hH hks2 h2.1.1.sys.ly.ksw hvr2 (hb h0).1 (hb h0).2.1 hj))
        (msg.buf_set.xv hH (hb h0).1 (hb h0).2.1 (hb h0).2.2 x2 hj)) (msg.buf_set.vk I d2.1 hTp hOK h0 hj))
        fun _ ⟨⟨⟨⟨h3, k3⟩, t3⟩, x3⟩, vk3⟩ => ⟨⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x3 k3⟩,
          d2.trans (XSd.ofK I d2.1 vk3 k3)⟩
  have hs0 : snd ∈ OS := by have := hTS snd hs 0#u64 (by simp); rwa [slotIdx0] at this
  have hr0 : rcv ∈ OS := by have := hTS rcv hr 0#u64 (by simp); rwa [slotIdx0] at this
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (P0.msg.msg_info.p0 st s snd hP) fun tag _ => ?_
  refine WP.spec_bind (Pₘ := fun e : Aeneas.Std.Array obj.Slot 3#usize => ∀ x ∈ e.val, x ≠ 0#u64 → x ∈ OS)
    ?_ fun extra hx => ?_
  · split
    · refine WP.spec_bind (ipc.lookup_extra_caps.cov hTy hs0 sb tag) fun r hr' => ?_
      rcases r with e | _
      · exact (WP.spec_ok _).2 fun x hx h0 => (hr' e rfl x hx h0).1
      · exact (WP.spec_ok _).2 fun x hx h0 => absurd (by simpa [ipc.NO_EXTRA_CAPS] using hx) h0
    · exact (WP.spec_ok _).2 fun x hx h0 => absurd (by simpa [ipc.NO_EXTRA_CAPS] using hx) h0
  refine WP.spec_bind (msg.copy_mrs.gx (I := XKV st H Cs OS Vc ia ie Ac Xq S0 s) (snd := snd) (sb := sb) (n := tag.length)
    ⟨⟨⟨⟨h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩, x0⟩ hR hB) ?_
  rintro ⟨n, s1⟩ ⟨⟨⟨⟨h1, k1⟩, t1⟩, x1⟩, sd1⟩
  try simp only [WP.uncurry'_pair]
  have c1 : XC st OS Vc s s1 := XC.keep k1 t1
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s1) Pt' := by rw [t1.1]; exact hvr
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [t1.1]; exact hks
  have S1 : XferSlots st OS s s1 := Or.inl fun z hz => k1.capA hz
  refine WP.spec_bind (Pₘ := fun r : msginfo.MessageInfo × S =>
    XJX st H Cs OS ia ie Ac Xq s r.2 ∧ XC st OS Vc s r.2 ∧ XV st H OS Vc s r.2 ∧ XferSlots st OS s r.2 ∧
      XSd st H OS Vc S0 r.2) ?_ ?_
  · unfold ipc.transfer_caps
    refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun out _ => ?_
    have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x0' _ => ?_
    simp only [obj.Slot.is_null, bind_ok]
    refine spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩) fun _ =>
      spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1, sd1⟩) fun h0 => ?_
    have hTy1 := hTy.keep k1
    refine WP.spec_bind (ipc.get_receive_slot.cov hTy1 hr0 rb) fun d hd => ?_
    have hD : XD st H OS s1 d := fun hd0 => by
      obtain ⟨hdO, hcv, hdN⟩ := hd hd0
      have hof := SlotCov.offs hH h1.sys hcv
      exact ⟨hdO, hdN, SlotCov.covZ hO hTy1 h1.sys.sys.stz.1.1 hdO hcv, hof.2.2, hof.2.1⟩
    have hDI : d ≠ 0#u64 → ¬ IslN (L.ksb s1) d := fun hd0 => by
      obtain ⟨-, hcv, -⟩ := hd hd0
      exact (SlotCov.offs hH h1.sys hcv).1
    refine WP.spec_bind (ipc.transfer_caps_loop.xjV (out := out) (i := 0#u64) hc0 hW hks1 hvr1 h1 hD hx
      (hb h0).1 (hb h0).2.1 h0 (hb h0).2.2 x1 I sd1 hirq hOK hDI) ?_
    rintro ⟨s2, o2, i⟩ ⟨h2, c2, x2, S2, sd2⟩
    exact (WP.spec_ok _).2 ⟨h2, c1.trans c2, x2, XferSlots.before (fun z hz => k1.capA hz) S2, sd2⟩
  rintro ⟨out, s2⟩ ⟨h2, c2, x2, S2, sd2⟩
  try simp only [WP.uncurry'_pair]
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s2) Pt' := by rw [c2.2.2.1]; exact hvr
  refine WP.spec_bind (Pₘ := fun s3 => XJX st H Cs OS ia ie Ac Xq s s3 ∧ XC st OS Vc s s3 ∧ XV st H OS Vc s s3 ∧
    XferSlots st OS s s3 ∧ XSd st H OS Vc S0 s3) ?_ fun s3 ⟨h3, c3, x3, S3, sd3⟩ => ?_
  · unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
      WP.spec_mono (WP.spec_and (WP.spec_and
        (XJX.regQ (Vc := Vc) hH hO hc0 h2 hvr2 hr (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1]) x2)
        (XJX.reg hH hO h2 hr (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1])))
        (XJX.regVK I sd2.1 h2 hr (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1])))
        fun _ ⟨⟨⟨h', c', x'⟩, _, k⟩, vk⟩ => ⟨h', c2.trans c', x', S2.keep fun z hz => k.capA hz,
          sd2.trans (XSd.ofK I sd2.1 vk k)⟩
  · have hvr3 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s3) Pt' := by rw [c3.2.2.1]; exact hvr
    exact WP.spec_mono (WP.spec_and (WP.spec_and
      (XJX.regQ (Vc := Vc) hH hO hc0 h3 hvr3 hr (by simp [layout.reg.BADGE, layout.reg.X0]) x3)
      (XJX.reg hH hO h3 hr (by simp [layout.reg.BADGE, layout.reg.X0])))
      (XJX.regVK I sd3.1 h3 hr (by simp [layout.reg.BADGE, layout.reg.X0])))
      fun _ ⟨⟨⟨h', c', x'⟩, _, k⟩, vk⟩ => ⟨h', c3.trans c', x', S3.keep fun z hz => k.capA hz,
        sd3.trans (XSd.ofK I sd3.1 vk k)⟩

set_option maxHeartbeats 8000000 in
/-- **`do_ipc_transfer` with the carry, the slot fact and the sidecar** (MdbXferQ's `xjS` with `XSd`). -/
theorem ipc.do_ipc_transfer.xjV (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hirq : IrqN st (L.ksb s) s) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ∧ XferSlots st OS s s' ∧
        XSd st H OS Vc s s' ⦄ := by
  have hP : P0.StoreTotal st := L.total
  have h := XJX.start B Y hbk
  have hH := P.heap
  have hO := P.os
  have hc0 := P.core0
  have hTp : TcbPlaced H.tcbs := hbk.1.choose_spec.choose_spec.tcbs
  unfold ipc.do_ipc_transfer
  have hsb : sbA rcv ∈ OS := by rw [sbA_slotIdx]; exact hTS rcv hr 2#u64 (by simp)
  refine WP.spec_bind (lookup_bufKC B hH hsb (B.ipc rcv hr)) fun rb hb => ?_
  have hOK : BufOK Uq rb := fun h0 => BufCw.bufOK hH (hb h0).1 (hb h0).2.1 (hb h0).2.2 I.fu h0
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s hP) fun ft _ => ?_
  split
  · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s false snd hP) fun sb _ => ?_
    exact ipc.do_normal_transfer.xjV hc0 P.win hks hvr P.ty hTS h hs hr hb I (XSd.refl s) hirq hOK
  · have hk : ∀ s2, (XJX st H Cs OS ia ie Ac Xq s s2 ∧ XC st OS Vc s s2 ∧ XV st H OS Vc s s2 ∧ OSKeep st OS s s2 ∧
        XSd st H OS Vc s s2) → L.ksb s2 = L.ksb s :=
      fun s2 h2 => h2.2.1.2.2.1
    refine WP.spec_mono (ipc.do_fault_transfer.gx
      (I := fun s2 => XJX st H Cs OS ia ie Ac Xq s s2 ∧ XC st OS Vc s s2 ∧ XV st H OS Vc s s2 ∧ OSKeep st OS s s2 ∧
        XSd st H OS Vc s s2)
      ⟨h, XC.refl s, XV.refl s, OSKeep.rfl' s, XSd.refl s⟩
      (fun s2 _ _ h2 hr' => WP.spec_mono (WP.spec_and (WP.spec_and (XJX.regQ (Vc := Vc) hH hO hc0 h2.1
        (by rw [hk s2 h2]; exact hvr) hr hr' h2.2.2.1) (XJX.reg hH hO h2.1 hr hr'))
        (XJX.regVK I h2.2.2.2.2.1 h2.1 hr hr'))
          fun _ ⟨⟨⟨h', c', x'⟩, _, k⟩, vk⟩ => ⟨h', h2.2.1.trans c', x', OSKeep.trans' h2.2.2.2.1 k,
            h2.2.2.2.2.trans (XSd.ofK I h2.2.2.2.2.1 vk k)⟩)
      (fun h0 s2 _ _ h2 hj => WP.spec_mono (WP.spec_and (WP.spec_and (XJX.bufQ (Vc := Vc) hH hO hc0 h2.1
        (by rw [hk s2 h2]; exact hks) (by rw [hk s2 h2]; exact hvr) (hb h0).1 (hb h0).2.1 h0 hj (hb h0).2.2 h2.2.2.1)
        (XJX.buf hH hO h2.1 (hb h0).1 h0 hj)) (msg.buf_set.vk I h2.2.2.2.2.1 hTp hOK h0 hj))
          fun _ ⟨⟨⟨h', c', x'⟩, _, k⟩, vk⟩ => ⟨h', h2.2.1.trans c', x', OSKeep.trans' h2.2.2.2.1 k,
            h2.2.2.2.2.trans (XSd.ofK I h2.2.2.2.2.1 vk k)⟩)
      (fun s2 v h2 => by
        have e := XJX.fw1Q (Vc := Vc) hH hO hc0 h2.1 (t := snd) (v := v) (by rw [hk s2 h2]; exact hvr) hs h2.2.2.1
        have C := LvC.of_blkX h2.1.blk
        have d : DF st H Cs (L.curW s2) ∅ s2 (L.wr s2 (wa snd 3392#u64) v) :=
          tcb_wr_df C hs (by simp) (by simp) (by simp) (by simp) (by unfold LvO; simp)
        have k := DFB.oskX (Bw := fun _ => False) hO h2.1.blk (fun _ _ _ _ _ h => h) (DFB.ofDF d)
        have vk := XJX.fw1VK I h2.2.2.2.2.1 h2.1 (t := snd) (v := v) hs
        exact ⟨e.1, h2.2.1.trans e.2.1, e.2.2, OSKeep.trans' h2.2.2.2.1 k,
          h2.2.2.2.2.trans (XSd.ofK I h2.2.2.2.2.1 vk k)⟩)
      (fun hc0' => WP.spec_mono (WP.spec_and (XJX.consS hH hO hc0 hA a P hSA hks hvr h
        ((hbk.2.2.1.2.2.bound snd hs hc0').1)) (XJX.consVK hA a I h ((hbk.2.2.1.2.2.bound snd hs hc0').1)))
        fun r ⟨h', vk⟩ => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, XSd.ofK I (VKeep.refl s) vk h'.2.2.2⟩)) fun s' h =>
      ⟨h.1, h.2.1, h.2.2.1, Or.inl fun z hz => h.2.2.2.1.capA hz, h.2.2.2.2⟩

end Fl4ProofsA64.P1.W7.R.ST
