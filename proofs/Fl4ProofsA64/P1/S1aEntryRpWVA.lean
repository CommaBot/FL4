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
  {K : capability.Cap → Prop} {Ty : S → Prop} {S0 : S}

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

/-- A register of a thread keeps the VCPU frame. -/
theorem XJX.regVK {s0 s1 s2 : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s1)
    (h : XJX st H Cs OS ia ie Ac ∅ s0 s1) {t r v : U64} (ht : t ∈ H.tcbs) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s1 r v ⦃ s2 => VKeep st H.tcbs Vc s1 s2 ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.dfX (c := L.curW s1) (Ko := ∅) (v := v) (LvC.of_blkX h.blk) ht hr)
    fun _ ⟨d, _⟩ => VKeep.ofDfW h.blk I.del.os I.del.vc I.del.sca (I.vty.keep vk) h.sys.ly.kslo d.w

/-- A TCB's `FAULT_W1` word keeps the VCPU frame. -/
theorem XJX.fw1VK {s0 s1 : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s1)
    (h : XJX st H Cs OS ia ie Ac ∅ s0 s1) {t v : U64} (ht : t ∈ H.tcbs) :
    VKeep st H.tcbs Vc s1 (L.wr s1 (wa t 3392#u64) v) :=
  VKeep.ofDfW h.blk I.del.os I.del.vc I.del.sca (I.vty.keep vk) h.sys.ly.kslo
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
    (h : XJX st H Cs OS ia ie Ac ∅ s s) {c : U64} (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => VKeep st H.tcbs Vc s r.2 ⦄ :=
  WP.spec_mono (K8.schedcontext.update_consumed.blkX hA s a c h.blk hc) fun _ ⟨-, f1, -⟩ =>
    VKeep.of_kwd8 I.del.os I.del.vc I.del.sca h.blk.1.choose_spec.choose_spec h.blk.2.2.1.1 h.blk.2.2.2.2.sub
      (fun e he => absurd he (Set.notMem_empty e)) I.vty (K8.Foot.d f1)

set_option maxHeartbeats 4000000 in
/-- **`cdt.insert` into a transfer's destination keeps the sidecar** (module docstring). -/
theorem XJX.insVK {s0 s1 : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 s1)
    (h : XJX st H Cs OS ia ie Ac ∅ s0 s1) (hW : WinOK H.tcbs H.omega) {x d : U64} (hx : x ∈ OS) (hdO : d ∈ OS)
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
    (h : XJX st H Cs OS ia ie Ac ∅ s0 s) (hD : XD st H OS s dest)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hb : BufIn H OS rb) (hK : BufK H rb) (h0 : rb ≠ 0#u64)
    (hcw : BufCw st OS s0 rb) (xv : XV st H OS Vc s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (x0 : XSd st H OS Vc S0 s) (hirq : IrqN st (L.ksb S0) S0)
    (hOK : BufOK Uq rb) (hDI : dest ≠ 0#u64 → ¬ IslN (L.ksb s) dest) :
    ipc.transfer_caps_loop st s extra ep rb out dest i ⦃ r =>
      XJX st H Cs OS ia ie Ac ∅ s0 r.1 ∧ XC st OS Vc s r.1 ∧ XV st H OS Vc s0 r.1 ∧ XferSlots st OS s r.1 ∧
        XSd st H OS Vc S0 r.1 ⦄ := by
  have hH := I.del.heap
  have hO := I.del.os
  have hS : P0.StoreTotal st := L.total
  unfold ipc.transfer_caps_loop
  apply loop.spec_decr_nat (measure := fun y => 3 - y.2.2.2.val)
    (inv := fun y => (XJX st H Cs OS ia ie Ac ∅ s0 y.1 ∧ XC st OS Vc s y.1 ∧ XV st H OS Vc s0 y.1) ∧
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

end Fl4ProofsA64.P1.W7.R.ST
