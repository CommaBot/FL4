/-
P3 (aarch64, A64-P3 S3 gen 5, ruling 11:09Z step 1): **slot-word steps at entry level and the full `JAtZAX` across
`empty_slot`** — the A64 counterpart of x86's `EmptyFrame` / `DelEmpty` frame (the scheduler, IRQ and VM parts of the
relation carried over a CSpace leaf).

* **`SlotApA Z H OS kb`** (gen 5 a [J] premise here; gen 7, ruling 12:26Z item 1: moved to `P3/EntryA` as the field
  `JEntA.ap`; state-free placement facts of A64 P1's deletion tops, `MdbLiveK.DelS`): `OS` slots
  are off every SC (`ScApart`, `DelS.sca`) and off the IRQ-state words (`IrqStApart`, `DelS.irqSt`); the VCPUs of
  `Z.V` are aligned and their `TCB` / `RUN_CALLER` words lie in no `OS` slot and in no TCB's slot words (`VcOK.os` and
  `VcTy.w` with `Ω` outside the TCBs, for A64 P1's VCPU set; `Z.V` is not tied to it yet, so it is stated for `Z.V`).
* **`footN_offA`**: a word of an `OS` slot or a TCB's slot area (A64 P1's `W7.CapW T {InOS OS} ∅`, the write set of
  its slot primitives) is no `FootNA` word: node words and TCB fields by `capw_ne_node` / `capw_ne_hi` (via
  `inOS_capw`: an aligned `OS` word is an `OSOK` cap-slot word), SC words by `Ω` (`HeapOK`) and `ScApart`, the IRQ
  state words by `ksOut` and `IrqStApart`, the global `CUR_DOMAIN` / `DOMAIN_TIME` by `ksOut` and `A64Layout.kslo`,
  the VCPU words by `SlotApA.vc`.
* **`emptySlot_osA`**: `empty_slot` with a `Null` cleanup writes only such words (A64 P1's `cdt.empty_slot.os` with
  the links taken from the tree instead of `SlotTy`).
* **`empty_slot_jA`** (x86 `empty_slot_refines` + `JAtZB` frame): at `JEntA`, FL4's `empty_slot` of a non-null (gen 8: CNode or TCB)
  slot with a `Null` cleanup keeps the arch state and ends related by the **whole** `JAtZAX` (at the ghost
  `remGA Z.G x`) to an outcome of the spec's `empty_slot slot NullCap`, with A64 P1's tree facts at the new ghost.

Named premise: none (gen 7: `SlotApA` is `JEntA.ap`; the leaves take no `hA`).
-/
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.EntryA
import Fl4ProofsA64.P1.QueueVsWs
import Fl4ProofsA64.P1.QueueSlotTyEp
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- An aligned word of an `OS` slot is an `OSOK` cap-slot word. -/
theorem inOS_capw {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {b : U64} (hb : Aligned b) (h : InOS OS b) :
    W7.CapW T Ω Sg b := by
  obtain ⟨y, hy, h1, h2⟩ := h
  have hf := hO.fit y hy
  have hya : y.val % 8 = 0 := hO.al0 hy
  have hb8 : b.val % 8 = 0 := hb
  have hbl : b.val < 2 ^ 64 := b.bv.isLt
  let o : U64 := ⟨BitVec.ofNat 64 (b.val - y.val)⟩
  have ho : o.val = b.val - y.val := by
    show (BitVec.ofNat 64 (b.val - y.val)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e : wa y o = b := UScalar.eq_of_val_eq (by rw [wv hf (by omega)]; omega)
  rw [← e]; exact (hO.slot y hy).2 o (by omega) (by omega)

/-- A TCB's slot word is no word of the kernel-state block below the nodes (`SchedQueuesInvX.ksOut`). -/
theorem tlow_ksA {T Cs Ω X : Set U64} {H : Heap} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q R) {b : U64} (hl : W7.TLow T b) (h1 : (L.ksb s).val ≤ b.val)
    (h2 : b.val < (L.ksb s).val + 223488) : False := by
  obtain ⟨t, ht, K, hK, rfl⟩ := hl
  have e := field_val (q.tcbs t ht) (K := K) (by omega)
  have := q.ksOut t ht
  omega

/-- An SC word below `REFILL` is no cap-slot word of `OS` (`Ω` lies outside the TCBs; `ScApart`). -/
theorem sc_offA {T Cs X OS : Set U64} {H : Heap} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs H.omega H X s Q R) (hH : HeapOK H) (hA : ScApart H.scs H.scBits OS) {c : U64}
    {z : Nat} (hz : H c = some (.sc z)) {K : U64} (hK : K.val < 128) (hal : Aligned (wa c K)) :
    ¬ W7.CapW T {b | InOS OS b} ∅ (wa c K) := by
  have hf := hH.fits c _ hz
  have h128 : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) (hH.scmin c z hz)
  simp only [HKind.bits] at hf
  have hv : (wa c K).val = c.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  rintro (hl | ⟨⟨y, hy, h1, h2⟩, -⟩)
  · refine W7.tlow_ne_out q.tcbs (q.omega _ ⟨hal, c, _, hz, Or.inr (Or.inl ⟨z, rfl⟩), ?_⟩) hl
    unfold InObj; simp only [HKind.bits]
    exact ⟨by omega, by omega⟩
  · have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
    have := hA y hy c ⟨z, hz⟩
    rw [e] at this
    omega

/-- (gen 3's offsets) IRQ `i`'s state-word offset by value. -/
theorem irqOffA_val {i : U64} (hi : i.val < 5376) : (irqOffA i).val = 224 + 8 * i.val := by
  unfold irqOffA
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

variable {A : Type}

/-- **A slot primitive's word is no `FootNA` word** (module docstring). -/
theorem footN_offA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) :
    ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := by
  have hal := FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl
  obtain ⟨⟨Q, R, q⟩, -⟩ := E.sys.ent.bxi
  have hO := E.sys.ent.os
  have hH := E.sys.ent.heap
  have hkf : (L.ksb s).val + 788736 ≤ 2 ^ 64 := E.j.1.ksFit
  have tT : ∀ t, t ∈ Z.T → t ∈ H.tcbs := fun t ht => by rw [E.tcbs]; exact ht
  have sH : ∀ c, c ∈ Z.C → ∃ z, H c = some (.sc z) := fun c hc => by rw [← E.scs] at hc; exact hc
  have cw : ∀ b, Aligned b → W7.CapW H.tcbs {b | InOS OS b} ∅ b → W7.CapW H.tcbs H.omega H.frame b := by
    rintro b hb (hl | ⟨hi, -⟩)
    · exact Or.inl hl
    · exact inOS_capw hO hb hi
  intro b hb hw
  have hc := cw b (hal b hb) hw
  cases hb with
  | node c w hc' hw' =>
    rcases hw' with rfl | rfl | rfl | rfl <;>
      exact capw_ne_node q hc hc' (by simp [layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC,
        layout.node.IDLE_SC]) rfl
  | cur w hw' =>
    rcases hw' with rfl | rfl <;>
      exact capw_ne_node q hc q.cur (by simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME]) rfl
  | tcb t w ht hw' =>
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact capw_ne_hi q hc (tT t ht) (K := 3328#u64) (by simp) (by simp) (stA_eq t)
    · exact capw_ne_hi q hc (tT t ht) (K := 3464#u64) (by simp) (by simp) rfl
    · exact capw_ne_hi q hc (tT t ht) (K := 3520#u64) (by simp) (by simp) rfl
    · exact capw_ne_hi q hc (tT t ht) (K := 3664#u64) (by simp) (by simp) rfl
    · exact capw_ne_hi q hc (tT t ht) (K := 3672#u64) (by simp) (by simp) rfl
  | sc c hc' =>
    obtain ⟨z, hz⟩ := sH c hc'
    exact sc_offA q hH E.ap.sca hz (by simp) (hal _ (.sc _ hc')) hw
  | vcpu v w hv hw' =>
    obtain ⟨h1, h2⟩ := E.ap.vc v hv _ hw'
    rcases hw with hl | ⟨hi, -⟩
    · exact h2 hl
    · exact h1 hi
  | irq i hi =>
    have hv := irqWordA_val hkf hi
    rcases hw with hl | ⟨⟨y, hy, h1, h2⟩, -⟩
    · exact tlow_ksA q hl (by omega) (by omega)
    · have ho := irqOffA_val hi
      exact E.ap.irqSt (irqOffA i) (by omega) (by omega) y hy ⟨h1, h2⟩
  | cur2 w hw' =>
    rcases hw' with rfl | rfl <;>
      exact capw_ne_node q hc q.cur (by simp [layout.node.CONSUMED, layout.node.REPROGRAM]) rfl
  | glob w hw' =>
    have k8 : (wa (L.ksb s) 8#u64).val = (L.ksb s).val + 8 := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
    have k16 : (wa (L.ksb s) 16#u64).val = (L.ksb s).val + 16 := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
    rcases hw' with rfl | rfl <;> rcases hw with hl | ⟨⟨y, hy, h1, h2⟩, -⟩
    · exact tlow_ksA q hl (by omega) (by omega)
    · exact E.sys.sysl.ly.kslo 8#u64 (by simp) y hy ⟨h1, h2⟩
    · exact tlow_ksA q hl (by omega) (by omega)
    · exact E.sys.sysl.ly.kslo 16#u64 (by simp) y hy ⟨h1, h2⟩
  | tcb2 t w ht hw' =>
    rcases hw' with rfl | rfl
    · exact capw_ne_hi q hc (tT t ht) (K := 3448#u64) (by simp) (by simp) rfl
    · exact capw_ne_hi q hc (tT t ht) (K := 3432#u64) (by simp) (by simp) rfl
  | sc2 c hc' =>
    obtain ⟨z, hz⟩ := sH c hc'
    exact sc_offA q hH E.ap.sca hz (by simp) (hal _ (.sc2 _ hc')) hw
  | vs w hw' =>
    obtain ⟨h1, h2⟩ := E.ap.vs _ hw'
    rcases hw with hl | ⟨hi, -⟩
    · obtain ⟨t, ht, K, hK, rfl⟩ := hl
      have e := field_val (q.tcbs t ht) (K := K) (by omega)
      rcases h2 t ht with h | h <;> omega
    · exact h1 hi
  | ext w hw' =>
    obtain ⟨h1, h2⟩ := E.ap.ext _ hw'
    rcases hw with hl | ⟨hi, -⟩
    · obtain ⟨t, ht, K, hK, rfl⟩ := hl
      have e := field_val (q.tcbs t ht) (K := K) (by omega)
      rcases h2 t ht with h | h <;> omega
    · exact h1 hi

set_option maxHeartbeats 1000000 in
/-- **`empty_slot`'s write set with a `Null` cleanup** (module docstring; A64 P1's `cdt.empty_slot.os`, the slot's
`PREV` / `NEXT` links in `OS` from the tree instead of `SlotTy`). -/
theorem emptySlot_osA {ar : machine.Arch A} {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (a : A) {x : U64}
    (hx : x ∈ OS) (hpP : L.mem s (wa x 16#u64) ≠ 0#u64 → L.mem s (wa x 16#u64) ∈ OS)
    (hnN : NxA st s x ≠ 0#u64 → NxA st s x ∈ OS) :
    cdt.empty_slot st ar s a x .Null ⦃ r => WritesIn st s r.1 (W7.CapW T {b | InOS OS b} ∅) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.empty_slot
  rw [capA_eq, bind_ok]
  by_cases hn : capA st s x = .Null
  · rw [hn, is_null_t, bind_ok, if_pos rfl]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  rw [is_null_f hn, bind_ok, if_neg (by simp), slot_prev_eq, bind_ok, next_eq, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st x s hS) fun fb _ => ?_
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_bind (Pₘ := fun s1 => WritesIn st s s1 (W7.CapW T {b | InOS OS b} ∅)) ?_ fun s1 h1 => ?_
  · split
    · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
    · rename_i hp0
      exact W7.obj.Slot.set_next.capw (osw hO (hpP (by simpa using hp0)))
  refine WP.spec_bind (Pₘ := fun s2 => WritesIn st s s2 (W7.CapW T {b | InOS OS b} ∅)) ?_ fun s2 h2 => ?_
  · split
    · exact (WP.spec_ok _).2 h1
    · rename_i hn0
      have hnO := hnN (by simpa using hn0)
      refine WP.spec_bind (W7.obj.Slot.set_prev.capw (osw hO hnO)) fun s3 w3 => ?_
      refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st _ s3 hS) fun nfb _ => ?_
      split <;> exact WP.spec_mono (W7.obj.Slot.set_first_badged.capw (osw hO hnO)) fun s' w =>
        (h1.trans1 w3).trans1 w
  refine WP.spec_bind (W7.obj.Slot.clear.capw (osw hO hx)) fun s3 w3 => ?_
  rw [pcd_null]; exact (WP.spec_ok _).2 (h2.trans1 w3)

/-- **FL4's `cdt::empty_slot` refines l4v `empty_slot` with the whole relation** (module docstring; ruling 11:09Z
step 1). -/
theorem empty_slot_jA {AR : A → HwRootA → Prop} {ar : machine.Arch A} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hRO : RngOneA64 st Z.G.chains s) (hK : KindA st OS s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {xs : CslotPtr} (hxs : AbsSlotA Z.th xs) (hcn : capAtA (L.mem s) (cslotAddrA xs) ≠ .Null) :
    cdt.empty_slot st ar s a (cslotAddrA xs) .Null ⦃ q => q.2 = a ∧
      ∃ σ', ((), σ') ∈ (emptySlot (Z := Unit) xs .nullCap σ).1 ∧
        JAtZAX (L := L) AR { Z with G := remGA Z.G (cslotAddrA xs) } q.1 a σ' m ∧
        TreeA st OS (remGA Z.G (cslotAddrA xs)).chains (remGA Z.G (cslotAddrA xs)).par q.1 ∧
        RngOneA64 st (remGA Z.G (cslotAddrA xs)).chains q.1 ∧ KindA st OS q.1 ⦄ := by
  have hO := E.sys.ent.os
  have hxS : IsSlotA Z.th (cslotAddrA xs) := AbsSlotA.isSlot E.j.1.place hxs
  have hxG : cslotAddrA xs ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hxS, hcn⟩
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  refine WP.spec_mono (WP.spec_and (empty_slot_refinesA s a σ Z.G E.j.1.st E.j.1.cdt E.j.1.place hO hT hRO hK
    hsub hnul hxs hcn) (emptySlot_osA hO a (hsub _ hxS) (fun h => inOS _ (F.pvm _ hxG h))
    (fun h => inOS _ (F.nxm _ hxG h)))) ?_
  rintro q ⟨⟨har, σ', hm, hst, hcdt, hT', hRO', hK', hSS, hcs⟩, hw⟩
  refine ⟨har, σ', hm, E.j.of_slotWrites hw (fun b hw hb => footN_offA E b hb hw)
    (FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl) _ hSS hst hcdt (fun y hy => ?_)
    (PtClosedA.of_cap fun y hy => ?_), hT', hRO', hK'⟩
  · rcases hcs y hy with e | e <;> rw [e]
    · exact CapObjOkA.null Z
    · exact E.j.capObj hy
  · rcases hcs y hy with e | e
    · exact Or.inr fun ptr asid va mp h => by rw [e] at h; cases h
    · exact Or.inl e

end

end

end Fl4ProofsA64.P3
