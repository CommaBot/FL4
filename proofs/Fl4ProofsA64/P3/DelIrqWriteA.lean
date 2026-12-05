/-
P3 (AArch64, delete hooks, contract §64 item 1): **the per-step record across the IRQ cleanup's state write**.

`JStage3TA.irqWriteA` is `Stage3PreemptTA`'s `workUnitsA` (a direct single-word transport, there the `WORK_UNITS`
global) at `IRQ_STATE[i]`: the write is off every word the record reads (`pp_rd_whereA`: node, TCB, SC, `other` heap
words and the two kernel globals `8`, `16`) and off the VSpace words; the spec side changes only the IRQ state at `i`
and the machine state, with the IRQ relation at the new state a hypothesis (`P3/DelIrqFrA`, `P3/DelIrqWrA`).
`HandlersActiveA` after the write: the IRQ `i` has no handler cap (the cleanup's premise, `hno`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelIrqWrA
import Fl4ProofsA64.P3.Stage3PreemptTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- The VSpace words are kept by a write of one IRQ-state word. -/
theorem JStage3TA.irq_vsrA {J5 : JSlotA S} [J7PpA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {i : U64}
    (hi : i.val < 5376) {s' : S} (w : WritesIn st s s' (fun b => b = irqWordA (L.ksb s) i)) :
    ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt → VsKeep st (L.ksb s) Pt s s' := by
  intro Pt Ub vr b hb
  exact w.mem_eq (vr.al _ hb) (J.vsr_offIrqA hi vr hb)

set_option maxHeartbeats 2000000 in
/-- **`JStage3TA` across the write of `IRQ_STATE[i]` with the spec's IRQ state and machine state changed** (module
docstring). `hno`: no `OS` slot holds the handler of `i`. -/
theorem JStage3TA.irqWriteA [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {i : U64} (hi : i.val < 5376) {s' : S} (w : WritesIn st s s' (fun b => b = irqWordA (L.ksb s) i))
    (hno : ∀ y ∈ OS, capA st s y ≠ .IrqHandler i)
    {U' : Fl4SpecA64.Irq → Fl4SpecA64.IrqState} {ms : MachineState}
    (hm : ms.underlyingMemory = σ.machineState.underlyingMemory)
    (hirq : IrqRelA (L.mem s') (L.ksb s') { σ with interruptStates := U', machineState := ms })
    {a2 : A} (har : AR a2 Z.hw) :
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a2
        { σ with interruptStates := U', machineState := ms } m ∧ OSKeep st OS s s' := by
  obtain ⟨σ2, e2⟩ : ∃ σ2 : State Unit, σ2 = { σ with interruptStates := U', machineState := ms } := ⟨_, rfl⟩
  rw [← e2] at hirq ⊢
  have kh : σ2.kheap = σ.kheap := by rw [e2]
  have um : σ2.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [e2]; exact hm
  obtain ⟨wu, ewu⟩ : ∃ wu, wu = irqWordA (L.ksb s) i := ⟨_, rfl⟩
  have hw : WritesIn st s s' (· = wu) := by rw [ewu]; exact w
  have hblk := BXI.blk J.ent.bxi
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
  have wv : wu.val = (L.ksb s).val + 224 + 8 * i.val := by rw [ewu]; exact irqWordA_val J.sr.ksFit hi
  have ha : Aligned wu := by
    have := J.sr.toSchedSRN.ksb_al
    show _ % 8 = 0
    omega
  have hSg := hblk.2.2.2.2
  have hoff := irqOffA_val hi
  have hΩ : wu ∈ H.omega := by
    rw [ewu]; exact hSg.ksΩ (irqOffA i) (by omega) (by omega)
  have hnS : wu ∉ H.frame := fun hs => by
    have := hSg.ks _ hs
    omega
  have kb : L.ksb s' = L.ksb s := w.1
  have memk : ∀ b, Aligned b → b ≠ wu → L.mem s' b = L.mem s b := fun b hb ne => hw.mem_eq hb ne
  have C := LvC.of_blk hblk
  have blk2 : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' :=
    (blk_of_capw hblk hw (fun b e => by subst e; exact Or.inr ⟨hΩ, hnS⟩)).1
  have hvw : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ wu := fun b hb =>
    ⟨J.vsOk.al b hb, fun e => J.vsr_offIrqA hi J.vsOk hb (e.trans ewu)⟩
  have hvsT := (utVsPt_keepA (s' := s') J.ent.vs kb (fun b hb => memk b (hvw b hb).1 (hvw b hb).2)).1
  -- heap objects other than `other` ones are off the state block
  have offK : ∀ q k, H q = some k → (∀ y, k ≠ .other y) → ∀ b : U64, q.val ≤ b.val → b.val < q.val + 2 ^ k.bits →
      b ≠ wu := by
    intro q k hq ne b h1 h2 e
    rw [e, wv] at h1 h2
    rcases J.ko.1 q k hq ne with g | g <;> omega
  -- the write is off the record's words
  have hW : ∀ b, b = wu → ¬ UtRdA st Z N E Rp Bf m s σ b := by
    intro b e hrd
    have hom := C.om wu hΩ
    have tcbOff : ∀ t ∈ Z.T, ¬ (t.val ≤ b.val ∧ b.val < t.val + 4096) := by
      intro t ht h
      have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      rw [e] at h
      rcases hom.2.1 t htH with g | g <;> omega
    cases pp_rd_whereA J hrd with
    | tcb t ht h1 h2 => exact tcbOff t ht ⟨by omega, h2⟩
    | ibuf t ht h =>
      have g := pp_sbValA J ht
      refine tcbOff t ht ?_
      rcases h with h | h <;> rw [h] <;> omega
    | other q len hq h1 h2 =>
      have g := J.j.1.place.ks q _ hq (fun h => by cases J.j.1.place.irqK hq h)
      simp only [ObjKindA.size, ksSizeA] at g
      rw [e, wv] at h1 h2
      omega
    | sc c y k hc hk h =>
      have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
      obtain ⟨z, hz⟩ := hcH
      have hsz := (J.scSize c hc y k hk).1
      have eb : H.scBits c = z := by simp [Heap.scBits, hz]
      rw [eb] at hsz
      obtain ⟨g1, g2⟩ := h
      refine offK c _ hz (fun _ h => by cases h) b g1 (lt_of_lt_of_le g2 ?_) e
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hsz) _
    | node c o hc ho h =>
      have v' : b.val = L.nodeBase s c + o.val := by rw [h]; exact nodeAt_val (J.sq.nodes c hc) ho
      have hc' : c ∈ Z.Cs := hc
      rcases hom.2.2 c hc' with g | g <;> (rw [e] at v'; omega)
    | glob o ho h =>
      have v' : b.val = (L.ksb s).val + o.val := by
        rw [h, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, wv] at v'
      omega
  have H2 : UtCnStepIA σ σ2 :=
    ⟨by rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun q => Or.inl (by rw [kh]), um⟩
  have HS : SpecSchedIA σ σ2 :=
    { kh := fun q => Or.inl (by rw [kh])
      irqN := by rw [e2]
      asid := by rw [e2]
      vcur := by rw [e2]
      cdt := by rw [e2]
      orig := by rw [e2] }
  have SSz : SSzA σ σ2 := fun q y n h => ⟨y, by rw [← kh]; exact h⟩
  have osk : OSKeep st OS s s' := J.osKeep_irqA hi w
  -- the scheduler queues
  have sq2 : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    have hom := C.om wu hΩ
    refine utFr_sqA (Sg := H.frame) J.sq hw (fun y hy K h1 h2 h3 => ?_) (fun c hc o ho h8 => ?_) (fun b hb => ?_)
      (fun q hq => ?_)
    · have f := J.ent.heap.fits y .tcb hy
      have al := J.ent.heap.align y .tcb hy
      simp only [HKind.bits] at f al
      have ev : (wa y K).val = y.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by unfold Aligned; rw [ev]; omega, fun e => ?_⟩
      have g := congrArg UScalar.val e
      rw [ev] at g
      rcases hom.2.1 y hy with k | k <;> omega
    · refine ⟨nodeAt_aligned (J.sq.nodes c hc) ho h8, fun e => ?_⟩
      have g : (L.nodeAt s c o).val = L.nodeBase s c + o.val := nodeAt_val (J.sq.nodes c hc) ho
      rw [e] at g
      rcases hom.2.2 c hc with k | k <;> omega
    · have g := C.sub b hb
      exact ⟨(C.om b g).1, fun e => hnS (e ▸ hb)⟩
    · have hk : ∃ k, H q = some k ∧ (∀ y, k ≠ .other y) ∧ 4 ≤ k.bits := by
        rcases hq with h | h
        · exact ⟨_, h, fun _ g => (by cases g), by simp [HKind.bits]⟩
        · exact ⟨_, h, fun _ g => (by cases g), by simp [HKind.bits]⟩
      obtain ⟨k, hk, ne, b4⟩ := hk
      have al := J.ent.heap.align q k hk
      have f := J.ent.heap.fits q k hk
      have h16 : 2 ^ 4 ≤ 2 ^ k.bits := Nat.pow_le_pow_right (by decide) b4
      have h8 : 8 ∣ q.val := by
        have : 2 ^ 3 ∣ 2 ^ k.bits := Nat.pow_dvd_pow 2 (by omega)
        exact (show (8 : Nat) ∣ 2 ^ k.bits from this).trans (Nat.dvd_of_mod_eq_zero al)
      have eh : (epHeadA q).val = q.val := by simp [epHeadA]
      have et : (epTSA q).val = q.val + 8 := by
        unfold epTSA
        have e8 : (layout.ep.TAIL_STATE : U64).val = 8 := by unfold layout.ep.TAIL_STATE; rfl
        rw [wa_valP, e8]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨by unfold Aligned; rw [eh]; omega, offK q k hk ne _ (by omega) (by omega),
        by unfold Aligned; rw [et]; omega, offK q k hk ne _ (by omega) (by omega)⟩
  have hTable (ti : U64) : L.mem s' (wa (L.ksb s) (AtOff ti)) = L.mem s (wa (L.ksb s) (AtOff ti)) := by
    have h := hvw _ (.inr (asW_at _ ti))
    exact memk _ h.1 h.2
  have tAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun t ht K h1 h2 =>
    field_aligned (J.sr.core.tcbs t ht) h1 h2
  have sbAl : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64) := by
    intro t ht
    have g := pp_sbValA J ht
    have al := (J.sr.core.tcbs t ht).align
    refine ⟨tAl t ht _ (by simp) (by simp), by unfold Aligned; rw [g.1]; omega, by unfold Aligned; rw [g.2]; omega⟩
  have rAl : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r) := by
    intro r hr'
    obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr'
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    constructor <;> show _ % 8 = 0 <;> omega
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  -- the IRQ handlers after the write: `i` has none, every other IRQ state word is kept
  have hne : ∀ j : U64, j.val < 5376 → j ≠ i → L.mem s' (irqStAddrA (L.ksb s) j) = L.mem s (irqStAddrA (L.ksb s) j) := by
    intro j hj hji
    have eI : irqStAddrA (L.ksb s) j = irqWordA (L.ksb s) j := rfl
    have hv := irqWordA_val J.sr.ksFit hj
    have hal : Aligned (irqWordA (L.ksb s) j) := by
      have := J.sr.toSchedSRN.ksb_al
      show _ % 8 = 0
      omega
    rw [eI]
    refine memk _ hal (fun e => hji ?_)
    apply UScalar.eq_of_val_eq
    rw [e, wv] at hv
    omega
  have j5 : J5A st Z H OS s' σ2 m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      fun y hy j k => by
        have hyOS := ((hTr.lk.members y).1 hy).1
        have k0 : capA st s y = .IrqHandler j := by rw [← osk.capA hyOS]; exact k
        obtain ⟨h1, h2⟩ := J.j5.1.2.2 y hy j k0
        refine ⟨h1, ?_⟩
        by_cases e : j = i
        · exact absurd (e ▸ k0) (hno y hyOS)
        · rw [kb, hne j h1 e]; exact h2⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  have j7 : J7 Z H OS s' σ2 m :=
    J7PpKA.keep (st := st) _ _ _ _ _ σ σ2 _ J.j7 kb osk (J.irq_vsrA hi w)
  refine ⟨?_, osk⟩
  have tK : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K h1 h2
    have hta := J.sr.core.tcbs t ht
    refine memk _ (tAl t ht K h1 h2) (fun e => ?_)
    have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have ev : (wa t K).val = t.val + K.val := by
      have f := hta.fits
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    rw [e, wv] at ev
    rcases (C.om wu hΩ).2.1 t htH with g | g <;> omega
  have runVcpu : RunVcpuInv st Z.T s' := J.runVcpu.keep
    (fun t ht => by rw [stA_eq]; exact tK t ht _ (by simp) (by simp))
    (fun t ht => tK t ht 3672#u64 (by simp) (by simp))
  have vr' : ∀ sc ∈ Z.C, ∀ r ∈ stack sc, RBlk st s' r := J.vr_keepA
    (fun r hr => by
      obtain ⟨e, al⟩ := J.rTcbValA hr
      have rep := J.iplaced.e.rep r hr
      exact memk _ al (offK r .reply (J.utIpc.reply r hr) (fun _ h => by cases h) _ (by omega)
        (by simp only [HKind.bits]; omega)))
    (fun t ht => by rw [stA_eq]; exact tK t ht _ (by simp) (by simp))
  exact JStage3TA.of_irqWr (blkQ := J.blkQ.keepA (fun t ht => tK t ht 3336#u64 (by simp) (by simp))
      (fun _ _ x' hx => Or.inr ⟨x', by rwa [kh] at hx, rfl⟩) (fun _ _ h => by rw [kh]; exact h)
      (fun _ _ h => by rw [kh]; exact h)) J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hi w HS SSz (QKeepA.of_kheap kh ⟨by rw [e2], by rw [e2], by rw [e2], by rw [e2]⟩) hirq um har
    (fun _ _ => rfl) (fun t ht y hy => J.bufAl t ht y (by rw [← kh]; exact hy))
    (ppEntA3 J.ent blk2 kb hvsT) sq2 (poolOff_keepTableA (Z := Z) J.poolOff kb hTable)
    (utFrI_schedSRA hw hW H2 J.sr) (utCnI_scCovA J.scCov H2) (utFrI_epA hw hW H2 J.ep J.iplaced.e)
    (utFrI_ntfnA hw hW H2 J.ntfn J.iplaced.n) (utFrI_replyA hw hW H2 J.reply rAl)
    (utFrI_bufCoverA hw hW H2 J.bufCover sbAl) (utCnI_idleNoFaultA J.idleNoFault H2)
    (utFrI_mcpA hw hW H2 J.mcp fun t ht => ⟨tAl t ht _ (by simp) (by simp), tAl t ht _ (by simp) (by simp)⟩)
    (utFrI_yieldA hw hW H2 J.yieldRel fun t ht => tAl t ht _ (by simp) (by simp))
    (utCnI_sinvA J.sinv H2 (SpecIrqA.of_eq J.sinv.irqN kh (by rw [e2])))
    (J.sidle.congr kh (by rw [e2]) (by rw [e2]; exact BitVec.le_refl _)) runVcpu vr' (fun u => by rw [e2]; exact J.noSwitch u)
    (J.sact.congr kh (by rw [e2]) (by rw [e2]) (by rw [e2])) j5 j7

end

end

end Fl4ProofsA64.P3
