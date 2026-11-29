/-
# P2 (AArch64): the trap arm's fault fast path, its tail from the handler running (UnknownSyscall)

AArch64's own text, the UnknownSyscall twin of `faultTail3.guardVm` (`P2/AccessVmTail.lean`):

* **`faultTail3.guardW`**: `faultTail3.guardVm` with the fast path's writes up to `s14` given as a hypothesis,
  `MidW` and some extra words `Ex` that are no `Ω` word, no TCB word of `T` and no word of this core's node (the
  VM fault: `Ex` empty; the trap arm: the handler's buffer words), for any faulting thread `t ∈ T`;
* **`faultTail3.guardUs`**: the tail of the trap arm's fast path (`UsMid14`, `usMid14_wi`), when the handler's
  buffer words (looked up at `X`) are outside the TCBs and nodes and no `Ω` word (`hbo`; at the path level the
  AArch64 counterpart of x86_64's `SlAccJ.fbuf` [J]: the buffer's words are user words, which `UserOK` places
  off every kernel object).

Premises: none of its own (`hbo` is a hypothesis of the lemma).
-/
import Fl4ProofsA64.P2.AccessTrapMid
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section tailG
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **The fault fast path's tail on `gS`, its writes up to `s14` given** (`faultTail3.guardVm` with `VmMid14`
replaced by `W14`: `MidW` and words `Ex` off `Ω`, the TCBs and this core's node). -/
theorem faultTail3.guardW {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {X s14 : S} {a : A} {t ptr badge d rr : U64}
    {r : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hAs : AsidOff (L := L) Ω Sg X) (hpH : H ptr = some .ep)
    (htT : t ∈ T) (hc : FaultChecks st X t ptr badge d rr)
    (hy0 : L.mem X (yieldA d) = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64)
    (K : VmTailAcc (L := L) Z R W X d) (hSW : SWr gS st d sched.TS_RUNNING)
    {Ex : U64 → Prop}
    (W14 : WritesIn st X s14 (fun b => MidW ((L.epQ X ptr).end ≠ d) t ptr d (L.mem X (nextA .Ep d)) rr b ∨ Ex b))
    (hEo : ∀ b ∈ Ω, ¬ Ex b)
    (hEt : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → ¬ Ex (core.num.U64.wrapping_add y K'))
    (hEn : ∀ o : U64, o.val < 4288 → ¬ Ex (L.nodeAt X (L.cpu X) o))
    (h : faultTail3 st ar s14 a d = ok r) :
    faultTail3 gS ar s14 a d = ok r := by
  -- the queue, the reply object and the endpoint at `X`
  have hst1 : L.epState X ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans hc.ep)
  have hhd : d = L.mem X (epHeadA ptr) := ok_inj_ff (hc.head.symm.trans (ep_head_ok _ ptr))
  have Qf := vm_qf hI hpH hst1 hhd
  obtain ⟨hdT, -, hds⟩ := Qf d (Or.inl rfl)
  have hrr : rr = L.mem X (replyA d) :=
    ok_inj_ff (hc.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ d)))
  have hEP := vm_epPl hI hpH
  obtain ⟨⟨Q, RQ, hSQ⟩, hB, ⟨hO, hRI, hXe⟩, hSg, hS⟩ := hI
  have hrR : rr ∈ Rp := by rw [hrr]; exact (hRI.recv d hdT hds (by rw [← hrr]; exact hc.r0)).1
  have hrP := hO.rp rr hrR
  have hT := hSQ.tcbs
  have hN := hSQ.nodes _ hSQ.cur
  have hcC := hSQ.cur
  have hΩ := hSQ.omega
  have htA := hT _ htT
  have hdA := hT d hdT
  obtain ⟨E, EQ, w1, -, w3, -, -, w6⟩ := hSQ.eps
  have hpE : ptr ∈ E := (w6.2.2.1 ptr).2 (Or.inl hpH)
  have hEN := (w1 ptr hpE).2.1
  have hEΩ := w3 ptr hpE
  have HF := here_facts (L := L) hc.here
  have hX0 := hXe.toScExtra0
  -- the SCs
  have scΩ : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → b ∈ Ω := fun c hc' b hb hin => hO.scW c hc' b hb hin
  have scSg : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → b ∈ Sg := fun c hc' b hb hin =>
    (hS.all c hc').2.2 b hb hin
  have hdsc : L.mem X (scA d) ∈ Scs := (hX0.bound d hdT HF.sc).1
  have hact : L.mem X (scA d) ∈ Ac :=
    hB.sact d hdT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hds)))))))) HF.sc
  have hWX : RefillsWF st X (L.mem X (scA d)) (Z (L.mem X (scA d))) :=
    (hS.all _ hdsc).1 ((hS.act _ hdsc).1 hact)
  -- the reply object's `TCB` word
  have hrv' : (rTcbA rr).val = rr.val := rTcbA_val hrP
  have ar0 : Aligned (rTcbA rr) := by unfold Aligned; rw [hrv']; omega
  have hrS : rTcbA rr ∈ Sg := hO.rpW rr hrR _ ar0 (by rw [hrv']) (by rw [hrv']; omega)
  have hrΩ : rTcbA rr ∈ Ω := hS.sub _ hrS
  have nrt : ∀ c ∈ Scs, ∀ b, InSC c (Z c) b → b ≠ rTcbA rr := fun c hc' b hin e => by
    have := hO.rpSc rr hrR c hc'
    rw [e] at hin; unfold InSC at hin; rw [hrv'] at hin; omega
  have hroT : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → rTcbA rr ≠ core.num.U64.wrapping_add y K' :=
    fun y hy K' hK e => out_ne_field (hΩ _ hrΩ) hy (hT y hy) hK (congrArg UScalar.val e).symm
  -- the fast path's writes up to `s14`
  have hnxT : (L.epQ X ptr).end ≠ d → L.mem X (nextA .Ep d) ∈ T := fun hq => (Qf _ (Or.inr ⟨hq, rfl⟩)).1
  have k14 : L.ksb s14 = L.ksb X := W14.1
  have c14 : L.cpu s14 = L.cpu X := W14.2.1
  have kΩ14 : ∀ b ∈ Ω, b ≠ rTcbA rr → L.mem s14 b = L.mem X b := fun b hb hr =>
    W14.mem_eq (hΩ b hb).1 fun hm => hm.elim (midW_out hT htT hdT hnxT (hΩ b hb) (hEΩ b hb) hEP hr) (hEo b hb)
  have kT14 : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → KeepOff K'.val →
      L.mem s14 (core.num.U64.wrapping_add y K') = L.mem X (core.num.U64.wrapping_add y K') :=
    fun y hy K' hK h8 ho => W14.mem_eq (field_aligned (hT y hy) hK h8)
      fun hm => hm.elim (midW_tcb hT htT hdT hnxT hy hEP (hroT y hy K' hK) hK ho) (hEt y hy K' hK)
  have esc14 : L.mem s14 (scA d) = L.mem X (scA d) := by
    rw [scA_eq]; exact kT14 d hdT 3464#u64 (by simp) (by simp) (by simp [KeepOff])
  have hW14 : RefillsWF st s14 (L.mem X (scA d)) (Z (L.mem X (scA d))) :=
    hWX.agree fun b hb hin => kΩ14 b (scΩ _ hdsc b hb hin) (nrt _ hdsc b hin)
  have nA14 : L.nodeA s14 layout.node.REPROGRAM = L.nodeAt X (L.cpu X) layout.node.REPROGRAM := by
    unfold LawfulStore.nodeA; rw [c14, nodeAt_of_ksb k14]
  have hrep14 : Aligned (L.nodeA s14 layout.node.REPROGRAM) ∧
      Outside (L.nodeA s14 layout.node.REPROGRAM) (L.mem X (scA d)) (Z (L.mem X (scA d))) := by
    rw [nA14]
    exact ⟨nodeAt_aligned hN (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]),
      node_out_place (scΩ _ hdsc) hΩ hcC hN (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])⟩
  -- the real tail up to `switch_to`
  have h0 := h
  rw [faultTail3_pre] at h
  obtain ⟨Y, hY, hsw⟩ := bind_eq_ok h
  obtain ⟨s15, h15, eY⟩ := t3Pre_inv hY
  rw [esc14] at h15
  have W15 : WritesIn st s14 s15 (fun b => InRing (L.mem X (scA d)) (Z (L.mem X (scA d))) b ∨
      b = L.nodeA s14 layout.node.REPROGRAM) ∧ RefillsWF st s15 (L.mem X (scA d)) (Z (L.mem X (scA d))) := by
    rcases h15 with rfl | h15
    · exact ⟨WritesIn.refl _ _, hW14⟩
    · exact ⟨post_of_ok (sporadic.unblock_check.fr hW14 hrep14) h15,
        post_of_ok (sporadic.unblock_check.wf hW14 hrep14) h15⟩
  have nA : Aligned (nextA .Sched d) := by unfold nextA nextOff; exact field_aligned hdA (by simp) (by simp)
  have pA : Aligned (prevA .Sched d) := by unfold prevA prevOff; exact field_aligned hdA (by simp) (by simp)
  have WY : WritesIn st s15 Y (fun b => b = nextA .Sched d ∨ b = prevA .Sched d) := by
    rw [eY]; exact (writesIn_wr nA).trans (writesIn_wr pA)
  have WXY := (W14.trans W15.1).trans WY
  have kY : L.ksb Y = L.ksb X := WXY.1
  have cY : L.cpu Y = L.cpu X := WXY.2.1
  -- what `Y` keeps
  have kΩY : ∀ b ∈ Ω, b ≠ rTcbA rr → ¬ InRing (L.mem X (scA d)) (Z (L.mem X (scA d))) b →
      L.mem Y b = L.mem X b := fun b hb hr hR => WXY.mem_eq (hΩ b hb).1 (by
    rintro (((hm | hm) | hR' | e) | e | e)
    · exact midW_out hT htT hdT hnxT (hΩ b hb) (hEΩ b hb) hEP hr hm
    · exact hEo b hb hm
    · exact hR hR'
    · rw [nA14] at e
      exact out_ne_node (hΩ b hb) hcC hN (by simp [layout.node.REPROGRAM]) (congrArg UScalar.val e).symm
    · exact out_ne_field (hΩ b hb) hdT hdA (K := 3480#u64) (by simp) (congrArg UScalar.val e).symm
    · exact out_ne_field (hΩ b hb) hdT hdA (K := 3488#u64) (by simp) (congrArg UScalar.val e).symm)
  have kTY : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → KeepOff K'.val →
      L.mem Y (core.num.U64.wrapping_add y K') = L.mem X (core.num.U64.wrapping_add y K') := by
    intro y hy K' hK h8 ho
    have hyA := hT y hy
    refine WXY.mem_eq (field_aligned hyA hK h8) ?_
    rintro (((hm | hm) | hR | e) | e | e)
    · exact midW_tcb hT htT hdT hnxT hy hEP (hroT y hy K' hK) hK ho hm
    · exact hEt y hy K' hK hm
    · exact out_ne_field (hΩ _ (scΩ _ hdsc _ (field_aligned hyA hK h8) ⟨by have := hR.1; omega, hR.2⟩)) hy hyA hK rfl
    · rw [nA14] at e
      exact node_ne_field hN (by simp [layout.node.REPROGRAM]) hy hyA hK e.symm
    · exact field_ne hyA hdA hK (K2 := 3480#u64) (by simp) (fun _ => by simpa using ho.2.2.2.2.2.2.1) e
    · exact field_ne hyA hdA hK (K2 := 3488#u64) (by simp) (fun _ => by simpa using ho.2.2.2.2.2.2.2.1) e
  have kNY : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 56 →
      L.mem Y (L.nodeAt X (L.cpu X) o) = L.mem X (L.nodeAt X (L.cpu X) o) := by
    intro o ho h8 h56
    refine WXY.mem_eq (nodeAt_aligned hN ho h8) ?_
    rintro (((hm | hm) | hR | e) | e | e)
    · exact midW_node hT htT hdT hnxT hN ho hEN hcC hEP
        (fun e => out_ne_node (hΩ _ hrΩ) hcC hN ho (congrArg UScalar.val e.symm)) hm
    · exact hEn o ho hm
    · exact out_ne_node (hΩ _ (scΩ _ hdsc _ (nodeAt_aligned hN ho h8) ⟨by have := hR.1; omega, hR.2⟩)) hcC hN ho rfl
    · rw [nA14] at e
      have := congrArg UScalar.val e
      rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.REPROGRAM])] at this
      simp [layout.node.REPROGRAM] at this; omega
    · exact node_ne_field hN ho hdT hdA (K := 3480#u64) (by simp) e
    · exact node_ne_field hN ho hdT hdA (K := 3488#u64) (by simp) e
  have eNY : ∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt X (L.cpu X) o := fun o => by rw [cY, nodeAt_of_ksb kY]
  have ecY : L.cscW Y = L.cscW X := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [eNY]
    exact kNY _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have escY : L.mem Y (scA d) = L.mem X (scA d) := by
    rw [scA_eq]; exact kTY d hdT 3464#u64 (by simp) (by simp) (by simp [KeepOff])
  have eyY : L.mem Y (yieldA d) = 0#u64 := by
    rw [show yieldA d = core.num.U64.wrapping_add d 3472#u64 from rfl,
      kTY d hdT 3472#u64 (by simp) (by simp) (by simp [KeepOff])]
    exact hy0
  have erY : L.mem Y (runVcpuA d) = 0#u64 := by
    rw [show runVcpuA d = core.num.U64.wrapping_add d 3672#u64 from rfl,
      kTY d hdT 3672#u64 (by simp) (by simp) (by simp [KeepOff])]
    exact hrv
  have hWY : RefillsWF st Y (L.mem X (scA d)) (Z (L.mem X (scA d))) :=
    W15.2.agree fun b hb hin => WY.mem_eq hb (by
      have hbo := hΩ _ (scΩ _ hdsc b hb hin)
      rintro (e | e)
      · exact out_ne_field hbo hdT hdA (K := 3480#u64) (by simp) (congrArg UScalar.val e).symm
      · exact out_ne_field hbo hdT hdA (K := 3488#u64) (by simp) (congrArg UScalar.val e).symm)
  have P : TailPld (L := L) T Cs Ω Y d := (⟨hT, hdT, hN, hcC, hΩ⟩ : TailPld (L := L) T Cs Ω X d).ksb kY cY
  -- the current SC
  have hcs : L.cscW X ∈ Scs := hX0.cur
  have hcq0 : SCq st X Ω (L.cscW X) (Z (L.cscW X)) := by
    obtain ⟨hP, hz⟩ := hO.sc _ hcs
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    obtain ⟨a1, a2, a3⟩ := maxA_facts hO hcs
    exact ⟨(hS.all _ hcs).1, scΩ _ hcs,
      ⟨⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩, by unfold Aligned; rw [hv, hcv]; omega⟩, ⟨a2, a3⟩, a1⟩
  have scY : ∀ q ∈ Scs, q ≠ L.mem X (scA d) → ∀ b, Aligned b → InSC q (Z q) b → L.mem Y b = L.mem X b := by
    intro q hq hne b hb hin
    refine kΩY b (scΩ _ hq b hb hin) (nrt _ hq b hin) fun hR => ?_
    have := hO.scDisj _ hq _ hdsc hne
    unfold InSC at hin; unfold InRing at hR; omega
  have hcY : SCq st Y Ω (L.cscW Y) (Z (L.cscW Y)) := by
    rw [ecY]
    refine ⟨fun hm => ?_, hcq0.2.1, hcq0.2.2⟩
    by_cases hcd : L.cscW X = L.mem X (scA d)
    · rw [hcd]; exact hWY
    · have agC := scY _ hcs hcd
      have em : L.rmax Y (L.cscW X) = L.rmax X (L.cscW X) := by
        obtain ⟨a1, a2, a3⟩ := maxA_facts hO hcs
        exact agC _ a1 ⟨a2, a3⟩
      exact (hcq0.1 (em ▸ hm)).agree agC
  have htY : L.mem Y (scA d) ≠ L.cscW Y → SCin st Y Ω (L.mem Y (scA d)) (Z (L.mem Y (scA d))) ∧
      ∀ b, InSC (L.mem Y (scA d)) (Z (L.mem Y (scA d))) b → Outside b (L.cscW Y) (Z (L.cscW Y)) := by
    rw [escY, ecY]
    intro hne
    refine ⟨⟨hWY, scΩ _ hdsc⟩, fun b hin => ?_⟩
    have := hO.scDisj _ hdsc _ hcs hne
    unfold InSC at hin; unfold Outside; omega
  have hactY : L.mem Y (scA d) = L.cscW Y → L.rmax Y (L.cscW Y) ≠ 0#u64 := by
    intro e
    rw [← e, escY]
    intro h0
    have hm := hWY.min_le
    rw [h0] at hm
    simp [sporadic.MIN_REFILLS] at hm
  -- the release head and the earliest timer
  have hrhY : L.mem Y (rhA (L := L) Y) = L.mem X (rhA (L := L) X) := by
    show L.mem Y (L.nodeAt Y (L.cpu Y) _) = _
    rw [eNY]
    exact kNY _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD])
  have htmY : L.mem Y (tmA (L := L) Y) = L.mem X (tmA (L := L) X) := by
    show L.mem Y (L.nodeAt Y (L.cpu Y) _) = _
    rw [eNY]
    exact kNY _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
  have rhF : L.mem X (rhA (L := L) X) ≠ 0#u64 → L.mem X (rhA (L := L) X) ∈ T ∧
      L.mem X (scA (L.mem X (rhA (L := L) X))) ∈ Scs ∧ L.mem X (scA (L.mem X (rhA (L := L) X))) ∈ Ac := by
    intro h0
    have hq := hSQ.release _ hcC
    have hhd : (L.relQ X (L.cpu X)).head = (RQ (L.cpu X)).headD 0#u64 := hq.head
    cases hl : RQ (L.cpu X) with
    | nil => rw [hl] at hhd; exact absurd hhd h0
    | cons y ys =>
      rw [hl] at hhd
      have e : L.mem X (rhA (L := L) X) = y := hhd
      have hyR : y ∈ RQ (L.cpu X) := by rw [hl]; simp
      have hyT := hq.mem y hyR
      have haf := hSQ.inR _ hcC y hyR
      have hfl : (L.mem X (inqA y) &&& sched.Q_RELEASE) ≠ 0#u64 :=
        (hSQ.released y hyT).2 (by rw [haf]; exact hyR)
      have hs0 := hB.r y hyT hfl
      rw [e]
      exact ⟨hyT, (hX0.bound y hyT hs0).1, hB.sact y hyT (Or.inr (Or.inl hfl)) hs0⟩
  have hrhG : L.mem Y (rhA (L := L) Y) ≠ 0#u64 → L.mem Y (rhA (L := L) Y) ∈ T ∧
      R (scA (L.mem Y (rhA (L := L) Y))) ∧
      ∃ zq, SCin st Y Ω (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq ∧
        (∀ b, Aligned b → InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq b → R b) ∧
        (L.mem Y (scA (L.mem Y (rhA (L := L) Y))) ≠ L.cscW Y →
          ∀ b, InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq b → Outside b (L.cscW Y) (Z (L.cscW Y))) ∧
        (L.mem Y (scA (L.mem Y (rhA (L := L) Y))) ≠ L.mem Y (scA d) → L.mem Y (scA d) ≠ L.cscW Y →
          ∀ b, InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq b →
            Outside b (L.mem Y (scA d)) (Z (L.mem Y (scA d)))) := by
    rw [hrhY]
    intro h0
    obtain ⟨hyT, hqS, hqA⟩ := rhF h0
    obtain ⟨kr1, kr2⟩ := K.rh h0
    have esY : L.mem Y (scA (L.mem X (rhA (L := L) X))) = L.mem X (scA (L.mem X (rhA (L := L) X))) := by
      rw [scA_eq]; exact kTY _ hyT 3464#u64 (by simp) (by simp) (by simp [KeepOff])
    rw [esY, escY, ecY]
    generalize L.mem X (scA (L.mem X (rhA (L := L) X))) = q at hqS hqA kr2 ⊢
    refine ⟨hyT, kr1, Z q, ⟨?_, scΩ _ hqS⟩, kr2, ?_, ?_⟩
    · by_cases hqd : q = L.mem X (scA d)
      · rw [hqd]; exact hWY
      · exact ((hS.all _ hqS).1 ((hS.act _ hqS).1 hqA)).agree (scY q hqS hqd)
    · intro hne b hin
      have := hO.scDisj _ hqS _ hcs hne
      unfold InSC at hin; unfold Outside; omega
    · intro hne _ b hin
      have := hO.scDisj _ hqS _ hdsc hne
      unfold InSC at hin; unfold Outside; omega
  have htmG : L.mem Y (tmA (L := L) Y) ≠ 0#u64 → L.mem Y (tmA (L := L) Y) ∈ T ∧
      R (core.num.U64.wrapping_add (L.mem Y (tmA (L := L) Y)) 3528#u64) := by
    rw [htmY]
    intro h0
    exact ⟨(hX0.tm.min _ hcC).resolve_left h0, K.tm h0⟩
  -- `set_vm_root`'s words
  have hRV : VmRootR (L := L) R Y d := K.vr.keep kY erY fun hi hhi => by
    obtain ⟨hΩa, hSa, -⟩ := hAs hi hhi
    exact kΩY _ hΩa (fun e => hSa (e ▸ hrS))
      fun hR => hSa (scSg _ hdsc _ (hΩ _ hΩa).1 ⟨by have := hR.1; omega, hR.2⟩)
  have hNdY : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeA Y o) ∧ W (L.nodeA Y o) := fun o ho h8 => by
    show R (L.nodeAt Y (L.cpu Y) o) ∧ W (L.nodeAt Y (L.cpu Y) o)
    rw [eNY]; exact K.nd o ho h8
  have hSw := fastpath.switch_to.guard (gS := gS) hA Y a P hcY htY hactY eyY hrhG htmG hRV hNdY
    (by rw [kY]; exact K.dt) (by rw [ecY]; exact K.csc) (fun _ => by rw [escY]; exact K.dsc)
    K.dsc0 K.dyt K.dst K.dfi K.dni hSW K.diq
  -- `t3Pre` on `gS`
  have hpre := t3Pre.guard (gS := gS) s14 d K.dsc0 (by rw [esc14]; exact K.spo)
    (by rw [c14, nodeAt_of_ksb k14]
        exact (K.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1)
    (fun _ => by
      rw [esc14]
      refine sporadic.unblock_check.guardS K.dsc hW14 hrep14 ?_ ?_
      · show R (L.nodeAt s14 (L.cpu s14) _)
        rw [c14, nodeAt_of_ksb k14]
        exact (K.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
      · rw [nA14]
        exact (K.nd _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])).2)
    K.dsw.1 K.dsw.2
  refine (faultTail3.guard_eq (gS := gS) ar s14 a d hpre fun s17 h17 => ?_).trans h0
  obtain rfl : s17 = Y := ok_inj_ff (h17.symm.trans hY)
  exact hSw

set_option maxHeartbeats 2000000 in
/-- **The trap arm's tail on `gS`** (UnknownSyscall): from the state `s14` of `UsMid14` from `X`, `faultTail3` on
`gS` is the real run, under `faultTail3.guardVm`'s hypotheses and `hbo`: the handler's buffer words (its lookup at
`X`) are outside the TCBs of `T` and the nodes, and no `Ω` word. -/
theorem faultTail3.guardUs {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {X s14 : S} {a : A} {t n ptr badge d rr : U64} {r : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hAs : AsidOff (L := L) Ω Sg X) (hpH : H ptr = some .ep)
    (htT : t ∈ T) (hc : FaultChecks st X t ptr badge d rr)
    (hy0 : L.mem X (yieldA d) = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64)
    (K : VmTailAcc (L := L) Z R W X d) (hSW : SWr gS st d sched.TS_RUNNING)
    (hbo : ∀ rb, msg.lookup_ipc_buffer st X true d = ok rb →
      BufW (fun b => OutsideObjs st T Cs X b ∧ b ∉ Ω) rb)
    (hM : UsMid14 st ar X a t n ptr badge d rr s14)
    (h : faultTail3 st ar s14 a d = ok r) :
    faultTail3 gS ar s14 a d = ok r := by
  have hst1 : L.epState X ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans hc.ep)
  have hhd : d = L.mem X (epHeadA ptr) := ok_inj_ff (hc.head.symm.trans (ep_head_ok _ ptr))
  have Qf := vm_qf hI hpH hst1 hhd
  obtain ⟨hdT, -, hds⟩ := Qf d (Or.inl rfl)
  have hrr : rr = L.mem X (replyA d) :=
    ok_inj_ff (hc.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ d)))
  have hEP := vm_epPl hI hpH
  have hI' := hI
  obtain ⟨⟨Q, RQ, hSQ⟩, -, ⟨hO, hRI, -⟩, -, -⟩ := hI'
  have hrR : rr ∈ Rp := by rw [hrr]; exact (hRI.recv d hdT hds (by rw [← hrr]; exact hc.r0)).1
  have hrP := hO.rp rr hrR
  have hrv' : (rTcbA rr).val = rr.val := rTcbA_val hrP
  have ar0 : Aligned (rTcbA rr) := by unfold Aligned; rw [hrv']; omega
  have hT := hSQ.tcbs
  have hN := hSQ.nodes _ hSQ.cur
  have hcC := hSQ.cur
  have hnxT : (L.epQ X ptr).end ≠ d → L.mem X (nextA .Ep d) ∈ T := fun hq => (Qf _ (Or.inr ⟨hq, rfl⟩)).1
  have hh : (epHeadA ptr).val = ptr.val := epHeadA_val
  have htv : (epTSA ptr).val = ptr.val + 8 := epTSA_val hEP
  have ah : Aligned (epHeadA ptr) := by unfold Aligned; rw [hh]; exact hEP.align
  have aT : Aligned (epTSA ptr) := by unfold Aligned; rw [htv]; have := hEP.align; omega
  have nE : ∀ v : U64, (v.val = ptr.val ∨ v.val = ptr.val + 8) → ∀ y, (y = t ∨ y = d) → ∀ K : U64,
      K.val < 4096 → v ≠ core.num.U64.wrapping_add y K := by
    intro v hv y hy K hK e
    have hyT : y ∈ T := by rcases hy with rfl | rfl; exacts [htT, hdT]
    have := congrArg UScalar.val e
    rw [field_val (hT y hyT) hK] at this
    rcases hEP.disj _ hyT with h | h <;> omega
  obtain ⟨rb, hlk, W14⟩ := usMid14_wi (hT t htT) (hT d hdT) ah aT ar0 (nE _ (Or.inl hh)) (nE _ (Or.inr htv))
    (fun hq => hT _ (hnxT hq)) (fun rb hrb h0 i hi => (hbo rb hrb h0 i hi).1.1) hM
  have hB := hbo rb hlk
  refine faultTail3.guardW (gS := gS) ar hA hI hAs hpH htT hc hy0 hrv K hSW (Ex := BufWd rb) W14 ?_ ?_ ?_ h
  · rintro b hb ⟨h0, i, hi, rfl⟩
    exact (hB h0 i hi).2 hb
  · rintro y hy K' hK ⟨h0, i, hi, e⟩
    exact out_ne_field (hB h0 i hi).1 hy (hT y hy) hK (congrArg UScalar.val e)
  · rintro o ho ⟨h0, i, hi, e⟩
    exact out_ne_node (hB h0 i hi).1 hcC hN ho (congrArg UScalar.val e)

end tailG

end Fl4ProofsA64.P2.PathObl
