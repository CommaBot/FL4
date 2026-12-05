/-
P3 (AArch64): `sched.suspend` refines l4v `fl4CancelRun; suspend` over the merged relation.

Rust order: `vcpu::cancel_run`, `ipc::cancel_ipc`, `FAULT_IP := NEXT_IP` if still Running,
`dequeue`, `release_remove`, `cancel_yield_to`, `set_thread_state Inactive`.

* **`suspendRestartPcA`**: the `FAULT_IP := NEXT_IP` step against l4v `update_restart_pc`.
* **`suspend_refinesA`**: the composition. After `release_remove` only `released_ipc_queues`
  except at `t` holds (`SchedSRB … t`); the `Inactive` write closes it.

[S] premises: `t` has no live VCPU run link (`RUN_VCPU = 0`, `tcbRunVcpu = none`); `t`'s
affinity is the current core. [P]: the platform premises of `ipcSchedOpsA` (`hc`, `hmb`,
`hmax`, `htu`). The other premises are the cancellation's caller-side tracking facts
(`suspendCancelA`). No [J].
-/
import Fl4ProofsA64.P3.TcbSuspendCancelA
import Fl4ProofsA64.P3.TcbCancelRunA
import Fl4ProofsA64.P3.ScCancelYieldBA
import Fl4ProofsA64.P3.TcbInactiveExA
import Fl4ProofsA64.P3.ScDeqA
import Fl4ProofsA64.P3.ScRelRmA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem suspendCopyPcA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) :
    updateRestartPc (Z := Unit) p σ =
      ({((), updKSc σ p (.tcb (yieldRegA x .faultIP (x.tcbArch.tcbContext.userRegs .nextIP))))}, False) := by
  let ip := x.tcbArch.tcbContext.userRegs .nextIP
  rw [← yieldAsUserRegA hk .faultIP ip]
  unfold updateRestartPc asUser
  rw [nd_bind_oneSc (getTcb_oneA hk), nd_pure_bindSc]
  rw [nd_bind_oneSc (getTcb_oneA hk), nd_pure_bindSc]
  have e : (Fl4Spec.NonDet.bind (getRegister nextInstructionRegister) (setRegister faultRegister))
      (archTcbContextGet x.tcbArch) = setRegister .faultIP ip (archTcbContextGet x.tcbArch) := by
    change (getRegister nextInstructionRegister >>= setRegister faultRegister) _ = _
    unfold getRegister nextInstructionRegister faultRegister
    rw [nd_gets_bindSc]
    rfl
  rw [e]

theorem tsCode_runningA {ts : ThreadState} (h : tsCode ts = tsCode .running) : ts = .running := by
  rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [tsCode] at h ⊢

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The FL4 `FAULT_IP := NEXT_IP` fragment of `suspend`. -/
def suspendPcProgA (st : machine.Store S) (s : S) (t : U64) : Result S := do
  let i ← obj.Tcb.state st t s
  if i = sched.TS_RUNNING then do
    let ip ← obj.Tcb.reg st t s layout.reg.NEXT_IP
    obj.Tcb.set_reg st t s layout.reg.FAULT_IP ip
  else ok s

/-- What the register step keeps (module docstring). -/
structure SuspendPcPostA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (s : S)
    (σ σ' : State Unit) (t : U64) (x : Tcb) (s' : S) : Prop where
  ntfn : NtfnStateRel N Z.T (L.mem s') σ'
  sched : IpcSchedRelA st Z m κ s' σ'
  ep : EpStateRel Z.T E R Bf (L.mem s') σ'
  stk : ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack
  wr : WritesIn st s s' (· = regA t layout.reg.FAULT_IP)
  tcb : ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y = { x with tcbArch := y.tcbArch }
  far : ∀ q, q ≠ specPtr t → σ'.kheap q = σ.kheap q

theorem suspendRestartPcA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (RN : NtfnStateRel N Z.T (L.mem s) σ) (H : IpcSchedRelA st Z m κ s σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    suspendPcProgA st s t ⦃ s' => ∃ σ',
      (∀ (β : Type) (f : Unit → Fl4Spec.NonDet (State Unit) β),
        (getThreadState (Z := Unit) (specPtr t) >>= fun ts =>
          Fl4Spec.NonDet.when (ts = .running) (updateRestartPc (specPtr t)) >>= f) σ = f () σ') ∧
      SuspendPcPostA st Z m κ N E R Bf stack s σ σ' t x s' ⦄ := by
  have PE := hP.e
  have hta := PE.tcb t ht
  have hx := HE.at_tcb ht hk
  have hgs : getThreadState (Z := Unit) (specPtr t) σ = ({(x.tcbState, σ)}, False) := getThreadState_eq hk
  unfold suspendPcProgA
  step with obj.Tcb.state.spec as ⟨w, hw⟩
  have hw' : w.val = tsCode x.tcbState := by rw [hw]; exact hx.st
  have hrun : w = sched.TS_RUNNING ↔ x.tcbState = .running := by
    constructor
    · intro e
      exact tsCode_runningA (by rw [← hw', e]; unfold sched.TS_RUNNING; rfl)
    · intro e
      exact UScalar.eq_of_val_eq (by rw [hw', e]; unfold sched.TS_RUNNING; rfl)
  by_cases h : w = sched.TS_RUNNING
  swap
  · rw [if_neg h, WP.spec_ok]
    refine ⟨σ, fun β f => ?_, RN, H, HE, HS, WritesIn.refl _ _, ⟨x, hk, by cases x; rfl⟩, fun _ _ => rfl⟩
    rw [nd_bind_oneSc hgs]
    unfold Fl4Spec.NonDet.when
    rw [if_neg (fun e => h (hrun.2 e))]
    exact nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ = ({((), σ)}, False) from rfl) _
  · rw [if_pos h]
    have hr := hrun.1 h
    rw [tcb_reg_eqA, bind_ok]
    obtain ⟨v, hv⟩ : ∃ v, v = L.mem s (regWA t layout.reg.NEXT_IP) := ⟨_, rfl⟩
    rw [← hv]
    refine WP.spec_mono (obj.Tcb.set_reg.spec s t layout.reg.FAULT_IP v) ?_
    intro s' hs'
    subst hs'
    have hvv : v.bv = x.tcbArch.tcbContext.userRegs .nextIP := by
      have h1 := hx.regs .nextIP
      rw [regIdxA_nextIP] at h1
      rw [hv]
      exact h1
    have hW := write_reg_rel PE s σ HE ht hk .faultIP v
    rw [regIdxA_faultIP] at hW
    obtain ⟨E1, w1, S1⟩ := hW
    have hz : setReg x .faultIP v.bv = yieldRegA x .faultIP (x.tcbArch.tcbContext.userRegs .nextIP) := by
      rw [← hvv]
      rfl
    have hal : Aligned (regA t layout.reg.FAULT_IP) := by
      rw [← regIdxA_faultIP]
      exact (a_reg hta .faultIP).1
    have hrv : (regA t layout.reg.FAULT_IP).val = t.val + 528 := by
      rw [← regIdxA_faultIP, regA_val hta (regIdxA_lt _)]
      rfl
    have wx : WritesIn st s (L.wr s (regA t layout.reg.FAULT_IP) v) (· = regA t layout.reg.FAULT_IP) :=
      writesIn_wr hal
    set z := setReg x .faultIP v.bv with hzdef
    have kz : (updK σ (specPtr t) (.tcb z)).kheap (specPtr t) = some (.tcb z) := by
      rw [updK_kheap, Function.update_self]
    have far : ∀ q, q ≠ specPtr t → (updK σ (specPtr t) (.tcb z)).kheap q = σ.kheap q := fun q hq => by
      rw [updK_kheap, Function.update_of_ne hq]
    have H' : IpcSchedRelA st Z m κ (L.wr s (regA t layout.reg.FAULT_IP) v) (updK σ (specPtr t) (.tcb z)) := by
      obtain ⟨Q, RR, H2⟩ := H
      have step := yieldTcbStepA (σ := σ) (p := specPtr t) (x := x) (z := z) hk rfl rfl rfl rfl rfl
      exact ⟨Q, RR, H2.stable w1 (fun _ hb => endpWriteOffRead H2.toSchedSRN P hb) step.1 step.2⟩
    have hag := agree_wr (L := L) (s := s) (v := v) hal
    have RN' : NtfnStateRel N Z.T (L.mem (L.wr s (regA t layout.reg.FAULT_IP) v))
        (updK σ (specPtr t) (.tcb z)) := by
      refine RN.frameX hP.n (hag.mono fun b hb e => ?_) (nkview_upd hk (fun _ h => by cases h)
        fun y hy => by
          cases hy
          refine ⟨z, rfl, rfl, ?_, rfl⟩
          rw [hzdef]
          show Function.update x.tcbArch.tcbContext.userRegs .faultIP v.bv badge_register =
            x.tcbArch.tcbContext.userRegs badge_register
          exact Function.update_of_ne (by decide) _ _)
      rw [hrv] at e
      rcases NKeep.vals hP.n hb with ⟨n, hn, h1, h2⟩ | ⟨y, hy, h1⟩ | ⟨y, hy, -, h1⟩
      · have := hP.n.disj n hn t ht; omega
      · by_cases ey : y = t
        · subst y; omega
        · have := tcb_disj PE ht hy ey; omega
      · by_cases ey : y = t
        · subst y; omega
        · have := tcb_disj PE ht hy ey; omega
    have HS' : ReplyStackRelA (L.mem (L.wr s (regA t layout.reg.FAULT_IP) v)) R Z.C
        (updK σ (specPtr t) (.tcb z)) (scNameA m) stack := by
      refine HS.frame (fun d hd => ?_) (fun c _ y k hy => ⟨y, k, ?_, rfl⟩) (fun d _ y hy => ⟨y, ?_, rfl⟩)
      · have n := replyNextPlaceA (Z := Z) PE hd
        have p := replyPrevPlaceA (Z := Z) PE hd
        have := PE.rt d hd t ht
        exact ⟨wx.mem_eq n.1 (fun e => by have := congrArg UScalar.val e; omega),
          wx.mem_eq p.1 (fun e => by have := congrArg UScalar.val e; omega)⟩
      · rw [far _ (fun e => by rw [e, hk] at hy; cases hy)]; exact hy
      · by_cases e : specPtr d = specPtr t
        · rw [e, kz] at hy; cases hy
        · rw [far _ e] at hy; exact hy
    refine ⟨updK σ (specPtr t) (.tcb z), fun β f => ?_, RN', H', E1, HS', wx, ⟨z, kz, rfl⟩, far⟩
    rw [nd_bind_oneSc hgs]
    unfold Fl4Spec.NonDet.when
    rw [if_pos hr]
    refine nd_bind_oneSc ?_ _
    rw [suspendCopyPcA hk, ← hz]
    rfl

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- `set_thread_state t Inactive` keeps the endpoint and notification relations and the reply
stack, for a thread with no pending IPC. -/
theorem suspendInactiveIpcA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {Q : U64 → U64 → List U64} {RR : U64 → List U64} {p0 : ObjRef}
    {stack : U64 → List U64} (H : SchedSRB st { Z with Q := Q, R := RR } m κ s σ p0)
    (hst : StEqA Z.T (L.mem s) σ)
    (RN : NtfnStateRel N Z.T (L.mem s) σ) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hfree : IpcFreeA x.tcbState) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' =>
      NtfnStateRel N Z.T (L.mem s') (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      EpStateRel Z.T E R Bf (L.mem s') (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      ReplyStackRelA (L.mem s') R Z.C
        (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) (scNameA m) stack ⦄ := by
  have PE := hP.e
  have hta := PE.tcb t ht
  have hcode : (L.mem s (stA t)).val = tsCode x.tcbState := (HE.at_tcb ht hk).st
  obtain ⟨f1, f2, f3, f4⟩ := hfree
  have h3 : (L.mem s (stA t)).val ≠ 3 := by
    rw [hcode]; intro h
    obtain ⟨e, r, d, h⟩ := tsCode_three h
    exact f2 _ _ _ h
  have h4 : (L.mem s (stA t)).val ≠ 4 := by
    rw [hcode]; intro h
    obtain ⟨e, d, h⟩ := tsCode_four h
    exact f1 _ _ h
  have h6 : (L.mem s (stA t)).val ≠ 6 := by
    rw [hcode]; intro h
    obtain ⟨n, h⟩ := tsCode_six' h
    exact f3 _ h
  have hqE := notqE_of_code HE h3 h4
  have hqN := notqN_of_code RN h6
  obtain ⟨E1, -, -⟩ := write_state_rel PE s σ HE ht hk hqE .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl)
  obtain ⟨hw, hoth⟩ := twr_wr (st := st) hP.n ht (K := 3328#u64) (Or.inl rfl) s sched.TS_INACTIVE
  rw [← stA_eq] at hw hoth
  have hx := RN.at_tcb ht hk
  have RN1 : NtfnStateRel N Z.T (L.mem (L.wr s (stA t) sched.TS_INACTIVE))
      (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) := by
    refine RN.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hqN) ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wr_eq (foot_st hP.n ht).1]; unfold sched.TS_INACTIVE; rfl
    · intro n hn; cases hn
    · show (L.mem _ (badgeRegA t)).bv = badgeOf x
      rw [badgeRegA_eq, hoth _ (by simp) (by simp) (by simp), ← badgeRegA_eq]; exact hx.badge
    · show (L.mem _ (prioA t)).val = x.tcbPriority.toNat
      rw [prioA_eq', hoth _ (by simp) (by simp) (by simp), ← prioA_eq']; exact hx.prio
  have hal : Aligned (stA t) := (foot_st hP.n ht).1
  have w1 : WritesIn st s (L.wr s (stA t) sched.TS_INACTIVE) (· = stA t) := writesIn_wr hal
  have hsv : (stA t).val = t.val + 3328 := val_st (hP.n.tcb t ht)
  have HS1 : ReplyStackRelA (L.mem (L.wr s (stA t) sched.TS_INACTIVE)) R Z.C
      (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (scNameA m) stack := by
    refine HS.frame (fun d hd => ?_) (fun c _ y k hy => ⟨y, k, ?_, rfl⟩) (fun d _ y hy => ⟨y, ?_, rfl⟩)
    · have n := replyNextPlaceA (Z := Z) PE hd
      have p := replyPrevPlaceA (Z := Z) PE hd
      have := PE.rt d hd t ht
      exact ⟨w1.mem_eq n.1 (fun e => by have := congrArg UScalar.val e; omega),
        w1.mem_eq p.1 (fun e => by have := congrArg UScalar.val e; omega)⟩
    · rw [updK_kheap, Function.update_of_ne (fun e => by rw [e, hk] at hy; cases hy)]; exact hy
    · by_cases e : specPtr d = specPtr t
      · rw [e, updK_kheap, Function.update_self] at hy; cases hy
      · rw [updK_kheap, Function.update_of_ne e] at hy; exact hy
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t sched.TS_INACTIVE) ?_
  intro s1 hs1
  subst hs1
  refine WP.spec_mono (schedule_tcb_act (st := st) (L.wr s (stA t) sched.TS_INACTIVE) t) ?_
  intro s' h
  have hσk : (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)).kheap =
      (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })).kheap := by
    unfold stsActA
    split <;> rfl
  have KN : Notif.KView (updK σ (specPtr t) (.tcb { x with tcbState := .inactive }))
      (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) :=
    Notif.KView.stsAct _ _
  have KE : Endp.KView (updK σ (specPtr t) (.tcb { x with tcbState := .inactive }))
      (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) :=
    KView.stsAct' _ _
  have HS2 : ReplyStackRelA (L.mem (L.wr s (stA t) sched.TS_INACTIVE)) R Z.C
      (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) (scNameA m) stack :=
    HS1.frame (fun _ _ => ⟨rfl, rfl⟩) (fun c _ y k hy => ⟨y, k, by rw [hσk]; exact hy, rfl⟩)
      (fun d _ y hy => ⟨y, by rw [hσk] at hy; exact hy, rfl⟩)
  rcases h with rfl | rfl
  · exact ⟨RN1.frame hP.n (fun _ _ _ => rfl) KN, E1.frame PE (fun _ _ _ => rfl) KE, HS2⟩
  · obtain ⟨s2, hs2⟩ : ∃ s2, s2 = L.wr s (stA t) sched.TS_INACTIVE := ⟨_, rfl⟩
    have hA : actA (L := L) s2 = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
      show L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = _
      rw [hs2, nodeAt_of_ksb w1.1, w1.2.1]
    have hAal : Aligned (actA (L := L) s2) := by
      rw [hA]
      exact nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])
    rw [← hs2] at RN1 E1 HS2 ⊢
    have w2 := writesIn_wr (st := st) (s := s2) (v := sched.ACTION_CHOOSE_NEW) hAal
    have hn := H.node_in H.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
    -- the action word is outside every object
    have off : ∀ (p b : U64) (k : ObjKindA), Z.th p = some k → k ≠ .cnode 0 → p.val ≤ b.val →
        b.val < p.val + k.size → b ≠ actA (L := L) s2 := by
      intro p b k hp hne hlo hhi e
      have hK := H.place.ks p k hp (fun irq => hne (H.place.irqK hp irq))
      rw [e, hA] at hlo hhi
      omega
    refine ⟨RN1.frame hP.n (fun b hb hf => w2.mem_eq hb fun e => ?_) KN,
      E1.frame PE (fun b hb hf => w2.mem_eq hb fun e => ?_) KE,
      HS2.frame (fun d hd => ?_) (fun c _ y k hy => ⟨y, k, hy, rfl⟩) (fun d _ y hy => ⟨y, hy, rfl⟩)⟩
    · rcases hf with ⟨n, hnN, g1, g2⟩ | ⟨u, hu, hf⟩
      · exact off n b _ (P.notification n hnN) (by intro h; cases h) g1 (by change b.val < n.val + 64; omega) e
      · have hua := hP.n.tcb u hu
        have hval : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨
            b.val = u.val + 3448 ∨ b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
          rcases hf with h | h | h | h | h | h <;>
            rw [h] <;>
            simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
              Notif.prevEp_eq] <;>
            rw [Notif.tfield_val hua] <;> simp
        exact off u b _ ((H.thT u).2 hu) (by intro h; cases h) (by omega) (by change b.val < u.val + 4096; omega) e
    · rcases hf with ⟨ep, hep, g⟩ | ⟨r, hr, g⟩ | ⟨u, hu, g | g⟩ | g
      · exact off ep b _ (P.endpoint ep hep) (by intro h; cases h) (by omega)
          (by change b.val < ep.val + 16; omega) e
      · exact off r b _ (P.reply r hr) (by intro h; cases h) (by omega)
          (by change b.val < r.val + 32; omega) e
      · have g1 := g.1
        have g2 := g.2
        unfold TOffN at g2
        exact off u b _ ((H.thT u).2 hu) (by intro h; cases h) g1 (by change b.val < u.val + 4096; omega) e
      · unfold TL at g
        exact off u b _ ((H.thT u).2 hu) (by intro h; cases h) (by omega)
          (by change b.val < u.val + 4096; omega) e
      · obtain ⟨p, len, hp, g1, g2⟩ := P.buffer b g
        exact off p b _ hp (by intro h; cases h) g1 g2 e
    · have n := replyNextPlaceA (Z := Z) PE hd
      have p := replyPrevPlaceA (Z := Z) PE hd
      exact ⟨w2.mem_eq n.1 (off d _ _ (P.reply d hd) (by intro h; cases h) (by omega)
          (by change _ < d.val + 32; omega)),
        w2.mem_eq p.1 (off d _ _ (P.reply d hd) (by intro h; cases h) (by omega)
          (by change _ < d.val + 32; omega))⟩

/-- **`sched.suspend` refines `fl4CancelRun; suspend`** (module docstring). -/
theorem suspend_refinesA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (s : S) (a : A) (σ : State Unit) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (RN : NtfnStateRel N Z.T (L.mem s) σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hReply : ∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
      ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r')
    (hE : ∀ e', epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue)
    (hrep : RepOKA σ (specPtr t))
    (hrun0 : L.mem s (runVcpuA t) = 0#u64) (hrunS : x.tcbExt.tcbRunVcpu = none)
    (hon : L.mem s (affA t) = L.cpu s) :
    sched.suspend st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
        ({((), σ')}, False) ∧
      NtfnStateRel N Z.T (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      McpRelA Z.T m (L.mem out.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem out.1) σ' ∧
      StEqA Z.T (L.mem out.1) σ' ∧
      ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive ⦄ := by
  have ops := ipcSchedOpsA (st := st) (ar := ar) (κ := κ) hP P hc hmb hmax htu
  have hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ) := cancelScheduleA_of_placement P
  have PE := hP.e
  have h1 := cancel_run_quietA (st := st) (ar := ar) s a t hrun0
  have s1 := fl4CancelRun_quietA hk hrunS
  have hsusp : (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
      Fl4SpecA64.suspend (specPtr t) σ := nd_bind_oneSc s1 _
  have hprog : sched.suspend st ar s a t = (do
      let r ← ipc.cancel_ipc st ar s a t
      let s3 ← suspendPcProgA st r.1 t
      let s4 ← sched.dequeue st s3 t
      let s5 ← sched.release_remove st s4 t
      let s6 ← schedcontext.cancel_yield_to st s5 t
      let s7 ← sched.set_thread_state st s6 t sched.TS_INACTIVE
      ok (s7, r.2)) := by
    unfold sched.suspend suspendPcProgA
    rw [h1]
    simp only [bind_ok, Std.bind_assoc]
    rfl
  rw [hprog]
  -- cancel_ipc
  refine WP.spec_bind (suspendCancelA ops.1 hSched ops.2.2.1 hP P s a σ H RN HE HS ht hk hReply hE hN hrep hC0) ?_
  rintro r ⟨ha, σ1, stk1, hc1, RN1, H1, HE1, HS1, w1, K1, x1, hk1, hfree⟩
  obtain ⟨Q0, R0, H0⟩ := id H
  have hoff : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64) →
      L.mem r.1 (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    refine w1.mem_eq (field_aligned (H0.core.tcbs u hu) ?_ ?_) (suspendOffTcbA H0.toSchedSRN hP hu hK)
    · rcases hK with rfl | rfl | rfl <;> simp
    · rcases hK with rfl | rfl | rfl <;> simp
  have hoffF : ∀ u ∈ Z.T, L.mem r.1 (flagsA u) = L.mem s (flagsA u) := fun u hu =>
    w1.mem_eq (field_aligned (H0.core.tcbs u hu) (K := 3456#u64) (by decide) (by decide))
      (suspendOffFlagsA H0.toSchedSRN hP hu)
  -- FAULT_IP := NEXT_IP
  refine WP.spec_bind (suspendRestartPcA hP P RN1 H1 HE1 HS1 ht hk1) ?_
  rintro s3 ⟨σ3, hpc, Hpc⟩
  obtain ⟨x3, hk3, hx3⟩ := Hpc.tcb
  have hst3 : x3.tcbState = x1.tcbState := by rw [hx3]
  have w13 : WritesIn st s s3 (fun b =>
      CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) b ∨
      b = regA t layout.reg.FAULT_IP) := w1.trans Hpc.wr
  have hrv : (regA t layout.reg.FAULT_IP).val = t.val + 528 := by
    rw [← regIdxA_faultIP, regA_val (PE.tcb t ht) (regIdxA_lt _)]
    rfl
  have hoff3 : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64) →
      L.mem s3 (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    have hua := H0.core.tcbs u hu
    have hKv : K.val = 3440 ∨ K.val = 3472 ∨ K.val = 3520 := by rcases hK with rfl | rfl | rfl <;> simp
    have hv : (wa u K).val = u.val + K.val := Notif.tfield_val hua (by omega)
    rw [← hoff u hu K hK]
    refine Hpc.wr.mem_eq (field_aligned hua (by omega) (by rcases hK with rfl | rfl | rfl <;> simp)) (fun e => ?_)
    have e' := congrArg UScalar.val e
    rw [hv, hrv] at e'
    by_cases h : u = t
    · subst u; omega
    · have := tcb_disj PE ht hu h; omega
  have hoff3F : ∀ u ∈ Z.T, L.mem s3 (flagsA u) = L.mem s (flagsA u) := fun u hu => by
    have hua := H0.core.tcbs u hu
    have hv : (flagsA u).val = u.val + 3456 := by
      rw [show flagsA u = wa u 3456#u64 from rfl, Notif.tfield_val hua (by decide)]; rfl
    rw [← hoffF u hu]
    refine Hpc.wr.mem_eq (field_aligned hua (K := 3456#u64) (by decide) (by decide)) (fun e => ?_)
    have e' := congrArg UScalar.val e
    rw [hv, hrv] at e'
    by_cases h : u = t
    · subst u; omega
    · have := tcb_disj PE ht hu h; omega
  -- MCP and yield links
  have htcb3 : ∀ u ∈ Z.T, ∀ y, σ.kheap (specPtr u) = some (.tcb y) →
      ∃ y', σ3.kheap (specPtr u) = some (.tcb y') ∧ y'.tcbMcpriority = y.tcbMcpriority ∧
        y'.tcbYieldTo = y.tcbYieldTo ∧ y'.tcbFlags = y.tcbFlags := by
    intro u _ y hy
    obtain ⟨y1, hy1, e1⟩ := K1.tcb _ _ hy
    by_cases e : specPtr u = specPtr t
    · rw [e, hk1] at hy1
      cases hy1
      exact ⟨x3, by rw [e]; exact hk3, by rw [hx3, e1], by rw [hx3, e1], by rw [hx3, e1]⟩
    · exact ⟨y1, by rw [Hpc.far _ e]; exact hy1, by rw [e1], by rw [e1], by rw [e1]⟩
  have hsc3 : ∀ c ∈ Z.C, ∃ y n y', σ.kheap (scNameA m c) = some (.schedContext y n) ∧
      σ3.kheap (scNameA m c) = some (.schedContext y' n) ∧ y'.scYieldFrom = y.scYieldFrom := by
    intro c hc'
    obtain ⟨y, n, hy, -⟩ := H0.scr.sc c hc'
    obtain ⟨y', hy', e⟩ := K1.sc _ _ _ hy
    refine ⟨y, n, y', hy, ?_, by rw [e]⟩
    rw [Hpc.far _ (fun h => by rw [h, hk1] at hy'; cases hy')]
    exact hy'
  obtain ⟨M3, Y3⟩ := yieldFrameA (mem' := L.mem s3) (σ' := σ3) M Y
    (fun u hu => ⟨hoff3 u hu 3440#u64 (Or.inl rfl), hoff3F u hu⟩)
    (fun u hu => hoff3 u hu 3472#u64 (Or.inr (Or.inl rfl)))
    htcb3 hsc3
  have hon3 : L.mem s3 (affA t) = L.cpu s3 := by
    rw [w13.2.1, ← hon]
    exact hoff3 t ht 3520#u64 (Or.inr (Or.inr rfl))
  -- dequeue
  obtain ⟨Q, RR, H3⟩ := Hpc.sched
  have ht' : t ∈ ({ Z with Q := Q, R := RR } : XSetsA).T := ht
  refine WP.spec_bind (dequeue_refines_nodeA H3.toSchedSRN ht' hon3) ?_
  rintro s4 ⟨σ4, hdq, hk4h, hrel4, hfix4, -, -, H4N, F4⟩
  have H4 : SchedSRA st { Z with Q := deqQA (st := st) s3 t Q, R := RR } m κ s4 σ4 :=
    ⟨H4N, RdA.of_eq H3.rd hk4h hfix4.curTime hrel4⟩
  have hready : ∀ d p, specPtr t ∉ σ4.readyQueues d p := H3.toSchedSRN.ready_after_dequeueA ht' H4N
  have hms4 : σ4.machineState = σ3.machineState := by
    obtain ⟨y, hy, hd, -, -⟩ := H3.rest.prio t ht
    have h := (tcbSchedAction_eqA hy hd Fl4SpecA64.tcbSchedDequeue).symm.trans hdq
    have e := congrArg (fun p : Unit × State Unit => p.2.machineState)
      (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))
    exact e.symm
  -- frames across a scheduler step
  have frame : ∀ (s0 s9 : S) (σ0 σ9 : State Unit) (Q9 : U64 → U64 → List U64) (R9 : U64 → List U64)
      (H9 : SchedSRN st { Z with Q := Q9, R := R9 } m κ s0 σ0),
      WritesIn st s0 s9 (MWrA (st := st) { Z with Q := Q9, R := R9 } m σ0 s0) →
      σ9.kheap = σ0.kheap → σ9.machineState = σ0.machineState →
      NtfnStateRel N Z.T (L.mem s0) σ0 → EpStateRel Z.T E R Bf (L.mem s0) σ0 →
      ReplyStackRelA (L.mem s0) R Z.C σ0 (scNameA m) stk1 → StEqA Z.T (L.mem s0) σ0 →
      NtfnStateRel N Z.T (L.mem s9) σ9 ∧ EpStateRel Z.T E R Bf (L.mem s9) σ9 ∧
        ReplyStackRelA (L.mem s9) R Z.C σ9 (scNameA m) stk1 ∧ StEqA Z.T (L.mem s9) σ9 ∧
        (∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64) →
          L.mem s9 (wa u K) = L.mem s0 (wa u K)) ∧
        (∀ u ∈ Z.T, L.mem s9 (flagsA u) = L.mem s0 (flagsA u)) := by
    intro s0 s9 σ0 σ9 Q9 R9 H9 w hkh hms RN0 E0 S0 T0
    have KV : Endp.KView σ0 σ9 := ⟨fun _ _ h => by rw [hkh]; exact h, fun _ z h => ⟨z, by rw [hkh]; exact h, rfl⟩,
      fun _ z h => ⟨z, by rw [hkh]; exact h, rfl, rfl, rfl, rfl, rfl⟩, by rw [hms]⟩
    have off : ∀ u ∈ Z.T, ∀ K : U64, (K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) →
        L.mem s9 (wa u K) = L.mem s0 (wa u K) := by
      intro u hu K hK
      refine w.mem_eq (field_aligned (H9.core.tcbs u hu) ?_ ?_) (yieldTcbNotMWrA H9 hu hK)
      · rcases hK with rfl | rfl | rfl <;> simp
      · rcases hK with rfl | rfl | rfl <;> simp
    refine ⟨RN0.frame hP.n (fun b hb hf => w.mem_eq hb fun h => notifFootOffMWrA H9 P.notification hf h)
        ⟨fun _ _ h => by rw [hkh]; exact h, fun _ z h => ⟨z, by rw [hkh]; exact h, rfl, rfl, rfl⟩⟩,
      E0.frame PE (epFrameOfMcsA H9 P (σ := σ0) (σ' := σ0) (MFrA.ofParts w (SKeepA.refl _) (SSzA.refl _)) rfl).1 KV,
      S0.frame (fun d hd => ?_) (fun c _ y k hy => ⟨y, k, by rw [hkh]; exact hy, rfl⟩)
        (fun d _ y hy => ⟨y, by rw [hkh] at hy; exact hy, rfl⟩), fun u hu y hy => ?_, fun u hu K hK => ?_,
      fun u hu => w.mem_eq (field_aligned (H9.core.tcbs u hu) (K := 3456#u64) (by decide) (by decide))
        (yieldFlagsNotMWrA H9 hu)⟩
    · have n := replyNextPlaceA (Z := Z) PE hd
      have p := replyPrevPlaceA (Z := Z) PE hd
      exact ⟨w.mem_eq n.1 (replyBlockOffMWrA H9 P hd (by omega) (by omega)),
        w.mem_eq p.1 (replyBlockOffMWrA H9 P hd (by omega) (by omega))⟩
    · rw [hkh] at hy
      rw [stA_eq, off u hu 3328#u64 (Or.inl rfl), ← stA_eq]
      exact T0 u hu y hy
    · rcases hK with h | h | h
      · exact off u hu K (Or.inr (Or.inl h))
      · exact off u hu K (Or.inr (Or.inr h))
      · subst h
        have hua := H9.core.tcbs u hu
        have hv : (wa u 3520#u64).val = u.val + 3520 := by rw [Notif.tfield_val hua] <;> simp
        refine w.mem_eq (field_aligned hua (by simp) (by simp)) (fun h => ?_)
        have hty := (H9.thT u).2 hu
        have hK' : (wa u 3520#u64).val < (L.ksb s0).val ∨ (L.ksb s0).val + ksSizeA ≤ (wa u 3520#u64).val := by
          have h := H9.place.ks u _ hty (fun irq => by
            have := H9.place.irqK hty irq
            cases this)
          change u.val + 4096 ≤ (L.ksb s0).val ∨ _ at h
          omega
        have hS : ¬ ScFootA Z.C m σ0 (wa u 3520#u64) := by
          intro hf
          have hd := H9.scp.th_out hf hty
          change (wa u 3520#u64).val < u.val ∨ u.val + 4096 ≤ (wa u 3520#u64).val at hd
          omega
        refine not_mwrA hS (fun v hv' => ?_) hK' h
        have hva := H9.core.tcbs v hv'
        refine ⟨field_ne hua hva (by decide) (by decide) (fun _ => by decide),
          field_ne hua hva (by decide) (by decide) (fun _ => by decide),
          field_ne hua hva (by decide) (by decide) (fun _ => by decide),
          field_ne hua hva (by decide) (by decide) (fun _ => by decide)⟩
  have T3 : StEqA Z.T (L.mem s3) σ3 := fun u hu y hy => (Hpc.ep.at_tcb hu hy).st
  obtain ⟨RN4, E4, S4, T4, off4, offF4⟩ := frame s3 s4 σ3 σ4 Q RR H3.toSchedSRN F4.wr hk4h hms4 Hpc.ntfn Hpc.ep
    Hpc.stk T3
  -- release_remove
  have hon4 : L.mem s4 (affA t) = L.cpu s4 := by
    rw [F4.wr.2.1, ← hon3]
    exact off4 t ht 3520#u64 (Or.inr (Or.inr rfl))
  refine WP.spec_bind (release_remove_refines_localA H4 (t := t) ht hon4) ?_
  rintro s5 ⟨R5, -, H5, F5⟩
  obtain ⟨σ5, hσ5⟩ : ∃ σ5, σ5 = releaseRemoveStA σ4 (specPtr t) := ⟨_, rfl⟩
  rw [← hσ5] at H5 F5
  have hk5h : σ5.kheap = σ4.kheap := by rw [hσ5]; rfl
  have hms5 : σ5.machineState = σ4.machineState := by rw [hσ5]; rfl
  have hrq5 : σ5.readyQueues = σ4.readyQueues := by rw [hσ5]; rfl
  have hnr5 : specPtr t ∉ σ5.releaseQueue := by rw [hσ5]; exact releaseRemoveStA_notMem _ _
  obtain ⟨RN5, E5, S5, T5, off5, offF5⟩ := frame s4 s5 σ4 σ5 _ RR H4N F5.wr hk5h hms5 RN4 E4 S4 T4
  have hmy : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64) → L.mem s5 (wa u K) = L.mem s3 (wa u K) :=
    fun u hu K hK => by
      have hK' : K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64 := hK.imp id Or.inl
      rw [off5 u hu K hK', off4 u hu K hK']
  have hk53 : σ5.kheap = σ3.kheap := hk5h.trans hk4h
  obtain ⟨M5, Y5⟩ := yieldFrameA (mem' := L.mem s5) (σ' := σ5) M3 Y3
    (fun u hu => ⟨hmy u hu 3440#u64 (Or.inl rfl), by rw [offF5 u hu, offF4 u hu]⟩)
    (fun u hu => hmy u hu 3472#u64 (Or.inr rfl))
    (fun u _ y hy => ⟨y, by rw [hk53]; exact hy, rfl, rfl, rfl⟩)
    (fun c hc' => by
      obtain ⟨y, n, hy, -⟩ := H3.scr.sc c hc'
      exact ⟨y, n, y, hy, by rw [hk53]; exact hy, rfl⟩)
  -- cancel_yield_to
  refine WP.spec_bind (cancel_yield_to_refinesB H5 T5 M5 Y5 hC0 (t := t) ht) ?_
  rintro s6 ⟨σ6, hy6, H6, T6, M6, Y6, -, -, hrel6, hrq6, -, htcb6, hobj6, w6, hms6, hsc6⟩
  have hk5 : σ5.kheap (specPtr t) = some (.tcb x3) := by rw [hk53]; exact hk3
  obtain ⟨x6, hk6, hx6⟩ := htcb6 _ _ hk5
  -- the IPC relations across the yield-link writes
  have hyv : (yieldA t).val = t.val + 3472 := by
    change (wa t 3472#u64).val = _
    rw [Notif.tfield_val (PE.tcb t ht)] <;> simp
  have tk : ∀ q z, σ5.kheap q = some (.tcb z) → ∃ z', σ6.kheap q = some (.tcb z') ∧
      z' = { z with tcbYieldTo := z'.tcbYieldTo } := htcb6
  have RN6 : NtfnStateRel N Z.T (L.mem s6) σ6 := by
    refine RN5.frame hP.n (fun b hb hf => w6.mem_eq hb fun h => ?_) ⟨fun q z h => ?_, fun q z h => ?_⟩
    · rcases h with h | h
      · exact notifFootOffMWrA H5.toSchedSRN P.notification hf h
      · rw [h] at hf
        rcases hf with ⟨n, hn, g1, g2⟩ | ⟨u, hu, hf⟩
        · have := hP.n.disj n hn t ht
          omega
        · have hua := PE.tcb u hu
          have hval : (yieldA t).val = u.val + 3328 ∨ (yieldA t).val = u.val + 3336 ∨
              (yieldA t).val = u.val + 256 ∨ (yieldA t).val = u.val + 3448 ∨
              (yieldA t).val = u.val + 3496 ∨ (yieldA t).val = u.val + 3504 := by
            rcases hf with h | h | h | h | h | h <;>
              rw [h] <;>
              (try simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
                Notif.prevEp_eq]) <;>
              rw [Notif.tfield_val hua] <;> simp
          by_cases e : u = t
          · subst u; omega
          · have := tcb_disj PE ht hu e; omega
    · exact hobj6 q _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · obtain ⟨z', hz', e⟩ := tk q z h
      exact ⟨z', hz', by rw [e], by rw [e]; rfl, by rw [e]⟩
  have E6 : EpStateRel Z.T E R Bf (L.mem s6) σ6 := by
    refine E5.frame PE (fun b hb hf => w6.mem_eq hb fun h => ?_)
      ⟨fun q z h => ?_, fun q z h => ⟨z, ?_, rfl⟩, fun q z h => ?_, by rw [hms6]⟩
    · rcases h with h | h
      · exact endpFootOffWrite H5.toSchedSRN P hf h
      · rw [h] at hf
        rcases hf with ⟨ep, hep, g⟩ | ⟨r', hr', g⟩ | ⟨u, hu, g | g⟩ | g
        · have := PE.et ep hep t ht
          omega
        · have := PE.rt r' hr' t ht
          omega
        · obtain ⟨g1, g2⟩ := g
          unfold TOffN at g2
          by_cases e : u = t
          · subst u; omega
          · have := tcb_disj PE ht hu e; omega
        · unfold TL at g
          by_cases e : u = t
          · subst u; omega
          · have := tcb_disj PE ht hu e; omega
        · have := PE.bt _ g t ht
          omega
    · exact hobj6 q _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · exact hobj6 q _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · obtain ⟨z', hz', e⟩ := tk q z h
      exact ⟨z', hz', by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩
  have S6 : ReplyStackRelA (L.mem s6) R Z.C σ6 (scNameA m) stk1 := by
    refine S5.frame (fun d hd => ?_) (fun c _ y n hy => ?_) (fun d hd y hy => ?_)
    · have nx := replyNextPlaceA (Z := Z) PE hd
      have pv := replyPrevPlaceA (Z := Z) PE hd
      have off : ∀ b : U64, d.val ≤ b.val → b.val < d.val + 32 → b ≠ yieldA t := by
        intro b g1 g2 e
        have := PE.rt d hd t ht
        rw [e, hyv] at g1 g2
        omega
      exact ⟨w6.mem_eq nx.1 (fun h => h.elim (replyBlockOffMWrA H5.toSchedSRN P hd (by omega) (by omega))
          (off _ (by omega) (by omega))),
        w6.mem_eq pv.1 (fun h => h.elim (replyBlockOffMWrA H5.toSchedSRN P hd (by omega) (by omega))
          (off _ (by omega) (by omega)))⟩
    · obtain ⟨y', hy', e⟩ := hsc6 _ _ _ hy
      exact ⟨y', n, hy', by rw [e]⟩
    · obtain ⟨z, hz, -⟩ := E5.reply d hd
      have h6 := hobj6 _ _ hz (fun _ _ e => by cases e) (fun _ e => by cases e)
      rw [h6] at hy
      cases hy
      exact ⟨_, hz, rfl⟩
  -- set Inactive
  have hnq : (∀ d p, specPtr t ∉ σ6.readyQueues d p) ∧ specPtr t ∉ σ6.releaseQueue := by
    rw [hrq6, hrq5, hrel6]
    exact ⟨hready, hnr5⟩
  have hfree6 : IpcFreeA x6.tcbState := by
    rw [hx6]
    change IpcFreeA x3.tcbState
    rw [hst3]
    exact hfree
  refine WP.spec_bind (WP.spec_and (set_thread_state_inactiveExA H6 T6 ht hk6 hnq)
    (suspendInactiveIpcA hP P H6 T6 RN6 E6 S6 ht hk6 hfree6)) ?_
  rintro s7 ⟨⟨σ7, hsts, hkh7, H7, T7, w7⟩, RN7, E7, S7⟩
  have hσ7 : σ7 = stsActA (updKSc σ6 (specPtr t) (.tcb { x6 with tcbState := .inactive })) (specPtr t) :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1
      (congrArg Prod.fst (hsts.symm.trans (setThreadState_stsActExA hk6 _))))
  rw [← hσ7] at RN7 E7 S7
  have h7t : σ7.kheap (specPtr t) = some (.tcb { x6 with tcbState := .inactive }) := by
    rw [hkh7, updKSc_same]
  have h7far : ∀ q, q ≠ specPtr t → σ7.kheap q = σ6.kheap q := fun q hq => by
    rw [hkh7, updKSc_kheap, Function.update_of_ne hq]
  have off7 : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3456#u64) →
      L.mem s7 (wa u K) = L.mem s6 (wa u K) := by
    intro u hu K hK
    have hua := PE.tcb u hu
    have hKv : K.val = 3440 ∨ K.val = 3472 ∨ K.val = 3456 := by rcases hK with rfl | rfl | rfl <;> simp
    have hv : (wa u K).val = u.val + K.val := Notif.tfield_val hua (by omega)
    refine w7.mem_eq (field_aligned (H6.core.tcbs u hu) (by omega) (by rcases hK with rfl | rfl | rfl <;> simp))
      (fun h => ?_)
    rcases h with h | h
    · have h' := congrArg UScalar.val h
      rw [hv, val_st (hP.n.tcb t ht)] at h'
      by_cases e : u = t
      · subst u; omega
      · have := tcb_disj PE ht hu e; omega
    · have hty := (H6.thT u).2 hu
      have hK' : (wa u K).val < (L.ksb s6).val ∨ (L.ksb s6).val + ksSizeA ≤ (wa u K).val := by
        have g := H6.place.ks u _ hty (fun irq => by
          have := H6.place.irqK hty irq
          cases this)
        change u.val + 4096 ≤ (L.ksb s6).val ∨ _ at g
        omega
      have hn := H6.node_in H6.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
      rw [h] at hK'
      omega
  obtain ⟨M7, Y7⟩ := yieldFrameA (mem' := L.mem s7) (σ' := σ7) M6 Y6
    (fun u hu => ⟨off7 u hu 3440#u64 (Or.inl rfl), off7 u hu 3456#u64 (Or.inr (Or.inr rfl))⟩)
    (fun u hu => off7 u hu 3472#u64 (Or.inr (Or.inl rfl)))
    (fun u _ y hy => by
      by_cases e : specPtr u = specPtr t
      · rw [e, hk6] at hy
        cases hy
        exact ⟨{ x6 with tcbState := .inactive }, by rw [e]; exact h7t, rfl, rfl, rfl⟩
      · exact ⟨y, by rw [h7far _ e]; exact hy, rfl, rfl, rfl⟩)
    (fun c hc' => by
      obtain ⟨y, n, hy, -⟩ := H6.scr.sc c hc'
      exact ⟨y, n, y, hy, by rw [h7far _ (fun h => by rw [h, hk6] at hy; cases hy)]; exact hy, rfl⟩)
  rw [WP.spec_ok]
  refine ⟨ha, σ7, stk1, ?_, RN7, ⟨_, _, H7⟩, E7, S7, M7, Y7, T7, _, h7t, rfl⟩
  rw [hsusp]
  unfold Fl4SpecA64.suspend
  rw [nd_bind_oneSc hc1, hpc, nd_bind_oneSc hdq, nd_bind_oneSc (tcbReleaseRemove_eqA σ4 _), ← hσ5,
    nd_bind_oneSc hy6]
  exact hsts

end
end
end Fl4ProofsA64.P3.Endp
