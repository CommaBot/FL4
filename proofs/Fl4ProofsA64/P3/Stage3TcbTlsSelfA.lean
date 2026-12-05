/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB SetTLSBase on the current thread, at the record** (the record step).

At a syscall entry the spec action is `resume_cur_thread` and the caller is `Restart`, so the self-targeted call's
`reschedule_required` enqueues nothing: concretely one word, `SCHED_ACTION := CHOOSE_NEW`, and in the spec
`schedulerAction := chooseNewThread`.

* **`tlsActA`**: the spec state after the TLS register write and the action change.
* **`JStage3A.setTlsSelf_stepA`**: the record across the TLS register word and the action word (`of_ipcStepA` with the
  composite footprint); the scheduler relation by `SchedSRA.set_action`, the invariants `SInvXA` / `SIdleA` by
  `LoopInvA.reschedule`, `SchedValidA` by hand (its `act` clause is vacuous once the action is `chooseNewThread`).

Named premises: those of `fin`'s producer (`sysl`, `symL`, `userOK`, `j7`) and [S] `h0` (the concrete action word is 0,
`resume_cur_thread`). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbTlsA
import Fl4ProofsA64.P3.Stage3TcbWordsA
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P3.CancelIpcReplyProgA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec state after the TLS register write and `schedulerAction := chooseNewThread`. -/
def tlsActA (σ : State Unit) (t : ObjRef) (y : Tcb) (v : Fl4SpecA64.Word) : State Unit :=
  { tlsStateA σ t y v with schedulerAction := .chooseNewThread }

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A word of a placed `other` object is outside the scheduler write set. -/
theorem otherWordOffMWrA {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {Z : XSetsA}
    (H : SchedSRN st Z m κ s σ) {p b : U64} {len : Nat}
    (hp : Z.th p = some (.other len)) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + len) :
    ¬ MWrA (st := st) Z m σ s b := by
  have hsz : (ObjKindA.other len).size = len := rfl
  have hne : (ObjKindA.other len) ≠ .cnode 0 := by intro e; cases e
  have hK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
    have h := H.place.ks p (.other len) hp (fun irq => hne (H.place.irqK hp irq))
    rw [hsz] at h
    omega
  have hS : ¬ ScFootA Z.C m σ b := by
    intro h
    have hd := H.scp.th_out h hp
    rw [hsz] at hd
    omega
  have hT : ∀ t ∈ Z.T, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro t ht
    have hty := (H.thT t).2 ht
    have hne : p ≠ t := by
      rintro rfl
      rw [hty] at hp
      cases hp
    have h := H.place.apart p t (.other len) .tcb hp hty hne
    change p.val + len ≤ t.val ∨ t.val + 4096 ≤ p.val at h
    omega
  exact H.not_mwr hS hT hK

set_option maxHeartbeats 4000000 in
/-- **SetTLSBase on the current thread at the record** (module docstring). -/
theorem JStage3A.setTlsSelf_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (h0 : L.actionW s = 0#u64)
    {t v : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) :
    let s2 := L.wr s (Endp.regA t (regIdxA tlsBaseRegister)) v
    let s3 := L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) 1#u64
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 ∧
      sched.reschedule_required st s2 = ok s3 ∧
      (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
        J7A st (J7R2A st ar nA) Z H OS s3 (tlsActA σ (specPtr t) y v.bv) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s3 a (tlsActA σ (specPtr t) y v.bv) m) := by
  intro s2 s3
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hidx : (regIdxA tlsBaseRegister).val = 35 := rfl
  have hlt : (regIdxA tlsBaseRegister).val < 37 := by omega
  have vb : (Endp.regA t (regIdxA tlsBaseRegister)).val = t.val + 536 := by
    rw [Endp.regA_val hta hlt, hidx]
  have al : Aligned (Endp.regA t (regIdxA tlsBaseRegister)) := (Endp.regA_tf hta hlt).1
  -- the TLS write
  obtain ⟨blk2, -⟩ := J.setTls_stepA (v := v) ht hy
  have w1 : WritesIn st s s2 (PlainRegW Z.T) :=
    (writesIn_wr al).mono fun b hb => ⟨t, ht, by rw [hb, vb]; omega, by rw [hb, vb]; omega⟩
  set σt := tlsStateA σ (specPtr t) y v.bv with hσt
  set σ3 := tlsActA σ (specPtr t) y v.bv with hσ3
  obtain ⟨hE, -, -⟩ := write_reg_rel hP.e s σ J.ep ht hy tlsBaseRegister v
  have F1 : SchedFrameA σ σt :=
    SchedFrameA.upd_tcb (x' := Notif.setReg y tlsBaseRegister v.bv) hy ⟨rfl, rfl, rfl⟩
  have key : ∀ q, σt.kheap q =
      if q = specPtr t then some (.tcb (Notif.setReg y tlsBaseRegister v.bv)) else σ.kheap q := by
    intro q
    simp only [hσt, tlsStateA, updKSc_kheap, Function.update_apply]
  have key3 : ∀ q, σ3.kheap q =
      if q = specPtr t then some (.tcb (Notif.setReg y tlsBaseRegister v.bv)) else σ.kheap q := by
    intro q
    simp only [hσ3, tlsActA, hσt, tlsStateA, updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → σ3.kheap q = some o := fun q o h n1 => by
    rw [key3, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ3.kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o := fun q o h n1 => by
    rw [key3] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ3.kheap q = some (.tcb w) ∧
      w = { z with tcbArch := w.tcbArch } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨Notif.setReg y tlsBaseRegister v.bv, by rw [key3, if_pos e], rfl⟩
    · exact ⟨z, by rw [key3, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q w, σ3.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbArch := w.tcbArch } := by
    intro q w h
    rw [key3] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · exact ⟨w, h, rfl⟩
  -- the scheduler relation: TLS word, then the action word
  have SR2 : SchedSRA st Z m κ s2 σt := by
    refine J.sr.stable w1 (fun b hb => f0WordOffReadA J.sr.toSchedSRN hb.f0) ?_ ?_
    · refine
        { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          act := rfl
          rq := rfl
          rel := rfl
          sc := fun q x k h => (keepO q _ h (fun _ e => by cases e)).trans h.symm
          tcb := fun q x h => by
            obtain ⟨w, hw, e⟩ := fwdT q x h
            exact ⟨w, hw, by rw [e], by rw [e], by rw [e]⟩
          scBack := fun q x k h => (backO q _ h (fun _ e => by cases e)).trans h.symm
          tcbBack := fun q w h => by
            obtain ⟨z, hz, -⟩ := bwdT q w h
            exact ⟨z, hz⟩
          ntfnBack := fun q z h => ⟨z, backO q _ h (fun _ e => by cases e), rfl⟩ }
    · intro q x z hx hz
      obtain ⟨w, hw, e⟩ := fwdT q x hx
      have hw' : σt.kheap q = some (.tcb w) := hw
      rw [hz] at hw'
      cases hw'
      refine Or.inl ⟨by rw [e], fun h => ?_⟩
      rw [e] at h
      exact h
  have hno0 : NodePlaced st Z.T s (L.cpu s) := J.sr.core.nodes _ J.sr.sch.cpuCs
  have er : Endp.regA t (regIdxA tlsBaseRegister) = wa t 536#u64 := by
    apply UScalar.eq_of_val_eq
    have h2 : (536#u64 : U64).val = 536 := by simp
    rw [Endp.regA_val hta hlt, Notif.tfield_val hta (by omega : (536#u64 : U64).val < 4096), hidx, h2]
  have hact2 : L.actionW s2 = 0#u64 :=
    (act_wr_field hno0 ht hta er (by simp) (by simp)).trans h0
  have eq3 : sched.reschedule_required st s2 = ok s3 :=
    eq_of_spec_fd (sched.reschedule_required.resume (st := st) s2 hact2)
  have blk3 : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 := by
    have R := sched.reschedule_required.blk (st := st) s2 blk2
    rw [eq3, WP.spec_ok] at R
    exact R.1
  refine ⟨blk3, eq3, fun sysl symL userOK j7 => ?_⟩
  -- the action word
  have W3 : WritesIn st s2 s3 (SWrA (st := st) Z s2) := SR2.toSchedSRN.act_wr 1#u64
  have SR3 : SchedSRA st Z m κ s3 σ3 :=
    SR2.set_action 1#u64 (by simp [actOfA]) (fun u h => by cases h)
  have hT : TcbPlaced Z.T := hP.e.tcb
  have F : SchedFrameA σ σ3 :=
    PreO.trans F1 (SchedFrameA.of_eq (σ := σt) (σ' := σ3) rfl rfl rfl rfl rfl rfl rfl rfl)
  -- the endpoint and notification relations
  have feE : Endp.FootEq Z.T E Rp Bf (L.mem s2) (L.mem s3) := by
    intro b hb hf
    exact W3.mem_eq hb (fun h => endpFootOffWrite SR2.toSchedSRN J.ipcPlace hf (Or.inr h))
  have kvE : Endp.KView σt σ3 :=
    ⟨fun q z h => h, fun q z h => ⟨z, h, rfl⟩, fun q z h => ⟨z, h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have ep2 := hE
  have ep3 : EpStateRel Z.T E Rp Bf (L.mem s3) σ3 := ep2.frame hP.e feE kvE
  have feN2 : Notif.FootEq N Z.T (L.mem s) (L.mem s2) := by
    intro b hb hf
    refine mem_wr_ne' al hb fun h => ?_
    have ev : b.val = t.val + 536 := by rw [← h]; exact vb
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h1⟩
    · have := hP.n.disj q hq t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      have hv : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨ b.val = u.val + 3448 ∨
          b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rw [h1] <;>
          simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
            Notif.prevEp_eq] <;>
          rw [Notif.tfield_val hua] <;> simp
      omega
  have kvN2 : Notif.KView σ σt := by
    refine ⟨fun q z h => ?_, fun q z h => ?_⟩
    · have e : q ≠ specPtr t := fun e => by rw [e, hy] at h; cases h
      show σt.kheap q = some (.notification z)
      rw [key, if_neg e]; exact h
    · by_cases e : q = specPtr t
      · rw [e, hy] at h
        cases h
        exact ⟨Notif.setReg y tlsBaseRegister v.bv, by rw [key, if_pos e], rfl, rfl, rfl⟩
      · exact ⟨z, by rw [key, if_neg e]; exact h, rfl, rfl, rfl⟩
  have ntfn2 : NtfnStateRel N Z.T (L.mem s2) σt := J.ntfn.frame hP.n feN2 kvN2
  have feN : Notif.FootEq N Z.T (L.mem s2) (L.mem s3) := by
    intro b hb hf
    exact W3.mem_eq hb (fun h => notifFootOffMWrA SR2.toSchedSRN J.ipcPlace.notification hf (Or.inr h))
  have kvN : Notif.KView σt σ3 := ⟨fun q z h => h, fun q z h => ⟨z, h, rfl, rfl, rfl⟩⟩
  have ntfn3 : NtfnStateRel N Z.T (L.mem s3) σ3 := ntfn2.frame hP.n feN kvN
  -- reply stacks, IPC fields, TCB words
  have reply : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s3 (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa r O) := by unfold Aligned; rw [hv]; omega
      have e1 : L.mem s2 (wa r O) = L.mem s (wa r O) := by
        refine w1.mem_eq hal fun hb => ?_
        obtain ⟨u, hu, l, h⟩ := hb
        have := hP.e.rt r hr u hu
        omega
      have e2 : L.mem s3 (wa r O) = L.mem s2 (wa r O) := by
        refine W3.mem_eq hal fun hb => ?_
        exact otherWordOffMWrA SR2.toSchedSRN (J.ipcPlace.reply r hr) (by omega) (by omega) (Or.inr hb)
      rw [e2, e1]
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have K : IpcKeepA σ σ3 :=
    ⟨fun p x h => by
        obtain ⟨v', hv, e⟩ := fwdT p x h
        exact ⟨v', hv, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩,
      fun p z k h => ⟨z, k, keepO p _ h (fun _ e => by cases e), rfl⟩,
      fun p z k h => ⟨z, k, backO p _ h (fun _ e => by cases e), rfl⟩⟩
  have hno2 : NodePlaced st Z.T s2 (L.cpu s2) := SR2.core.nodes _ SR2.sch.cpuCs
  have c0 : layout.node.SCHED_ACTION.val < 4288 := by simp [layout.node.SCHED_ACTION]
  have tw3 : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 3328 ≤ K.val) →
      L.mem s3 (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 => by
    have hua := hT u hu
    have e : L.mem s3 (wa u K) = L.mem s2 (wa u K) :=
      mem_wr_ne' (nodeAt_aligned hno2 c0 (by simp [layout.node.SCHED_ACTION])) (field_aligned hua h1 h2)
        (node_ne_field hno2 c0 hu hua h1)
    rw [e]
    exact plainReg_keepA hT w1 hu K h1 h2 h3
  have rv : RunVcpuInv st Z.T s3 := fun u hu h0' => by
    have e1 : L.mem s3 (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tw3 u hu 3672#u64 (by simp) (by simp) (Or.inr (by simp))
    have e2 : L.mem s3 (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw3 u hu 3328#u64 (by simp) (by simp) (Or.inr (by simp))
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0')
  have blkQ : BlkQueuedA Z.T E N (L.mem s3) σ3 := by
    refine J.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => ?_) (fun q z h => keepO q _ h (fun _ e => by cases e))
      (fun q z h => keepO q _ h (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact tw3 u hu 3336#u64 (by simp) (by simp) (Or.inr (by simp))
    · obtain ⟨z, hz, e⟩ := bwdT _ x' h
      exact Or.inr ⟨z, hz, by rw [e]⟩
  -- the spec invariants
  have svT : SchedValidA σt := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e))
    (fun u x h => by
      obtain ⟨v', hv, e⟩ := fwdT u x h
      exact ⟨v', hv, by rw [e]⟩)
    (fun u v' h => by
      obtain ⟨z, hz, e⟩ := bwdT u v' h
      exact ⟨z, hz, by rw [e], by rw [e]⟩)
  have sv : SchedValidA σ3 :=
    ⟨fun d p u hm => svT.rq d p u hm, fun e1 _ => by exfalso; revert e1; simp [hσ3, tlsActA],
      fun u x sc e1 e2 e3 => svT.blk u x sc e1 e2 e3, fun u hu => svT.rls u hu⟩
  have sinvT : SInvXA σt m n := by
    refine J.sinv.of_fr
      { tcb := fun q x h => by
          obtain ⟨v', hv, e⟩ := fwdT q x h
          exact ⟨v', hv, by rw [e], by rw [e], by rw [e]⟩
        tcb' := fun q v' h => by
          obtain ⟨z, hz, e⟩ := bwdT q v' h
          exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩
        sc := fun q z k => ⟨fun h => backO q _ h (fun _ e => by cases e), fun h => keepO q _ h (fun _ e => by cases e)⟩
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl, time := rfl, cons := rfl } ?_
    exact J.sinv.irqN.updTcbA hy rfl
  have sidleT : SIdleA σt m n :=
    { f3 := fun c hc => by
        obtain ⟨x, hx, hs⟩ := J.sidle.f3 c hc
        obtain ⟨v', hv, e⟩ := fwdT _ x hx
        exact ⟨v', hv, by rw [e]; exact hs⟩
      f4 := fun z k h => J.sidle.f4 z k (backO _ _ h (fun _ e => by cases e))
      f5 := fun q z k h => J.sidle.f5 q z k (backO _ _ h (fun _ e => by cases e))
      f6 := J.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr t
        · rw [key, if_pos e, e, hy]
          rfl
        · rw [key, if_neg e]
      f7 := fun y k h => J.sidle.f7 y k (backO _ _ h (fun _ e => by cases e))
      idleSlot := fun c hc => by
        have h0 := J.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0
      idleBound := fun c hc => by
        have h0 := J.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0 }
  have sactT : SActA σt := by
    refine ⟨fun u e => sact.f1 u e, ?_⟩
    obtain ⟨x, hx, hs⟩ := sact.f2
    obtain ⟨v', hv, e⟩ := fwdT _ x hx
    exact ⟨v', hv, by rw [e]; exact hs⟩
  have LI : LoopInvA σ3 m n := by
    have hr : ((), σ3) ∈ (rescheduleRequired (Z := Unit) σt).1 := by
      rw [rescheduleRequired_noswitchA (σ := σt) (fun u => nsw u)]
      exact Set.mem_singleton _
    exact LoopInvA.reschedule ⟨sinvT, sidleT, sactT⟩ hr
  have Qk : QKeepA σ σ3 := QKeepA.ofBwd fun q o h => by
    rw [key3] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb y, by rw [e]; exact hy, QObjA.ofTcb rfl⟩
    · exact ⟨o, h, QObjA.refl o⟩
  have wAll : WritesIn st s s3 (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    (w1.trans W3).mono fun b hb => hb.elim (fun h => h.f0.stepN hT)
      (fun h => schedStepN_backA F1.2.1 w1.1 (Or.inl (Or.inl (Or.inr h))))
  exact J.of_ipcStepA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    wAll F.1 F.2.1 Qk F.2.2 (fun _ _ => rfl) (BlkOK.bxi blk3) sysl symL userOK j7 SR3 ep3 ntfn3 reply K
    (fun u hu O h h8 => tw3 u hu O (by omega) h8 (by omega)) LI.sinv LI.sidle rv blkQ sv

set_option maxHeartbeats 2000000 in
/-- **TCB SetTLSBase on the current thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setTlsSelfA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t v : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetTLSBase) (hlen : ¬ len < 1#u64)
    (hv : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok v) (hself : t = L.curW s) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have sact1 : SActA σ1 :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA, Function.update_self],
      Or.inr (Or.inl rfl)⟩⟩
  have hcur1 : σ1.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have eq1 : L.curW s1 = L.curW s := specPtr_inj (hcur1.symm.trans hcur0)
  have hno0 : NodePlaced st Z.T s (L.cpu s) := J.sr.core.nodes _ J.sr.sch.cpuCs
  have hcta : TcbAddr (L.curW s) := J.sr.core.tcbs _ J.sr.curT
  have h01 : L.actionW s1 = 0#u64 := by
    have e : L.actionW s1 = L.actionW s :=
      act_wr_field hno0 J.sr.curT hcta (stA_eq _) (by simp) (by simp)
    have h0 : L.actionW s = 0#u64 := by
      have hh := J.j.1.sch.act.symm.trans J.act
      by_contra hn0
      unfold actOfA at hh
      simp [hn0] at hh
      split at hh <;> simp at hh
    rw [e, h0]
  obtain ⟨-, eq3, K⟩ := J1.setTlsSelf_stepA (v := v) (y := y) sact1 (fun u h => J.noSwitch u h) h01 ht hy
  set s2 := L.wr s1 (Endp.regA t (regIdxA tlsBaseRegister)) v with hs2
  have hidx : layout.reg.TLS_BASE = regIdxA tlsBaseRegister := by
    rw [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
    rfl
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) 1#u64, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetTLSBase_postA (ctx := ⟨len, buf, call, slot, extra⟩) hstall hlen hv hr, hidx]
    dsimp only
    rw [← hs2]
    have e2 : L.curW s2 = L.curW s := by
      refine Eq.trans ?_ eq1
      have hq := J1.sys.ent.bxi.1.choose_spec.choose_spec
      have hn : NodePlaced st H.tcbs s1 (L.cpu s1) := hq.nodes _ hq.cur
      have hta : TcbAddr t := J1.sr.core.tcbs t ht
      have htT : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
      have c0 : layout.node.CUR_THREAD.val < 4288 := by simp
      have hlt : (regIdxA tlsBaseRegister).val < 37 := Endp.regIdxA_lt _
      have al : Aligned (Endp.regA t (regIdxA tlsBaseRegister)) := (Endp.regA_tf hta hlt).1
      have er : Endp.regA t (regIdxA tlsBaseRegister) = wa t 536#u64 := by
        apply UScalar.eq_of_val_eq
        have h1 : (regIdxA tlsBaseRegister).val = 35 := rfl
        have h2 : (536#u64 : U64).val = 536 := by simp
        rw [Endp.regA_val hta hlt, Notif.tfield_val hta (by omega : (536#u64 : U64).val < 4096), h1, h2]
      have hw : WritesIn st s1 s2 (· = Endp.regA t (regIdxA tlsBaseRegister)) := writesIn_wr al
      have ecpu : L.cpu s2 = L.cpu s1 := L.cpu_wr _ _ _
      unfold LawfulStore.curW
      rw [ecpu, nodeAt_of_ksb hw.1]
      refine hw.mem_eq (nodeAt_aligned hn c0 (by simp)) fun e => ?_
      exact node_ne_field hn c0 htT hta (K := 536#u64) (by simp) (e.trans er)
    rw [if_pos (hself.trans e2.symm), eq3, bind_ok]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (tlsActA σ1 (specPtr t) y v.bv) m
  have J2 := K sysl symL userOK j7
  refine ⟨xc, σ1, _, _, hkc, rfl, hsp, ?_, hdec, Z.Q, Z.R, J2, Sched.BodyEndA.ofTcbUpdChoose J hkc hy⟩
  refine tlsSpecSelfA hy ?_ (fun u h => J.noSwitch u h)
  show specPtr t = σ1.curThread
  rw [hcur1, eq1, ← hself]

end

end

end Fl4ProofsA64.P3
