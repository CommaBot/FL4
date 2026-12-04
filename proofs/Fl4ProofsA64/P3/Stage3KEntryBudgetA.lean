/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 2): **the body's exports across `timer::fire`**.

`BodyExitA σ` is what a kernel body owes `syscall.finish` besides the record and `SwA` (Architect, 2026-12-04: G-A,
G-C; to become exports of `DispPostA`, Plan B): the clock bound `ValidMachineTimeA`, the current SC's `OffReadyA` /
`OffOKA` when it is the idle SC or active, and, when resuming, a current thread in a state `activate_thread` accepts.

* `sendSignal_ctStA`: a signal keeps the current thread's state when it is one `activate_thread` accepts (the woken
  thread was blocked, so it is another one).
* `BodyExitA.signal`: one `send_signal` keeps `BodyExitA`.
* `JStage3A.fire_budgetA`: `fire_recA` with `BodyExitA` carried through the fires loop.

Named premises: [J] `BodyExitA σ` at the body's state; `hcore`, `hSig` as `fire_recA`'s.

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntrySchedA
import Fl4ProofsA64.P3.Stage3SigBudgetA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.Stage3KEntryDomA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

theorem activate_not_blockedA {ts : ThreadState} (h : ActivateStateOKA ts) :
    BlockedTsA ts = false ∧ receiveBlocked ts = false := by
  rcases h with h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩

/-- A signal keeps the state of a thread in a state `activate_thread` accepts (any outcome). -/
theorem sendSignal_ctStMA (n : ObjRef) (badge : Badge) (σ0 : State Unit) {c : ObjRef} {x0 : Tcb}
    (hc : σ0.kheap c = some (.tcb x0)) (ok0 : ActivateStateOKA x0.tcbState)
    (hI : FIA σ0) (hD : RqDomPrio σ0) (hid : IdleSt σ0) (hQ : SigQ n σ0)
    {σ : State Unit} (mem : ((), σ) ∈ (sendSignal (Z := Unit) n badge σ0).1) :
    ∀ x, σ.kheap c = some (.tcb x) → x.tcbState = x0.tcbState := by
  have T : HT (fun s => s = σ0) (sendSignal (Z := Unit) n badge)
      (fun _ s => ∀ x, s.kheap c = some (.tcb x) → x.tcbState = x0.tcbState) := by
    have same : ∀ (s : State Unit), (∀ p y, s.kheap p = some (.tcb y) → ∃ x, σ0.kheap p = some (.tcb x) ∧
        y.tcbState = x.tcbState) → ∀ x, s.kheap c = some (.tcb x) → x.tcbState = x0.tcbState := by
      intro s k x hx
      obtain ⟨x1, h1, e⟩ := k c x hx
      rw [hc] at h1
      rw [e, KernelObject.tcb.inj (Option.some.inj h1)]
    have other : ∀ (d : ObjRef) (s : State Unit), KI d σ0 s → c ≠ d →
        ∀ x, s.kheap c = some (.tcb x) → x.tcbState = x0.tcbState := by
      intro d s k ne x hx
      obtain ⟨x1, h1, e⟩ := k.1 c x hx ne
      rw [hc] at h1
      rw [e, KernelObject.tcb.inj (Option.some.inj h1)]
    unfold sendSignal
    refine HT.bind (Q := fun ntfn s => s = σ0 ∧ s.kheap n = some (.notification ntfn)) ?_ fun ntfn => ?_
    · intro s hs r hr
      obtain ⟨hk, es⟩ := getNotification_mem hr
      obtain ⟨a, s'⟩ := r
      simp only at hk es ⊢
      subst es
      exact ⟨hs, hk⟩
    have ns : ∀ (o : Notification), HT (fun s => s = σ0 ∧ s.kheap n = some (.notification ntfn))
        (setNotification (Z := Unit) n o) (fun _ s => ∀ x, s.kheap c = some (.tcb x) → x.tcbState = x0.tcbState) := by
      intro o s hs r hr
      have k := (by tpres : TPres (setNotification (Z := Unit) n o)) s r hr
      refine same _ fun p y hy => ?_
      obtain ⟨-, -, -, -, -, kb, -⟩ := k
      obtain ⟨x, hx, -, e⟩ := kb p y hy
      exact ⟨x, hs.1 ▸ hx, e⟩
    rcases ntfn with ⟨o, bt, nsc⟩
    cases o with
    | idleNtfn =>
      cases bt with
      | none => exact ns _
      | some tcb =>
        dsimp only
        refine HT.bind (Q := fun ts s => (s = σ0 ∧ s.kheap n =
              some (.notification { ntfnObj := .idleNtfn, ntfnBoundTcb := some tcb, ntfnSc := nsc })) ∧
            ∃ x, s.kheap tcb = some (.tcb x) ∧ x.tcbState = ts) ?_ fun ts => ?_
        · show HT _ (threadGet (Z := Unit) Tcb.tcbState tcb) _
          exact HT.threadGet _ tcb fun s hs x hx => ⟨hs, x, hx, rfl⟩
        refine HT.ite (fun hr => ?_) (fun _ => HT.mono (ns _) (fun s h => h.1) (fun _ _ h => h))
        cases ts with
        | blockedOnReceive ep rp d =>
          intro s hs r hr'
          obtain ⟨⟨es, -⟩, x, hx, hst⟩ := hs
          subst es
          have ne : c ≠ tcb := fun e => by
            rw [← e, hc] at hx
            rw [← KernelObject.tcb.inj (Option.some.inj hx)] at hst
            rw [hst] at ok0
            have := (activate_not_blockedA ok0).2
            cases this
          have hBA : BAs [tcb] s := fun u hu y sc e hsc => by
            have hu' : u = tcb := List.mem_singleton.1 hu
            subst hu'
            rw [hx] at e
            have := KernelObject.tcb.inj (Option.some.inj e)
            subst this
            obtain ⟨y', k, ey, ea⟩ := hI.1.blk u x sc hx (by rw [hst]; rfl) hsc
            exact ⟨x, sc, hx, hsc, y', k, ey, ea⟩
          have hrecv : RecvSt tcb s := fun y hy => by
            rw [hx] at hy
            have := KernelObject.tcb.inj (Option.some.inj hy)
            subst this
            exact ⟨ep, rp, d, hst⟩
          obtain ⟨⟨u, s1⟩, h1, h2⟩ := mem_bindA.1 hr'
          have hC := cancelIpcRecv_fia tcb s s ⟨hI, hD, ⟨KI.refl tcb s, hBA⟩, hrecv⟩ ⟨u, s1⟩ h1
          obtain ⟨-, hKI⟩ := wakeTail_fia tcb n badge s s1 hC r h2
          exact other tcb _ hKI ne
        | _ => simp [receiveBlocked] at hr
    | waitingNtfn q =>
      dsimp only
      rcases q with _ | ⟨hd, tl⟩
      · intro s _ r hr
        unfold updateWaitingNtfn at hr
        obtain ⟨x, hx, -⟩ := mem_bindA.1 hr
        exact absurd rfl hx.1
      · intro s hs r hr
        obtain ⟨es, hk⟩ := hs
        subst es
        obtain ⟨y, hy, hst⟩ := hQ _ (hd :: tl) hd hk rfl (List.mem_cons_self ..)
        have hb : ∀ x, s.kheap (the (hd :: tl).head?) = some (.tcb x) → BlockedTsA x.tcbState = true := fun x hx => by
          change s.kheap hd = some (.tcb x) at hx
          rw [hy] at hx
          have := KernelObject.tcb.inj (Option.some.inj hx)
          subst this
          rw [hst]; rfl
        have ne : c ≠ hd := fun e => by
          rw [← e, hc] at hy
          rw [← KernelObject.tcb.inj (Option.some.inj hy)] at hst
          rw [hst] at ok0
          have := (activate_not_blockedA ok0).1
          cases this
        obtain ⟨-, hKI⟩ := updateWaitingNtfn_fia n (hd :: tl) badge s s ⟨rfl, hI, hD, List.cons_ne_nil _ _, hb⟩ r hr
        exact other hd _ hKI ne
    | activeNtfn b => exact ns _
  exact T σ0 rfl _ mem

/-- A signal keeps the state of a thread in a state `activate_thread` accepts. -/
theorem sendSignal_ctStA (n : ObjRef) (badge : Badge) (σ0 : State Unit) {c : ObjRef} {x0 : Tcb}
    (hc : σ0.kheap c = some (.tcb x0)) (ok0 : ActivateStateOKA x0.tcbState)
    (hI : FIA σ0) (hD : RqDomPrio σ0) (hid : IdleSt σ0) (hQ : SigQ n σ0)
    {σ : State Unit} (h : sendSignal (Z := Unit) n badge σ0 = ({((), σ)}, False)) :
    ∀ x, σ.kheap c = some (.tcb x) → x.tcbState = x0.tcbState :=
  sendSignal_ctStMA n badge σ0 hc ok0 hI hD hid hQ (by rw [h]; exact Set.mem_singleton _)

/-- **One `send_signal` keeps `BodyExitA`.** -/
theorem BodyExitA.signal {n : ObjRef} {badge : Badge} {σ σ' : State Unit} (B : BodyExitA σ)
    (hI : FIA σ) (hD : RqDomPrio σ) (hid : IdleSt σ) (hQ : SigQ n σ) (hct : ∃ x, σ.kheap σ.curThread = some (.tcb x))
    (h : sendSignal (Z := Unit) n badge σ = ({((), σ')}, False)) : BodyExitA σ' := by
  have mem : ((), σ') ∈ (sendSignal (Z := Unit) n badge σ).1 := by rw [h]; exact Set.mem_singleton _
  have K : BKeepA σ σ' := sendSignal_bkA n badge σ _ mem
  refine ⟨?_, fun y' k hy hc g => ?_, fun ha x hx => ?_⟩
  · unfold ValidMachineTimeA
    rw [K.time, K.ms]
    exact B.validTime
  · rw [K.csc] at hy hc
    obtain ⟨y, h0, er, em⟩ := K.sc y' k hy
    have act : σ.curSc = idleScPtr ∨ scActive y = true := hc.imp_right fun a => by
      unfold scActive at a ⊢; rw [← em]; exact a
    obtain ⟨R, O⟩ := B.budget y k h0 act (g.imp (fun h => by rwa [K.used] at h) K.act)
    have hd : refillHd y' = refillHd y := by unfold refillHd; rw [er]
    refine ⟨fun z j hz => ?_, fun hu z j hz _ => ?_⟩
    · rw [K.csc, hy] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd, K.used, K.time]
      exact R y k h0
    · rw [K.csc, hy] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [K.used] at hu ⊢
      rw [hd, K.time]
      exact O hu y k h0 fun ne => act.resolve_left ne
  · obtain ⟨x0, h0⟩ := hct
    have ok0 := B.ctAct (K.act ha) x0 h0
    rw [K.ct] at hx
    rw [sendSignal_ctStA n badge σ h0 ok0 hI hD hid hQ h x hx]
    exact ok0

/-- A reprogram request changes nothing `BodyExitA` reads. -/
theorem BodyExitA.repr {σ : State Unit} (B : BodyExitA σ) : BodyExitA { σ with reprogramTimer := true } :=
  ⟨B.validTime, B.budget, B.ctAct⟩

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A record state's ready queues hold each thread at its own domain and priority. -/
theorem JStage3A.rqDomPrioA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : RqDomPrio σ := by
  intro f d p x hx hm
  by_cases hd : d = 0
  swap
  · rw [J.sr.rest.rqDom d p hd] at hm; cases hm
  subst hd
  have hpv : (⟨BitVec.ofNat 64 p.toNat⟩ : U64).val = p.toNat := by
    show (BitVec.ofNat 64 p.toNat).toNat = p.toNat
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
  have hp256 : (⟨BitVec.ofNat 64 p.toNat⟩ : U64).val < 256 := by rw [hpv]; exact p.isLt
  have e := J.sr.rest.rq ⟨BitVec.ofNat 64 p.toNat⟩ hp256
  rw [hpv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  rw [e, List.mem_map] at hm
  obtain ⟨u, hu, rfl⟩ := hm
  have uT := J.sr.core.memT J.sr.sch.cpuCs hp256 hu
  have pw := (J.sr.core.inQ _ J.sr.sch.cpuCs _ hp256 _ hu).2
  obtain ⟨x', hx', dom, -, pr⟩ := J.sr.rest.prio u uT
  rw [hx] at hx'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
  refine ⟨dom.symm, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [← pr, pw, hpv]

/-- `fire_budgetA` with the concrete domain words kept. -/
theorem JStage3A.fire_budgetDomA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hcore : m.curCore < fl4A64Platform.numNodes) (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄) :
    timer.fire st ar s a ⦃ r => ∃ σ1 Q Rl, fl4TimerFires σ σ1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ∧ BodyExitA σ1 ∧
        DomWordsA (st := st) s r.1 ⦄ := by
  obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  have hks := J.ko
  have W0 : SW st H Z.Cs OS Z.V ia ie Ac s s := SW.start J.sys.sysl J.symL J.blkA
  have domStepA : ∀ {s1 s2 : S} {a1 : A} {σ1 : State Unit} {Q Rl},
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m →
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 →
      K8.FootD st H.tcbs Z.Cs H.frame H.scs H.scBits (EH H) s1 s2 → DomWordsA (st := st) s1 s2 := by
    intro s1 s2 a1 σ1 Q Rl J1 b1 w
    obtain ⟨⟨Q1, R1, q⟩, -, -, hS, hSg⟩ := b1
    exact domWords_of_footDA q hS hSg J1.sr.toSchedSRN.ksb_al w
  let Inv : S → A → State Unit → Prop := fun s1 a1 σ1 =>
    (∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m) ∧ SwA σ1 ∧ SW st H Z.Cs OS Z.V ia ie Ac s s1 ∧ BodyExitA σ1 ∧
      DomWordsA (st := st) s s1
  have h := timer.fire_recA (st := st) (ar := ar) (T := Z.T) (Inv := Inv) ?_ ?_ ?_ ?_ s a σ
    ⟨⟨Z.Q, Z.R, J⟩, hSw, W0, B, DomWordsA.refl s⟩
  · refine WP.spec_mono h fun r ⟨σ1, hf, ⟨Q, Rl, J1⟩, sw1, _, B1, D1⟩ => ?_
    exact ⟨σ1, Q, Rl, hf, J1, JStage3A.fireRecA J1 sw1, B1, D1⟩
  · rintro s1 a1 σ1 ⟨⟨Q, Rl, J1⟩, -, -⟩ h0
    exact JStage3A.timerMinA (Z := { Z with Q := Q, R := Rl }) J1 h0
  · rintro s1 a1 σ1 t ⟨⟨Q, Rl, J1⟩, sw1, W1, B1, D1⟩ ht
    have b1 := W1.1.blk
    have h0 := W1.1.sys.ly.h0
    have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
    have SW1 : timer.remove st s1 t ⦃ s2 => SW st H Z.Cs OS Z.V ia ie Ac s s2 ∧ DomWordsA (st := st) s s2 ⦄ :=
      WP.spec_mono (timer.remove.dmd 0#u64 t b1 h0 W1.1.sym W1.1.sys.vr htH) fun s2 ⟨d, b2⟩ =>
        ⟨W1.dmd0 I hc0 hks d b2, D1.trans (domStepA J1 b1 d.w)⟩
    have R := J1.timerRm_recA ht (WP.spec_mono SW1 fun _ w => ⟨w.1.1.sys, w.1.1.sym⟩)
    refine WP.spec_mono (WP.spec_and R SW1) fun s2 ⟨⟨J2, _⟩, W2, D2⟩ => ?_
    exact ⟨⟨⟨Q, Rl, J2⟩, sw1, W2, B1, D2⟩, trivial⟩
  · rintro s1 a1 σ1 t badge ⟨⟨Q, Rl, J1⟩, sw1, W1, B1, D1⟩ ht hb
    have b1 := W1.1.blk
    have h0 := W1.1.sys.ly.h0
    have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
    have r1 : RunVcpuInv st H.tcbs s1 := J1.tcbs ▸ J1.runVcpu
    have hn : L.mem s1 (boundA t) ∈ H.ntfns := b1.2.2.1.2.2.bnd t htH hb
    have hH : H (L.mem s1 (boundA t)) = some .ntfn := hn
    have bt : L.mem s1 (ntfnBtA (L.mem s1 (boundA t))) = t := b1.2.2.1.2.2.bs.tb t htH hb
    refine WP.spec_mono (WP.spec_and (hSig Q Rl s1 a1 σ1 t badge J1 sw1 ht hb)
      (WP.spec_and (notification.send_signal.dmd hA a1 _ badge b1 hn hH h0 W1.1.sym W1.1.sys.vr
          (fun y hy hb => r1.blocked hy hb))
        (notification.send_signal.tinv0 hA s1 a1 _ badge b1 hn hH r1))) ?_
    rintro ⟨s3, a3⟩ ⟨⟨σ', bd, Q', Rl', hs, J3⟩, hd⟩
    simp only [WP.uncurry'_pair] at hd J3 ⊢
    obtain ⟨d3, b3⟩ := hd
    have hQ : SigQ (specPtr (L.mem s1 (boundA t))) σ1 := JStage3A.sigQA J1 (J1.ipcHeapCov.ntfn _ hH)
    have sw3 : SwA σ' := sendSignal_swa _ bd σ1 ⟨sw1, hQ⟩ ((), σ') (by rw [hs]; rfl)
    have R1 := JStage3A.fireRecA J1 sw1
    have B3 : BodyExitA σ' := B1.signal R1.1 (JStage3A.rqDomPrioA J1) R1.2.1 hQ J1.sinv.curTcb hs
    refine ⟨σ', ⟨_, bd, hs⟩, ⟨Q', Rl', J3⟩, sw3, W1.dmd I hc0 hks (fun k hk hia => ?_) d3 b3, B3,
      D1.trans (domStepA J1 b1 d3.w)⟩
    rw [hH] at hk; cases hk
    exact W1.1.sys.ln _ .ntfn hH (LiveQ.ntfn hH (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 htH)))) hia
  · rintro s1 a1 σ1 c ⟨⟨Q, Rl, J1⟩, sw1, W1, B1, D1⟩ hc
    have b1 := W1.1.blk
    have h0 := W1.1.sys.ly.h0
    have ec : c = L.cpu s1 := UScalar.eq_of_val_eq hc
    step with obj.node_set.spec as ⟨s4, es4⟩
    subst es4 ec
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    obtain ⟨Q1, R1, q⟩ := b1.1
    obtain ⟨d4, b4⟩ := nodeW_step 0#u64 b1 h0 W1.1.sym W1.1.sys.vr (by rw [rp]; unfold LowFree; omega)
      (by rw [rp]; omega) (by rw [rp]; omega)
      (writesIn_wr (nodeAt_aligned (q.nodes _ q.cur) (by rw [rp]; omega) (by rw [rp])))
    have W4 := W1.dmd0 I hc0 hks d4 b4
    have rv : RvSt st Z.T s1 (L.wr s1 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) 1#u64) := fun y hy => by
      have hyH : y ∈ H.tcbs := by rw [J1.tcbs]; exact hy
      constructor
      · rw [stA_eq, field_wr_node q q.cur (by rw [rp]; omega) (by rw [rp]) hyH (by simp) (by simp)]
      · rw [show runVcpuA y = core.num.U64.wrapping_add y 3672#u64 from rfl,
          field_wr_node q q.cur (by rw [rp]; omega) (by rw [rp]) hyH (by simp) (by simp)]
    exact ⟨⟨Q, Rl, J1.reprog_recA W4.1.blk W4.1.sys W4.1.sym rv⟩, sw1, W4, B1.repr,
      D1.trans (domStepA J1 b1 d4.w)⟩

/-- **`fire_recA` with the body's exports carried through the fires loop** (module docstring). -/
theorem JStage3A.fire_budgetA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hcore : m.curCore < fl4A64Platform.numNodes) (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄) :
    timer.fire st ar s a ⦃ r => ∃ σ1 Q Rl, fl4TimerFires σ σ1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ∧ BodyExitA σ1 ⦄  :=
  WP.spec_mono (JStage3A.fire_budgetDomA hA hPl J hcore hSw B hSig) fun _ ⟨σ1, Q, Rl, hf, J1, R1, B1, _⟩ => ⟨σ1, Q, Rl, hf, J1, R1, B1⟩

end

end

end Fl4ProofsA64.P3.Sched
