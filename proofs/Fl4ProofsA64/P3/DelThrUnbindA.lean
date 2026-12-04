/-
P3 (AArch64, delete hooks W3, contract §72): **the Thread finaliser, first stages**.

* `JStage3TA.thrUnbind_recA`: `notification.unbind_notification t` (the TCB side of the unbinding) refines
  `unbindNotification t` and `JStage3TA` holds again at the same ghosts. P1's `BndS` (`BlkOK`) gives the bound
  notification's back link, so the program is `unbind_maybe_notification` of it (`ntfnBoundUnlinkA`).
* `JStage3TA.thrFront_recA`: the finaliser's first three calls: `remote_tcb_stall` (a no-op under [S]
  `numNodes = 1`), `vcpu.detach` and `unbind_notification`.

Premises: [S] `h1` (`numNodes = 1`), [P] `hCs`; [P] `hDet`, the conclusion of S4's frozen `vcpu_detach_stage3TA`
(`handoff/s4-detach-stmt.lean`) at `(s, a, σ, t)`, verbatim. Its own premises (among them `SchedValidA σ`, G1's F8)
are the caller's.
-/
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.DelNtfnRecA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.TcbInvokeNtfnA
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.VcpuPremisesA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- TCB-side and notification-side unbinding are the same spec step when the two links name each other. -/
theorem unbindNotification_eq_maybeA {σ : Fl4SpecA64.State Unit} {n t : ObjRef} {x : Notification} {y : Tcb}
    (hk : σ.kheap n = some (.notification x)) (ht : σ.kheap t = some (.tcb y)) (hb : x.ntfnBoundTcb = some t)
    (hf : y.tcbBoundNotification = some n) :
    unbindNotification (Z := Unit) t σ = unbindMaybeNotification (Z := Unit) n σ := by
  have e1 : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification t σ = ({(some n, σ)}, False) := by
    unfold getTcbObjRef
    rw [threadGet_eqA _ ht, hf]
  have e2 : getNtfnObjRef (Z := Unit) Notification.ntfnBoundTcb n σ = ({(some t, σ)}, False) := by
    unfold getNtfnObjRef getSkObjRef
    rw [nd_bind_oneSc (getSimpleKo_ntfnSc hk), hb]
    rfl
  unfold unbindNotification unbindMaybeNotification
  rw [nd_bind_oneSc e1, nd_bind_oneSc e2]
  simp only [NonDet.maybeM]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  [J7PpA st J7] [J7PpKA st J7]

set_option maxHeartbeats 1000000 in
/-- **The record across `unbind_notification t`** (module docstring). The write set is the notification's bound
word and the thread's. -/
theorem JStage3TA.thrUnbind_recA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) :
    notification.unbind_notification st s t ⦃ s' => ∃ σ',
      unbindNotification (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
      WritesIn st s s' (fun b => b = ntfnBtA (L.mem s (boundA t)) ∨ b = boundA t) ∧
      (L.mem s (boundA t) ≠ 0#u64 → L.mem s (boundA t) ∈ N) ∧
      OSKeep st OS s s' ∧ SchedFrameA σ σ' ∧ TcbFinKeepA σ σ' ∧ RefK σ σ' ∧
      (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3368 → L.mem s' (wa u K) = L.mem s (wa u K)) ∧
      (∀ R7 : Set U64 → JSlotA S, J7 = J7LA st R7 → Std6KeepA st Z H OS Bf s σ s' σ') ⦄ := by
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have blk := J.blkA
  have bnd : L.mem s (boundA t) ≠ 0#u64 → L.mem s (boundA t) ∈ H.ntfns := blk.2.2.1.2.2.bnd t htT
  have bnd' : L.mem s (boundA t) ≠ 0#u64 → L.mem s (boundA t) ∈ N := fun h =>
    J.ipcHeapCov.ntfn _ (bnd h)
  obtain ⟨y, hy, hrel⟩ := J.ep.tcb t ht
  by_cases h0 : L.mem s (boundA t) = 0#u64
  · have e : notification.unbind_notification st s t = ok s := by
      unfold notification.unbind_notification obj.Tcb.bound_ntfn
      simp only [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.BOUND_NTFN.spec, bind_ok, lift, L.read_eq]
      change (if (L.mem s (boundA t)) != 0#u64 then _ else ok s) = ok s
      rw [h0]
      rfl
    have hb : y.tcbBoundNotification = none := by
      have : tBoundA t = boundA t := rfl
      rw [hrel.bound, this, h0, Notif.optRef_zero]
    have sp : unbindNotification (Z := Unit) (specPtr t) σ = ({((), σ)}, False) := by
      have e1 : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr t) σ = ({(none, σ)}, False) := by
        unfold getTcbObjRef
        rw [threadGet_eqA _ hy, hb]
      unfold unbindNotification
      rw [nd_bind_oneSc e1]
      rfl
    rw [e, WP.spec_ok]
    exact ⟨σ, sp, J, WritesIn.refl _ _, bnd', OSKeep.reflA _, ⟨SpecSchedA.refl _, SSzA.refl _, rfl⟩,
      fun _ z h => ⟨z, h, rfl, rfl, rfl⟩, RefK.refl _, fun _ _ _ _ _ _ => rfl, fun _ _ {_} _ h => h⟩
  · set p := L.mem s (boundA t) with hpdef
    have hpN : p ∈ N := bnd' h0
    have hpH : p ∈ H.ntfns := bnd h0
    have back : L.mem s (ntfnBtA p) = t := blk.2.2.1.2.2.bs.tb t htT h0
    have eB : ntfnBtA p = Notif.nBoundA p := rfl
    have hth := (J.sr.thT t).2 ht
    have t0 : t ≠ 0#u64 := J.sr.place.nz t _ hth
    obtain ⟨x, hk, hnrel⟩ := J.ntfn.ntfn p hpN
    have back' : L.mem s (Notif.nBoundA p) = t := by rw [← eB]; exact back
    have hxb : x.ntfnBoundTcb = some (specPtr t) := by rw [hnrel.bound, back']; exact Notif.optRef_ne t0
    have hyb : y.tcbBoundNotification = some (specPtr p) := by
      have : tBoundA t = boundA t := rfl
      rw [hrel.bound, this, ← hpdef]; exact Notif.optRef_ne h0
    have eun : notification.unbind_notification st s t =
        ok (L.wr (L.wr s (ntfnBtA p) 0#u64) (boundA t) 0#u64) :=
      tcbUnbindNtfnWritesA s t p h0 hpdef.symm
    obtain ⟨s2, σ2, ev2, sp2, w2, R2, E2, F2, K2, T2, S2, B2, q2⟩ := ntfnBoundUnlinkA (st := st) J.ntfn J.ep hP hpN
    have hs2 : s2 = L.wr (L.wr s (ntfnBtA p) 0#u64) (boundA t) 0#u64 := by
      obtain ⟨y0, hy0, -⟩ := J.ntfn.tcb t ht
      obtain ⟨e1, -⟩ := irqUnbindNotificationTcb_someA (st := st) hk hy0 t0 hxb back'
      rw [ev2] at e1
      exact ok_inj_ff e1
    have w' : WritesIn st s s2 (fun b => b = ntfnBtA p ∨ b = boundA t) := by
      have aB : Aligned (boundA t) := (a_bound (hP.e.tcb t ht)).1
      have hna := hP.n.ntfn p hpN
      have aN : Aligned (ntfnBtA p) := by
        rw [eB, Notif.nBoundA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp)
      subst hs2
      refine ⟨by rw [L.ksb_wr, L.ksb_wr], by rw [L.cpu_wr, L.cpu_wr], fun b hb hn => ?_⟩
      rw [L.mem_wr_ne aB hb (fun h => hn (Or.inr (UScalar.eq_of_val_eq h).symm)),
        L.mem_wr_ne aN hb (fun h => hn (Or.inl (UScalar.eq_of_val_eq h).symm))]
    have sp : unbindNotification (Z := Unit) (specPtr t) σ = ({((), σ2)}, False) := by
      rw [unbindNotification_eq_maybeA hk hy hxb hyb]; exact sp2
    have hc2 : ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ).1 := by rw [sp2]; exact rfl
    rw [eun, WP.spec_ok, ← hs2]
    refine ⟨σ2, sp, ?_, w', bnd', ?_⟩
    all_goals
      have wF : WritesIn st s s2 (NtfnFinW st Z m σ s ∅ p) := w'.mono fun b hb => by
        rcases hb with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨t, ht, h⟩))
      have w : WritesIn st s s2 (SchedStepNWA (st := st) N E Rp Z m σ s) :=
        wF.mono fun _ h => J.finW_stepNA hpN (Set.empty_subset _) h
    swap
    · refine ⟨J.sigW_osKeepA w, F2, T2, unbindMaybeNotification_refK (specPtr p) σ ((), σ2) hc2,
        fun u hu K k1 k2 k3 => w'.mem_eq (field_aligned (J.sr.core.tcbs u hu) k1 k2) ?_,
        fun R7 e => by subst e; exact fun {_} sub h => Std6GA.schedStepA J h sub w (J.sigW_osKeepA w) F2⟩
      have hfu := (J.sr.core.tcbs u hu).fits
      have hft := (J.sr.core.tcbs t ht).fits
      have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      rintro (e | e)
      · have hna := hP.n.ntfn p hpN
        have vN : (ntfnBtA p).val = p.val + 24 := by
          rw [eB, Notif.nBoundA_eq, Notif.nfield_val hna (by simp)]; simp
        have := hP.n.disj p hpN u hu
        have h' := congrArg (fun w : U64 => w.val) e
        simp only [hv, vN] at h'
        omega
      · have v : (boundA t).val = t.val + 3368 := by
          have e : boundA t = wa t 3368#u64 := rfl
          rw [e, wa_valm, show (3368#u64 : U64).val = 3368 by simp]; exact Nat.mod_eq_of_lt (by omega)
        have h' := congrArg (fun w : U64 => w.val) e
        simp only [hv, v] at h'
        by_cases eu : u = t
        · subst eu; omega
        · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth eu
          have hsz : ObjKindA.size .tcb = 4096 := rfl
          omega
    have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
      have h := Fl4ProofsA64.P1.notification.unbind_notification.blk (st := st) s t blk htT
      rw [eun, WP.spec_ok, ← hs2] at h
      exact h
    have rv' : RunVcpuInv st Z.T s2 := by
      have h := Fl4ProofsA64.P1.notification.unbind_notification.rvst (st := st) s t blk htT
      rw [eun, WP.spec_ok, ← hs2, J.tcbs] at h
      exact J.runVcpu.rvSt h
    have H2 : SchedSRA st Z m κ s2 σ2 := by
      refine J.sr.stable w' (fun b hb => ?_) S2 B2
      have hna := hP.n.ntfn p hpN
      rcases hb with rfl | rfl
      · have v := J.ntfnLink_ipcA hpN (b := ntfnBtA p) (Or.inr rfl)
        rintro (⟨c, hc', o, ho, e⟩ | e | e | ⟨u, hu, K, hK, e⟩ | h)
        · have hn := J.sr.node_in hc' ho
          have hk := J.ipc_ksA (b := ntfnBtA p) (Or.inl ⟨p, hpN, v.1, by omega⟩)
          rw [← e] at hn
          omega
        · have hk := J.ipc_ksA (b := ntfnBtA p) (Or.inl ⟨p, hpN, v.1, by omega⟩)
          have hfit := J.sr.ksFit
          have : (wa (L.ksb s) 8#u64).val = (L.ksb s).val + 8 := by
            rw [wa_valm, show (8#u64 : U64).val = 8 by simp]; unfold ksSizeA at hfit; exact Nat.mod_eq_of_lt (by omega)
          rw [e, this] at hk
          unfold ksSizeA at hk; omega
        · have hk := J.ipc_ksA (b := ntfnBtA p) (Or.inl ⟨p, hpN, v.1, by omega⟩)
          have hfit := J.sr.ksFit
          have : (wa (L.ksb s) 16#u64).val = (L.ksb s).val + 16 := by
            rw [wa_valm, show (16#u64 : U64).val = 16 by simp]; unfold ksSizeA at hfit; exact Nat.mod_eq_of_lt (by omega)
          rw [e, this] at hk
          unfold ksSizeA at hk; omega
        · have huH : H u = some .tcb := by
            have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
            exact this
          have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hfit := (J.sr.core.tcbs u hu).fits
          have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
          exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp)
            ⟨by rw [e, hv]; omega, by rw [e, hv]; simp only [HKind.bits]; omega⟩ (Or.inl ⟨p, hpN, v.1, by omega⟩)
        · have := J.sr.scp.th_out h (J.ipcPlace.notification p hpN)
          simp only [ObjKindA.size] at this
          omega
      · have hfit := (J.sr.core.tcbs t ht).fits
        have v : (boundA t).val = t.val + 3368 := by
          have e : boundA t = wa t 3368#u64 := rfl
          rw [e, wa_valm, show (3368#u64 : U64).val = 3368 by simp]; exact Nat.mod_eq_of_lt (by omega)
        have hks := J.sr.tcb_ks ht
        have hsz : ObjKindA.size .tcb = 4096 := rfl
        rintro (⟨c, hc', o, ho, e⟩ | e | e | ⟨u, hu, K, hK, e⟩ | h)
        · have hn := J.sr.node_in hc' ho
          rw [← e, v] at hn
          unfold ksSizeA at hks hn; omega
        · have hfit' := J.sr.ksFit
          have : (wa (L.ksb s) 8#u64).val = (L.ksb s).val + 8 := by
            rw [wa_valm, show (8#u64 : U64).val = 8 by simp]; unfold ksSizeA at hfit'; exact Nat.mod_eq_of_lt (by omega)
          have h' := congrArg (fun w : U64 => w.val) e
          simp only [v, this] at h'
          unfold ksSizeA at hks; omega
        · have hfit' := J.sr.ksFit
          have : (wa (L.ksb s) 16#u64).val = (L.ksb s).val + 16 := by
            rw [wa_valm, show (16#u64 : U64).val = 16 by simp]; unfold ksSizeA at hfit'; exact Nat.mod_eq_of_lt (by omega)
          have h' := congrArg (fun w : U64 => w.val) e
          simp only [v, this] at h'
          unfold ksSizeA at hks; omega
        · have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have ne : K.val ≠ 3368 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hft := (J.sr.core.tcbs u hu).fits
          have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
          have h' := congrArg (fun w : U64 => w.val) e
          simp only [v, hv] at h'
          by_cases eu : u = t
          · subst eu; omega
          · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth eu
            omega
        · have := J.sr.scp.th_out h hth
          omega
    have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3328 ∧ K.val ≠ 3368 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧
          K.val ≠ 3504 ∧ K.val ≠ 3592) → L.mem s2 (wa u K) = L.mem s (wa u K) :=
      fun u hu K h1 h2 h3 => wF.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2)
        (J.tcbWord_offFinA hpN (Set.empty_subset _) hu h1 h3)
    have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s2 Z.Q Z.R := by
      obtain ⟨Q0, R0, h⟩ := blk'.1
      exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact H2.core)
    have kb : L.ksb s2 = L.ksb s := w.1
    have poolOff : PoolOff st H Z.Cs OS s2 := fun i => by
      have h0 := J.poolOff i
      rw [vspace.asid_table.eq] at h0 ⊢
      have v := AtOff.v i
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have e : L.mem s2 (wa (L.ksb s2) (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
        rw [kb]
        refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
        have h32 := J.j.1.ksbAl
        show (wa (L.ksb s) (AtOff i)).val % 8 = 0
        omega
      rw [e]
      refine (WP.spec_ok _).2 fun hne asid => ?_
      have q := (WP.spec_ok _).1 h0 hne asid
      exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
    have U : RefK σ σ2 := unbindMaybeNotification_refK (specPtr p) σ ((), σ2) hc2
    have K := K2
    have TK := T2
    have reply : ReplyStackRelA (L.mem s2) Rp Z.C σ2 (scNameA m) stack := by
      refine J.reply.ntfnFr K fun r hr => ?_
      obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
      have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s2 (wa r o) = L.mem s (wa r o) := by
        intro o o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine wF.mem_eq ?_ (J.reply_offFinA hpN (Set.empty_subset _) hr (by omega) (by omega))
        show (wa r o).val % 8 = 0
        omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
    have mcp : McpRelA Z.T m (L.mem s2) σ2 :=
      J.mcp.ntfnFr K fun u hu => ⟨tw u hu 3440#u64 (by simp) (by simp) (by simp),
        tw u hu 3456#u64 (by simp) (by simp) (by simp)⟩
    have yr : YieldRelA Z.T Z.C m (L.mem s2) σ2 :=
      J.yieldRel.ntfnFr K fun u hu => tw u hu 3472#u64 (by simp) (by simp) (by simp)
    have buf : BufCover st Z.T Bf s2 σ2 :=
      J.bufCover_wA wF (fun u hu K hK => J.tcbWord_offFinA hpN (Set.empty_subset _) hu (by omega) (by omega))
        (fun q z h => by
          obtain ⟨z', hz, -, b, c⟩ := TK q z h
          exact ⟨z', hz, b, c⟩)
    have bufAl : UtBufAlA Z.T σ2 := fun u hu z hz => by
      obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
      obtain ⟨z', hz', -, -, e⟩ := TK _ _ hx0
      rw [hz] at hz'; cases hz'
      rw [e]; exact J.bufAl u hu x0 hx0
    have idle : IdleNoFaultA m σ2 := fun c hc' => by
      obtain ⟨x0, hx0, hf⟩ := J.idleNoFault c hc'
      obtain ⟨z, hz, e, -⟩ := TK _ _ hx0
      exact ⟨z, hz, e.trans hf⟩
    have scCov : ScCovA Z.C m σ2 := fun q z k h => by
      obtain ⟨z', hz⟩ := F2.2.1 q z k h
      exact J.scCov q z' k hz
    have inv : LoopInvA σ2 m n := LoopInvA.refK ⟨J.sinv, J.sidle, J.sact⟩ U
    have j := J.j57_stepNWA w σ2
    have nsw : NoSwA σ2 := fun u c => J.noSwitch u (by rw [U.1] at c; exact c)
    have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stack sc, RBlk st s2 q := by
      refine J.vr_specA blk' (fun _ _ h => h) (fun sc _ q _ c _ _ x0 o hx0 _ => ?_) E2
        (fun c hc => tw c hc 3360#u64 (by simp) (by simp) (by simp))
      obtain ⟨z, hz, k⟩ := (U.2.1 (specPtr c)).tcbF hx0
      exact ⟨z, hz, k.1⟩
    have bq : BlkQueuedA Z.T E N (L.mem s2) σ2 := by
      have M := unbindMaybeNotification_blkA (specPtr p) σ _ hc2
      refine J.blkQ.finA M (fun u hu => ?_) (fun u hu => ?_) (fun z hz => ?_) (fun z q hz ho r hr => ?_)
      · obtain ⟨z, hz, -⟩ := J.ntfn.tcb u hu
        exact ⟨z, hz⟩
      · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp)
      · rw [hk] at hz; cases hz
      · rw [hk] at hz; cases hz
        obtain ⟨x', hx', e⟩ := q2 x hk
        exact Or.inr ⟨x', q, hx', e.trans ho, hr⟩
    exact JStage3TA.of_schedWrN (blkQ := bq) J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
      (s' := s2) (a' := a) (σ' := σ2) w F2.1 F2.2.1 (Sched.qk_of hc2) F2.2.2 J.j.1.ar (fun _ _ => rfl) bufAl (J.ent_stepNWA w blk')
      sq poolOff H2 scCov E2 R2 reply buf idle mcp yr inv.sinv inv.sidle rv' hvr nsw inv.sact j.1 j.2

end

end

end Fl4ProofsA64.P3
