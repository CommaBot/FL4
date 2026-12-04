/-
P3 (AArch64, delete hooks W3 Reply): **the record across the final Reply finaliser, `reply_remove` arm** (the caller
is blocked on this reply). The reply stack shrinks (`of_schedWrSN`); the donation's local facts are the one-core ones.

[P] `hA`, `hCs`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.DelRec6A
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.ReplyHookRecvA
import Fl4ProofsA64.P3.ReplyHookStallA
import Fl4ProofsA64.P3.ReplyNotIdleA
import Fl4ProofsA64.P3.ReplyRemoveFootQA
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.Stage3SchedWrSTA
import Fl4ProofsA64.P3.DelBlkKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A TCB word is not written by the scheduler / SC steps of `reply_remove`, nor is it one of its reply words. -/
theorem JStage3TA.tcbWord_offRemA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p t u K : U64} (hp : p ∈ Rp) (ht : t ∈ Z.T) (hu : u ∈ Z.T) (hK : K.val < 4096)
    (h7 : K.val ≠ 3328 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ RemWrA (st := st) Z m σ s Rp p t (wa u K) := by
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have huH : H u = some .tcb := by
    have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
    exact this
  have offI : ¬ IpcObjWA N E Rp (wa u K) :=
    J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩
  have hP := J.iplaced
  rintro (h | h | h | h)
  · obtain ⟨q, hq, e⟩ := h
    refine offI (Or.inr (Or.inr ⟨q, hq, ?_⟩))
    rcases e with e | e
    · rw [e, (replyNextPlaceA (Z := Z) hP.e hq).2]; omega
    · rw [e, (replyPrevPlaceA (Z := Z) hP.e hq).2]; omega
  · refine offI (Or.inr (Or.inr ⟨p, hp, ?_⟩))
    rw [h, Endp.rTcbA_val]; omega
  · have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, Endp.val_st (hP.e.tcb t ht)] at h'
    by_cases e : u = t
    · subst e; omega
    · have := Endp.tcb_disj hP.e ht hu e
      omega
  · exact J.tcbWord_offMA hu hK h7.2 h

/-- The arm's write set is a scheduler / IPC-object write set. -/
theorem JStage3TA.remW_stepNA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p t b : U64} (hp : p ∈ Rp) (ht : t ∈ Z.T) (h : RemWrA (st := st) Z m σ s Rp p t b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b := by
  have hP := J.iplaced
  rcases h with h | h | h | h
  · obtain ⟨q, hq, e⟩ := h
    refine Or.inr (Or.inr (Or.inr ⟨q, hq, ?_⟩))
    rcases e with e | e
    · rw [e, (replyNextPlaceA (Z := Z) hP.e hq).2]; omega
    · rw [e, (replyPrevPlaceA (Z := Z) hP.e hq).2]; omega
  · refine Or.inr (Or.inr (Or.inr ⟨p, hp, ?_⟩))
    rw [h, Endp.rTcbA_val]; omega
  · have hfit := (J.sr.core.tcbs t ht).fits
    have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e1 := hv 3328#u64 (by simp)
    have eb : b = wa t 3328#u64 := by
      apply UScalar.eq_of_val_eq
      rw [h, Endp.val_st (hP.e.tcb t ht), e1]; rfl
    have o : (3328#u64 : U64).val = 3328 := by simp
    refine Or.inl (Or.inr ⟨t, ht, ?_⟩)
    rw [eb]
    refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
    · have := congrArg (fun w : U64 => w.val) h
      simp only [e1, hv 3664#u64 (by simp)] at this
      simp at this
    · unfold runVcpuA at h
      have := congrArg (fun w : U64 => w.val) h
      simp only [e1, hv 3672#u64 (by simp)] at this
      simp at this
  · exact Or.inl (Or.inl h)

/-- **The notification relation across `reply_remove`**: the caller is no notification waiter. -/
theorem JStage3TA.ntfn_remFrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {s' : S} {σ' : Fl4SpecA64.State Unit} {p t : U64} (hp : p ∈ Rp) (ht : t ∈ Z.T)
    (h5 : (L.mem s (Fl4ProofsA64.P1.stA t)).val = 5)
    (w : WritesIn st s s' (RemWrA (st := st) Z m σ s Rp p t))
    (K : RemKeepA σ σ')
    (Kt : ∀ q y, q ≠ specPtr t → σ.kheap q = some (.tcb y) →
      ∃ y', σ'.kheap q = some (.tcb y') ∧ y'.tcbState = y.tcbState)
    (Ki : ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive)
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') :
    NtfnStateRel N Z.T (L.mem s') σ' := by
  have hP := J.iplaced
  have tk : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 =>
    w.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2) (J.tcbWord_offRemA hp ht hu h1 h3)
  have nw : ∀ q ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 → L.mem s' (wa q K) = L.mem s (wa q K) := by
    intro q hq K h1 h2
    have hna := hP.n.ntfn q hq
    have hv : (wa q K).val = q.val + K.val := Notif.nfield_val hna (by omega)
    refine w.mem_eq (Notif.nfield_aligned hna (by omega) h2) ?_
    have hw : IpcObjWA N E Rp (wa q K) := Or.inl ⟨q, hq, by omega, by omega⟩
    rintro (h | h | h | h)
    · obtain ⟨r, hr, e⟩ := h
      have := hP.nr q hq r hr
      rcases e with e | e
      · have : (wa q K).val = r.val + 16 := by rw [e, (replyNextPlaceA (Z := Z) hP.e hr).2]
        omega
      · have : (wa q K).val = r.val + 8 := by rw [e, (replyPrevPlaceA (Z := Z) hP.e hr).2]
        omega
    · have : (wa q K).val = p.val := by rw [h, Endp.rTcbA_val]
      have := hP.nr q hq p hp
      omega
    · have := hP.n.disj q hq t ht
      have : (wa q K).val = t.val + 3328 := by rw [h, Endp.val_st (hP.e.tcb t ht)]
      omega
    · exact J.ipc_offMA hw h
  have stOff : ∀ u ∈ Z.T, u ≠ t → L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
    intro u hu ne
    have hua := hP.e.tcb u hu
    have vu := Endp.val_st hua
    refine w.mem_eq (Endp.a_st hua).1 ?_
    have huH : H u = some .tcb := by
      have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
      exact this
    have offI : ¬ IpcObjWA N E Rp (Fl4ProofsA64.P1.stA u) :=
      J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩
    rintro (h | h | h | h)
    · obtain ⟨q, hq, e⟩ := h
      refine offI (Or.inr (Or.inr ⟨q, hq, ?_⟩))
      rcases e with e | e
      · rw [e, (replyNextPlaceA (Z := Z) hP.e hq).2]; omega
      · rw [e, (replyPrevPlaceA (Z := Z) hP.e hq).2]; omega
    · refine offI (Or.inr (Or.inr ⟨p, hp, ?_⟩))
      rw [h, Endp.rTcbA_val]; omega
    · have h' := congrArg (fun w : U64 => w.val) h
      simp only [vu, Endp.val_st (hP.e.tcb t ht)] at h'
      have := Endp.tcb_disj hP.e ht hu ne
      omega
    · have e3328 : Fl4ProofsA64.P1.stA u = wa u 3328#u64 := by
        apply UScalar.eq_of_val_eq
        have hfit := (J.sr.core.tcbs u hu).fits
        have : (wa u 3328#u64).val = u.val + 3328 := by
          rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
        rw [vu, this]
      rw [e3328] at h
      exact J.tcbWord_offMA hu (K := 3328#u64) (by simp) (by simp) h
  refine ⟨fun q hq => ?_, fun u hu => ?_⟩
  · obtain ⟨x, hx, hr⟩ := J.ntfn.ntfn q hq
    refine ⟨x, K.2.1 _ _ hx (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e),
      hr.frame ?_ fun y hy hm => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Notif.epHeadA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.epTSA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nBadgeA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nBoundA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nScA_eq]; exact nw q hq _ (by simp) (by simp)
    · obtain ⟨hyT, h6, -⟩ := hr.obj.blocked hm
      have ne : y ≠ t := by
        intro e
        rw [e] at h6
        change (L.mem s (Fl4ProofsA64.P1.stA t)).val = 6 at h6
        omega
      refine ⟨stOff y hyT ne, ?_, ⟨?_, ?_⟩⟩
      · rw [Notif.tBlockA_eq]; exact tk y hyT _ (by simp) (by simp) (by simp)
      · rw [Notif.prevEp_eq]; exact tk y hyT _ (by simp) (by simp) (by simp)
      · rw [Notif.nextEp_eq]; exact tk y hyT _ (by simp) (by simp) (by simp)
  · obtain ⟨x, hx, hr⟩ := J.ntfn.tcb u hu
    obtain ⟨x', hx', he⟩ := E'.tcb u hu
    obtain ⟨y, stt, sc, hy, ey⟩ := K.2.2 _ _ hx
    rw [hx'] at hy
    cases hy
    refine ⟨x', hx', ?_⟩
    have badge : L.mem s' (badgeRegA u) = L.mem s (badgeRegA u) := by
      rw [badgeRegA_eq]; exact tk u hu 256#u64 (by simp) (by simp) (by simp)
    refine ⟨he.st, fun nn hn => ?_, ?_, ?_⟩
    · by_cases e : u = t
      · subst e
        obtain ⟨z, hz, hi⟩ := Ki
        rw [hx'] at hz
        cases hz
        rw [hi] at hn
        cases hn
      · obtain ⟨z, hz, es⟩ := Kt _ _ (fun h => e (specPtr_inj h)) hx
        rw [hx'] at hz
        cases hz
        rw [Notif.tBlockA_eq, tk u hu _ (by simp) (by simp) (by simp), ← Notif.tBlockA_eq]
        exact hr.blk nn (es ▸ hn)
    · rw [badge, hr.badge, ey]; rfl
    · rw [Notif.prioA_eq', tk u hu _ (by simp) (by simp) (by simp), ← Notif.prioA_eq', hr.prio, ey]

/-- **`BlkOK` after the Reply finaliser, `reply_remove` arm** (A64 P1's `fin_reply.blk`). -/
theorem JStage3TA.replyRemove_blkA {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hH : H p = some .reply) :
    objects.finalise_cap_object st ar s a (.Reply p false) true ⦃ r =>
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have hp : p ∈ H.replies := hH
  refine WP.spec_mono (Fl4ProofsA64.P1.K7.fin_reply.blk hA s a p false true J.blkA hp (J.tcbs ▸ J.runVcpu)) ?_
  intro r h
  exact h.2.1

set_option maxHeartbeats 2000000 in
/-- **The record across the final Reply finaliser, `reply_remove` arm** (module docstring). -/
theorem JStage3TA.replyRemove_recA {ar : machine.Arch A} {ipa : U64} (hA : P0.ArchTotal ar)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
    {p : U64} (hH : H p = some .reply) (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64)
    (hrply : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_REPLY)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1) :
    ipc.reply_remove st ar s a p (L.mem s (Endp.rTcbA p)) ⦃ r =>
      r.2 = a ∧ ∃ σ' Q R stack',
        replyRemove (Z := Unit) (specPtr (L.mem s (Endp.rTcbA p))) (specPtr p) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.1 a σ' m ∧
        OSKeep st OS s r.1 ∧ L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        L.mem r.1 (Endp.rTcbA p) = 0#u64 ∧ (∀ c ∈ Z.C, p ∉ stack' c) ∧
        Std6KeepA st Z H OS Bf s σ r.1 σ' ⦄ := by
  have blk := J.replyRemove_blkA (ar := ar) hA hH
  have rvi : objects.finalise_cap_object st ar s a (.Reply p false) true ⦃ r => RunVcpuInv st H.tcbs r.2.1 ⦄ :=
    Fl4ProofsA64.P1.fin_reply.rvi hA s a p false true J.blkA (show p ∈ H.replies from hH) (J.tcbs ▸ J.runVcpu)
  obtain ⟨t, et⟩ : ∃ t, L.mem s (Endp.rTcbA p) = t := ⟨_, rfl⟩
  have eprog : objects.finalise_cap_object st ar s a (.Reply p false) true = (do
      let (s1, a1) ← ipc.reply_remove st ar s a p t
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
    have e1 : obj.Reply.tcb st p s = ok t := (eq_of_spec_fd (obj.Reply.tcb.spec (L := L) s p)).trans (congrArg ok et)
    have en : obj.Tcb.is_null t = ok false :=
      (eq_of_spec_fd (obj.Tcb.is_null.spec _)).trans (by rw [← et]; simp [h0])
    have es : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_REPLY :=
      (eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)).trans (congrArg ok (et ▸ hrply))
    simp only [objects.finalise_cap_object, ↓reduceIte, e1, en, es, bind_ok, Bool.false_eq_true]
  rw [eprog] at blk rvi
  rw [et] at h0 hrply ⊢
  have hp : p ∈ Rp := J.ipcHeapCov.reply p hH
  have back := J.blkA.2.2.1.2.1.back p hH (by show L.mem s (Endp.rTcbA p) ≠ 0#u64; rw [et]; exact h0)
  have ht : t ∈ Z.T := by rw [← et]; exact (J.replyCallerA hH (by rw [et]; exact h0)).1
  have hip : L.mem s (tReplyA t) = p := by rw [← et]; exact back.2.2.1
  have hc := J.curCore_lt hCs
  have hP := J.iplaced
  obtain ⟨x, hk, hx⟩ := J.ep.tcb t ht
  have h5 : (L.mem s (Fl4ProofsA64.P1.stA t)).val = 5 := by
    rw [hrply]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
  have h5c : tsCode x.tcbState = 5 := by rw [← hx.st]; exact h5
  obtain ⟨ro, hs⟩ := tsCode_five h5c
  have ero : ro = specPtr p := by rw [← hx.reply ro hs, hip]
  subst ero
  obtain ⟨xr, hkr, hrb⟩ := J.ep.reply p hp
  have hback : xr.replyTcb = some (specPtr t) := by rw [hrb, et, optRef_ne h0]
  have hst : x.tcbState = .blockedOnReply (specPtr p) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr p)) d := Or.inl hs
  have hncl : ¬ inClassRSc x.tcbState x.tcbFault := by
    rw [hs]
    rintro (h | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩)
    · cases h
    · cases h
    · cases h
    · cases h
  have hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz hm
    obtain ⟨z0, hz0, rel⟩ := J.ep.ep e he
    rw [hz] at hz0
    cases hz0
    have h5' : (L.mem s (Fl4ProofsA64.P1.stA t)).val = 5 := h5
    cases z with
    | idleEP => simp [Endpoint.epQueue] at hm
    | sendEP q =>
      obtain ⟨-, xs, -, rfl, -, hq⟩ := rel
      have := (hq t (mem_map_specPtrSc.1 hm)).1
      omega
    | recvEP q =>
      obtain ⟨-, xs, -, rfl, -, hq⟩ := rel
      have := (hq t (mem_map_specPtrSc.1 hm)).1
      omega
  have hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some p → sc ≠ 0#u64 := fun sc hc _ => J.scNZ sc hc
  have hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some p → x.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t p := by
    intro sc hsc hh _
    obtain ⟨rest, hl⟩ : ∃ rest, stack sc = p :: rest := by
      cases ee : stack sc with
      | nil => rw [ee] at hh; cases hh
      | cons d l =>
        rw [ee] at hh
        cases hh
        exact ⟨l, rfl⟩
    obtain ⟨⟨y, k, hy, hL⟩, -⟩ := J.reply.stackRel sc hsc
    have cur : ∀ c < fl4A64Platform.numNodes, c = m.curCore := fun c h =>
      (Nat.lt_one_iff.1 (h1 ▸ h)).trans (Nat.lt_one_iff.1 (h1 ▸ J.curCore_lt hCs)).symm
    refine ⟨notIdleSc_of_repliesA J.sidle cur hy (by rw [hL, hl]; simp), ?_, ?_⟩
    · rw [J.onCore_single hCs h1 ht, J.sr.scCore sc hsc]
      have a1 := J.scCpu sc hsc
      have a2 := hCs _ J.j.1.sch.cpuCs
      exact UScalar.eq_of_val_eq (by omega)
    · by_cases hz : L.mem s (scTcbA sc) = 0#u64
      · exact Or.inl hz
      have hscH : sc ∈ H.scs := J.scs.symm ▸ hsc
      have hX := J.blkA.2.2.1.2.2
      have hf : L.mem s (scTcbA sc) ∈ Z.T := J.tcbs ▸ hX.yt.1 sc hscH hz
      exact Or.inr ⟨_, hf, hX.tsc sc hscH (J.scNZ sc hsc) hz, J.onCore_single hCs h1 hf,
        fun s1 hrun => J.replyStallA hCs h1 hsc hl hf hrun⟩
  have rel := reply_remove_relQA_sub (st := st) (ar := ar) a J.sr J.ipcPlace hP.e J.ep J.reply hp ht
    (J.scCov.reply _) hk hkr hback hst hq hsc0 hlocal hncl
  have fp := reply_remove_footQA (st := st) (ar := ar) a J.sr J.ipcPlace hP.e J.ep J.reply hp ht
    hk hkr hback hst hq (J.scCov.reply _) hsc0 hlocal hncl
  have blk' : ipc.reply_remove st ar s a p t ⦃ r =>
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ := by
    obtain ⟨⟨s1, a1⟩, hr, -⟩ := spec_existsA rel
    rw [hr, bind_ok] at blk
    rw [hr]
    exact (WP.spec_ok _).2 ((WP.spec_ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)).1 blk)
  have rv' : ipc.reply_remove st ar s a p t ⦃ r => RunVcpuInv st H.tcbs r.1 ⦄ := by
    obtain ⟨⟨s1, a1⟩, hr, -⟩ := spec_existsA rel
    rw [hr, bind_ok] at rvi
    rw [hr]
    exact (WP.spec_ok _).2 ((WP.spec_ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)).1 rvi)
  refine WP.spec_mono (WP.spec_and (WP.spec_and blk' rv') (WP.spec_and rel fp)) ?_
  rintro ⟨s', a'⟩ ⟨⟨bk, rv⟩, ⟨ha, σ1, stack', hsp1, SR', E', S', iso, hsub⟩, wF, σ', hsp, K⟩
  dsimp only at bk rv ha E' S' iso wF ⊢
  have e2 : σ1 = σ' := by
    have := hsp1.symm.trans hsp
    simpa using congrArg Prod.fst this
  subst e2
  have hm : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr p) σ).1 := by
    rw [hsp]; exact Set.mem_singleton _
  have F : SchedFrameA σ σ1 :=
    (SPresInst.pres : SPresA (replyRemove (Z := Unit) (specPtr t) (specPtr p))) σ ((), σ1) hm
  obtain ⟨inv, scK, Kt, Ki, Kr, nsw⟩ := replyRemove_stepA (m := m) (n := n) ⟨J.sinv, J.sidle, J.sact⟩ hk hst hm
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    wF.mono fun _ h => J.remW_stepNA hp ht h
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 =>
    wF.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2) (J.tcbWord_offRemA hp ht hu h1 h3)
  have TK : ∀ q y, σ.kheap q = some (.tcb y) → ∃ y2, σ1.kheap q = some (.tcb y2) ∧
      y2.tcbIpcframe = y.tcbIpcframe ∧ y2.tcbIpcBuffer = y.tcbIpcBuffer ∧ y2.tcbFault = y.tcbFault ∧
      y2.tcbMcpriority = y.tcbMcpriority ∧ y2.tcbYieldTo = y.tcbYieldTo ∧ y2.tcbFlags = y.tcbFlags := fun q y h => by
    obtain ⟨y2, stt, sc, hy, ey⟩ := K.2.2 _ _ h
    exact ⟨y2, hy, by rw [ey], by rw [ey], by rw [ey], by rw [ey], by rw [ey], by rw [ey]⟩
  obtain ⟨Q', R', H3⟩ := SR'
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q' R' := by
    obtain ⟨Q0, R0, h0'⟩ := bk.1
    exact SchedQueuesInv.reQA h0' (by rw [J.tcbs]; exact H3.core)
  have kb : L.ksb s' = L.ksb s := w.1
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0' := J.poolOff i
    rw [vspace.asid_table.eq] at h0' ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e0 : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e0]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0' hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have ntfn := J.ntfn_remFrA hp ht h5 wF K Kt Ki E'
  have mcp : McpRelA Z.T m (L.mem s') σ1 := fun u hu => by
    obtain ⟨y, hy, e0, hf⟩ := J.mcp u hu
    obtain ⟨y2, h2, -, -, -, mc, -, mf⟩ := TK _ _ hy
    refine ⟨y2, h2, ?_, fun g => (hf g).keep (tw u hu 3456#u64 (by simp) (by simp) (by simp)) mf⟩
    rw [mc]
    rw [show mcpA u = wa u 3440#u64 from rfl] at e0 ⊢
    rw [tw u hu 3440#u64 (by simp) (by simp) (by simp)]
    exact e0
  have yw : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) := fun u hu => by
    rw [show yieldA u = wa u 3472#u64 from rfl]
    exact tw u hu 3472#u64 (by simp) (by simp) (by simp)
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ1 := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k hy q hq' => ?_⟩
    · obtain ⟨y, hy, e0⟩ := J.yieldRel.tcb u hu
      obtain ⟨y2, h2, -, -, -, -, yt, -⟩ := TK _ _ hy
      exact ⟨y2, h2, by rw [yt, yw u hu]; exact e0⟩
    · rw [yw u hu] at h ⊢
      obtain ⟨hcc, y, k, hy, e0⟩ := J.yieldRel.toSc u hu h
      obtain ⟨y', hy', ey⟩ := scK _ _ _ hy
      exact ⟨hcc, y', k, hy', ey.trans e0⟩
    · obtain ⟨y0, hy0⟩ := F.2.1 _ _ _ hy
      obtain ⟨y', hy', ey⟩ := scK _ _ _ hy0
      rw [hy] at hy'
      cases hy'
      obtain ⟨u, hu, e1, e3⟩ := J.yieldRel.frm c hcc y0 k hy0 q (ey ▸ hq')
      exact ⟨u, hu, e1, by rw [yw u hu]; exact e3⟩
  have buf : BufCover st Z.T Bf s' σ1 :=
    J.bufCover_wA wF (fun u hu K hK => J.tcbWord_offRemA hp ht hu (by omega) (by omega))
      (fun q y h => by
        obtain ⟨y2, hy, b, c, -⟩ := TK q y h
        exact ⟨y2, hy, b, c⟩)
  have bufAl : UtBufAlA Z.T σ1 := fun u hu y hy => by
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
    obtain ⟨y', hy', -, e0, -⟩ := TK _ _ hx0
    rw [hy] at hy'; cases hy'
    rw [e0]; exact J.bufAl u hu x0 hx0
  have idle : IdleNoFaultA m σ1 := fun c hc' => by
    obtain ⟨x0, hx0, hf⟩ := J.idleNoFault c hc'
    obtain ⟨y, hy, -, -, g, -⟩ := TK _ _ hx0
    exact ⟨y, hy, g.trans hf⟩
  have scCov : ScCovA Z.C m σ1 := fun q y k h => by
    obtain ⟨y', hy⟩ := F.2.1 q y k h
    exact J.scCov q y' k hy
  have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stack' sc, RBlk st s' q := by
    refine J.vr_specA bk hsub (fun sc hsc q hq c hcT ec x o hx hs => ?_) E'
      (fun c hc => tw c hc 3360#u64 (by simp) (by simp) (by simp))
    have ne : c ≠ t := by
      intro e
      have mR : q ∈ Rp := (J.reply.stackRel sc hsc).2.1 q (hsub sc q hq)
      have old := J.vr sc hsc q (hsub sc q hq)
      have bk0 := J.blkA.2.2.1.2.1.back q (J.utIpc.reply q mR) old.tcb
      have eq0 : L.mem s (Fl4ProofsA64.P1.replyA c) = q := by rw [ec]; exact bk0.2.2.1
      have eq1 : L.mem s (tReplyA t) = q := by
        rw [← e, ← eq0]
        unfold Fl4ProofsA64.P1.replyA tReplyA; rfl
      rw [hip] at eq1
      exact iso.1 sc hsc (eq1 ▸ hq)
    obtain ⟨y, hy, es⟩ := Kt _ _ (fun h => ne (specPtr_inj h)) hx
    exact ⟨y, hy, es⟩
  have j := J.j57_stepNWA w σ1
  have bq : BlkQueuedA Z.T E N (L.mem s') σ1 := by
    have M : BlkMonoA (specPtr p) σ σ1 := by
      refine ⟨fun u y hy => ?_, fun r y _ hy => ?_, fun r y _ hy => ?_⟩
      · by_cases eu : u = specPtr t
        · obtain ⟨z, hz, hi⟩ := Ki
          exact ⟨z, by rw [eu]; exact hz, Or.inr (hi ▸ noBlk_inactiveA)⟩
        · obtain ⟨z, hz, es⟩ := Kt _ _ eu hy
          exact ⟨z, hz, Or.inl es⟩
      · exact K.2.1 _ _ hy (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
      · exact ⟨y, K.2.1 _ _ hy (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩
    refine J.blkQ.finA M (fun u hu => ?_) (fun u hu => ?_) (fun y hy => ?_) (fun y q hn => ?_)
    · obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
      exact ⟨x0, hx0⟩
    · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp)
    · rw [hkr] at hy; cases hy
    · rw [hkr] at hn; cases hn
  have J' := JStage3TA.of_schedWrSN (blkQ := bq) J (stack' := stack') hsub (Q := Q') (Rl := R') (curOf := Z.curOf)
    (curScOf := Z.curScOf) (s' := s') (a' := a) (σ' := σ1) w F.1 F.2.1 (Sched.qk_of hm) F.2.2 J.j.1.ar (fun _ _ => rfl) bufAl
    (J.ent_stepNWA w bk) sq poolOff H3 scCov E' ntfn S' buf idle mcp yr inv.sinv inv.sidle (J.tcbs ▸ rv) hvr (nsw J.noSwitch)
    inv.sact j.1 j.2
  have hz : L.mem s' (Endp.rTcbA p) = 0#u64 := by
    obtain ⟨xr', hkr', hrb'⟩ := E'.reply p hp
    obtain ⟨z, hz, ez⟩ := Kr
    rw [hz] at hkr'
    cases hkr'
    rw [ez] at hrb'
    by_contra hne
    rw [optRef_ne hne] at hrb'
    cases hrb'
  exact ⟨ha, σ1, Q', R', stack', hsp, ha ▸ J', J.sigW_osKeepA w, kb, w.2.1, F,
    fun u hu => tw u hu 3664#u64 (by simp) (by simp) (by simp), hz, iso.1,
    fun {_} sub h => Std6GA.schedStepA J h sub w (J.sigW_osKeepA w) F⟩

end

end

end Fl4ProofsA64.P3
