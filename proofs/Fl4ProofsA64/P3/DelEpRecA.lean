/-
P3 (AArch64, delete hooks W3): **the record across the final Endpoint finaliser**.

* `JStage3TA.repOKA`: a receiver's reply object points back to it, from A64 P1's `ReplyInv0.recv` in the record's `BXI`.
* `JStage3TA.ntfn_epFr`: the notification relation across `cancel_all_ipc`'s write set.
* `JStage3TA.epFin_recA`: `finalise_cap_object` of a final Endpoint cap refines the spec's `cancel_all_ipc` and
  `JStage3TA` holds again at the new queues (`of_schedWrN`); every `OS` slot word is kept.

Premises: [P] `hCs` / `hmb` / `hmax` / `htu`; [S] `hon` (the waiters of the endpoint being finalised are local to the
current core, at the call state). `H p = some .ep` is the cap's typing, taken as a hypothesis here. New module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.DelEpLoopA
import Fl4ProofsA64.P3.DelBlkKeepA
import Fl4ProofsA64.P3.DelNtfnRecA
import Fl4ProofsA64.P3.DelRvVrA
import Fl4ProofsA64.P3.DelRec6A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

private theorem mapMx_presEA {α β : Type} (f : α → SMonad Unit β) (hf : ∀ x, SPresA (f x)) :
    ∀ l : List α, SPresA (NonDet.mapMx f l)
  | [] => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x) fun _ => mapMx_presEA f hf l

theorem removeAndRestartEp_presA (t e : ObjRef) : SPresA (removeAndRestartEpQueuedThread (Z := Unit) t e) := by
  unfold removeAndRestartEpQueuedThread tcbEpDequeue replyUnlinkTcb restartThreadIfNoFault
  spres

/-- **The spec's endpoint waiter loop is a scheduler step.** -/
theorem cancelAllIpc_presA (p : ObjRef) : SPresA (cancelAllIpc (Z := Unit) p) := by
  unfold cancelAllIpc
  refine PresR.bind SPresInst.pres fun ep => ?_
  split
  · exact PresR.pure _
  · refine PresR.bind (PresR.pure _) fun q => PresR.bind (mapMx_presEA _ (fun t => removeAndRestartEp_presA t p) _)
      fun _ => SPresInst.pres

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **Every receiver's reply object points back to it** (A64 P1's `ReplyInv0.recv`, through `EpStateRel`). -/
theorem JStage3BA.repOKA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) : RepOKA σ (specPtr t) := by
  intro x hx ep r d hs
  have h := J.ep.at_tcb ht hx
  have h3 : (L.mem s (Fl4ProofsA64.P1.stA t)).val = 3 := by rw [h.st, hs]; rfl
  obtain ⟨hr1, hr2⟩ := h.recv ep (some r) d hs
  have h0 : L.mem s (tReplyA t) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hr1; cases hr1
  have hiR := hr2 (by simp)
  have er : r = specPtr (L.mem s (tReplyA t)) := by
    rw [optRef_ne h0] at hr1; exact (Option.some.inj hr1).symm
  have blk := J.blkA
  have R := blk.2.2.1.2.1
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have e1 : L.mem s (Fl4ProofsA64.P1.stA t) = sched.TS_BLOCKED_ON_RECV := by
    apply UScalar.eq_of_val_eq
    show (L.mem s (Fl4ProofsA64.P1.stA t)).val = _
    rw [h3]; unfold sched.TS_BLOCKED_ON_RECV; rfl
  have back := (R.recv t htH e1 h0).2
  obtain ⟨xr, hkr, hb⟩ := J.ep.reply _ hiR
  refine ⟨xr, by rw [er]; exact hkr, ?_⟩
  have t0 : t ≠ 0#u64 := J.sr.place.nz t _ ((J.sr.thT t).2 ht)
  have back' : L.mem s (Endp.rTcbA (L.mem s (tReplyA t))) = t := back
  rw [hb, back', optRef_ne t0]

/-- `JStage3BA.repOKA` at `JStage3TA`. -/
theorem JStage3TA.repOKA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) : RepOKA σ (specPtr t) :=
  J.toBA.repOKA ht

/-- An IPC object's word is not written by the scheduler. -/
theorem JStage3BA.ipc_offMA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {b : U64} (hw : IpcObjWA N E Rp b) : ¬ MWrA (st := st) Z m σ s b := by
  have hks := J.ipc_ksA hw
  obtain ⟨e, len, he, e1, e2⟩ := J.ipc_thA hw
  rintro (h | h | ⟨t, ht, e'⟩)
  · obtain ⟨c, hc, x, k, hx, ha⟩ := h
    have := (J.sr.scp.out c hc x k hx _ ha).1 e _ he
    simp only [ObjKindA.size] at this
    omega
  · unfold SKsA at h
    unfold ksSizeA at hks; omega
  · have htH : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      exact this
    have hfit := (J.sr.core.tcbs t ht).fits
    have k : ∀ K : U64, K.val < 4096 → b = wa t K → False := fun K hK eq => by
      have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp)
        ⟨by rw [eq, hv]; omega, by rw [eq, hv]; simp only [HKind.bits]; omega⟩ hw
    rcases e' with e' | e' | e' | e'
    · rw [scA_eq] at e'; exact k _ (by simp) e'
    · exact k 3480#u64 (by simp) e'
    · exact k 3488#u64 (by simp) e'
    · rw [inqA_eq] at e'; exact k _ (by simp) e'

/-- `JStage3BA.ipc_offMA` at `JStage3TA`. -/
theorem JStage3TA.ipc_offMA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {b : U64} (hw : IpcObjWA N E Rp b) : ¬ MWrA (st := st) Z m σ s b :=
  J.toBA.ipc_offMA hw

/-- A word of the endpoint loop's write set is an IPC object word or a state / `Ep` link word of a TCB. -/
theorem JStage3BA.epSig_casesA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {b : U64} (h : EpSigWA Rp Q p b) :
    IpcObjWA N E Rp b ∨ ∃ u ∈ Z.T, b = wa u 3328#u64 ∨ b = wa u 3496#u64 ∨ b = wa u 3504#u64 := by
  rcases h with h | ⟨r, hr, rfl⟩ | ⟨t, ht, h⟩
  · refine Or.inl (Or.inr (Or.inl ⟨p, hp, ?_⟩))
    unfold EW at h; omega
  · refine Or.inl (Or.inr (Or.inr ⟨r, hr, ?_⟩))
    rw [Endp.rTcbA_val]; omega
  · have htT := hQ ht
    refine Or.inr ⟨t, htT, ?_⟩
    rcases h with rfl | h
    · rw [Fl4ProofsA64.P1.stA_eq]; exact Or.inl rfl
    · have hta := J.iplaced.e.tcb t htT
      have hfit := (J.sr.core.tcbs t htT).fits
      have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      unfold TL at h
      rcases h with h | h
      · refine Or.inr (Or.inl (UScalar.eq_of_val_eq ?_))
        rw [h, hv _ (by simp)]; simp
      · refine Or.inr (Or.inr (UScalar.eq_of_val_eq ?_))
        rw [h, hv _ (by simp)]; simp

/-- `JStage3BA.epSig_casesA` at `JStage3TA`. -/
theorem JStage3TA.epSig_casesA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {b : U64} (h : EpSigWA Rp Q p b) :
    IpcObjWA N E Rp b ∨ ∃ u ∈ Z.T, b = wa u 3328#u64 ∨ b = wa u 3496#u64 ∨ b = wa u 3504#u64 :=
  J.toBA.epSig_casesA hp hQ h

/-- The endpoint loop's write set is a scheduler / IPC-object write set. -/
theorem JStage3BA.epW_stepNA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {b : U64}
    (h : EpSigWA Rp Q p b ∨ MWrA (st := st) Z m σ s b) : SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with h | h
  swap
  · exact Or.inl (Or.inl h)
  rcases J.epSig_casesA hp hQ h with h | ⟨u, hu, e⟩
  · exact Or.inr h
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := fun K hK => by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3664 → K.val ≠ 3672 → TcbStepWA Z.T (wa u K) := by
    intro K k1 k2 k3 k4
    have e1 := hv K k2
    refine ⟨u, hu, by omega, by omega, fun h => k3 ?_, fun h => k4 ?_⟩
    · have := congrArg (fun w : U64 => w.val) h
      simp only [e1, hv 3664#u64 (by simp)] at this
      simpa using this
    · unfold runVcpuA at h
      have := congrArg (fun w : U64 => w.val) h
      simp only [e1, hv 3672#u64 (by simp)] at this
      simpa using this
  refine Or.inl (Or.inr ?_)
  rcases e with rfl | rfl | rfl
  · exact key _ (by simp) (by simp) (by simp) (by simp)
  · exact key _ (by simp) (by simp) (by simp) (by simp)
  · exact key _ (by simp) (by simp) (by simp) (by simp)

/-- `JStage3BA.epW_stepNA` at `JStage3TA`. -/
theorem JStage3TA.epW_stepNA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {b : U64}
    (h : EpSigWA Rp Q p b ∨ MWrA (st := st) Z m σ s b) : SchedStepNWA (st := st) N E Rp Z m σ s b :=
  J.toBA.epW_stepNA hp hQ h

/-- A TCB word at an offset the endpoint finaliser does not write. -/
theorem JStage3BA.tcbWord_offEpA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h7 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
      K.val ≠ 3592) :
    ¬ (EpSigWA Rp Q p (wa t K) ∨ MWrA (st := st) Z m σ s (wa t K)) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have htH : H t = some .tcb := by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  rintro (h | h)
  swap
  · exact J.tcbWord_offMA ht hK ⟨h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2.1, h7.2.2.2.2.2.2⟩ h
  rcases J.epSig_casesA hp hQ h with h | ⟨u, hu, e⟩
  · exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩ h
  have hfu := (J.sr.core.tcbs u hu).fits
  have other : ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa t K ≠ wa u K' := by
    intro K' k1 k2 h
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, hv'] at h'
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT t).2 ht) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  rcases e with e | e | e
  · exact other _ (by simp) (by simpa using h7.1) e
  · exact other _ (by simp) (by simpa using h7.2.1) e
  · exact other _ (by simp) (by simpa using h7.2.2.1) e

/-- `JStage3BA.tcbWord_offEpA` at `JStage3TA`. -/
theorem JStage3TA.tcbWord_offEpA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h7 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
      K.val ≠ 3592) :
    ¬ (EpSigWA Rp Q p (wa t K) ∨ MWrA (st := st) Z m σ s (wa t K)) :=
  J.toBA.tcbWord_offEpA hp hQ ht hK h7

/-- A reply object's link words are not written by the endpoint finaliser. -/
theorem JStage3BA.reply_offEpA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {r b : U64} (hr : r ∈ Rp)
    (lo : r.val + 8 ≤ b.val) (hi : b.val < r.val + 32) :
    ¬ (EpSigWA Rp Q p b ∨ MWrA (st := st) Z m σ s b) := by
  have hrH : H r = some .reply := J.utIpc.reply r hr
  have hpH : H p = some .ep := J.utIpc.ep p hp
  have ne : p ≠ r := fun e => by rw [e, hrH] at hpH; cases hpH
  have dj := J.ent.heap.disj p _ r _ hpH hrH ne
  simp only [HKind.bits] at dj
  have hw : IpcObjWA N E Rp b := Or.inr (Or.inr ⟨r, hr, by omega, hi⟩)
  rintro (h | h)
  swap
  · exact J.ipc_offMA hw h
  rcases h with h | ⟨r', hr', e⟩ | ⟨u, hu, h⟩
  · unfold EW at h
    have := J.iplaced.e.er p hp r hr
    omega
  · have : b.val = r'.val := by rw [e, Endp.rTcbA_val]
    by_cases er : r' = r
    · subst er; omega
    · have hr'H : H r' = some .reply := J.utIpc.reply r' hr'
      have := J.ent.heap.disj r' _ r _ hr'H hrH er
      simp only [HKind.bits] at this
      omega
  · have huT := hQ hu
    have huH : H u = some .tcb := by
      have : u ∈ H.tcbs := by rw [J.tcbs]; exact huT
      exact this
    have hta := J.iplaced.e.tcb u huT
    refine J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp) ?_ hw
    unfold InObj
    simp only [HKind.bits]
    rcases h with rfl | h
    · rw [Endp.val_st hta]; omega
    · unfold TL at h; omega

/-- `JStage3BA.reply_offEpA` at `JStage3TA`. -/
theorem JStage3TA.reply_offEpA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {r b : U64} (hr : r ∈ Rp)
    (lo : r.val + 8 ≤ b.val) (hi : b.val < r.val + 32) :
    ¬ (EpSigWA Rp Q p b ∨ MWrA (st := st) Z m σ s b) :=
  J.toBA.reply_offEpA hp hQ hr lo hi

/-- **The notification relation across the endpoint loop**: the notification words are not written; a waiter's block
word is the endpoint, so no notification waiter is in `Q`; the new state words are read off `EpStateRel`. -/
theorem JStage3TA.ntfn_epFr
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ E) {Q : Set U64} (hQ : ∀ q ∈ Q, q ∈ Z.T ∧ L.mem s (Notif.tBlockA q) = p)
    (w : WritesIn st s s' (fun b => EpSigWA Rp Q p b ∨ MWrA (st := st) Z m σ s b))
    (K : EpSpecKeepA σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') :
    NtfnStateRel N Z.T (L.mem s') σ' := by
  have hP := J.iplaced
  have hQT : Q ⊆ Z.T := fun q h => (hQ q h).1
  have tk : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h1 h2 h3 =>
    w.mem_eq (field_aligned (J.sr.core.tcbs t ht) h1 h2) (J.tcbWord_offEpA hp hQT ht h1 h3)
  have nw : ∀ q ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 → L.mem s' (wa q K) = L.mem s (wa q K) := by
    intro q hq K h1 h2
    have hna := hP.n.ntfn q hq
    have hv : (wa q K).val = q.val + K.val := Notif.nfield_val hna (by omega)
    refine w.mem_eq (Notif.nfield_aligned hna (by omega) h2) ?_
    have hw : IpcObjWA N E Rp (wa q K) := Or.inl ⟨q, hq, by omega, by omega⟩
    rintro (h | h)
    swap
    · exact J.ipc_offMA hw h
    rcases h with h | ⟨r, hr, e⟩ | ⟨u, hu, h⟩
    · unfold EW at h
      have := hP.ne q hq p hp
      omega
    · have : (wa q K).val = r.val := by rw [e, Endp.rTcbA_val]
      have := hP.nr q hq r hr
      omega
    · have huT := hQT hu
      have hta := hP.e.tcb u huT
      have := hP.n.disj q hq u huT
      rcases h with h | h
      · have : (wa q K).val = u.val + 3328 := by rw [h, Endp.val_st hta]
        omega
      · unfold TL at h; omega
  refine ⟨fun q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx, hr⟩ := J.ntfn.ntfn q hq
    have n40 : ∀ K : U64, K.val < 40 → K.val % 8 = 0 → L.mem s' (wa q K) = L.mem s (wa q K) := nw q hq
    refine ⟨x, K.ntfn hx, hr.frame ?_ fun y hy hm => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Notif.epHeadA_eq]; exact n40 _ (by simp) (by simp)
      · rw [Notif.epTSA_eq]; exact n40 _ (by simp) (by simp)
      · rw [Notif.nBadgeA_eq]; exact n40 _ (by simp) (by simp)
      · rw [Notif.nBoundA_eq]; exact n40 _ (by simp) (by simp)
      · rw [Notif.nScA_eq]; exact n40 _ (by simp) (by simp)
    · obtain ⟨hyT, -, hyb⟩ := hr.obj.blocked hm
      have yQ : y ∉ Q := fun h => by
        have e : q = p := hyb.symm.trans (hQ y h).2
        have h1 := hP.ne q hq p hp
        rw [e] at h1; omega
      have hta := hP.e.tcb y hyT
      have offY : ∀ b : U64, Aligned b → y.val ≤ b.val → b.val < y.val + 4096 →
          (b = Fl4ProofsA64.P1.stA y ∨ b = nextA .Ep y ∨ b = prevA .Ep y) → L.mem s' b = L.mem s b := by
        intro b hb lo hi eb
        have htH : H y = some .tcb := by
          have : y ∈ H.tcbs := by rw [J.tcbs]; exact hyT
          exact this
        have offI : ¬ IpcObjWA N E Rp b :=
          J.ipc_off_hobjA (v := y) (kv := .tcb) htH (by simp) ⟨lo, by simp only [HKind.bits]; omega⟩
        have offU : ∀ u ∈ Q, ¬ (b = Fl4ProofsA64.P1.stA u ∨ TL u b) := by
          intro u hu h
          have huT := hQT hu
          have ne : u ≠ y := fun e => yQ (e ▸ hu)
          have := Endp.tcb_disj hP.e hyT huT ne
          have hua := hP.e.tcb u huT
          rcases h with h | h
          · have : b.val = u.val + 3328 := by rw [h, Endp.val_st hua]
            omega
          · unfold TL at h; omega
        refine w.mem_eq hb ?_
        rintro (h | h)
        · rcases h with h | ⟨r, hr, e⟩ | ⟨u, hu, h⟩
          · refine offI (Or.inr (Or.inl ⟨p, hp, ?_⟩)); unfold EW at h; omega
          · refine offI (Or.inr (Or.inr ⟨r, hr, ?_⟩)); rw [e, Endp.rTcbA_val]; omega
          · exact offU u hu h
        · have hfy := (J.sr.core.tcbs y hyT).fits
          have ex : ∃ K : U64, K.val < 4096 ∧ b = wa y K ∧
              (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) := by
            rcases eb with e | e | e
            · exact ⟨3328#u64, by simp, by rw [e, Fl4ProofsA64.P1.stA_eq], by simp⟩
            · exact ⟨3496#u64, by simp, e, by simp⟩
            · exact ⟨3504#u64, by simp, e, by simp⟩
          obtain ⟨K, k1, rfl, k2⟩ := ex
          exact J.tcbWord_offMA hyT k1 k2 h
      have a1 := Endp.a_st hta
      have n1 := Endp.a_next hta
      have p1 := Endp.a_prev hta
      refine ⟨offY _ a1.1 ?_ ?_ (Or.inl rfl), ?_, ⟨offY _ p1.1 ?_ ?_ (Or.inr (Or.inr rfl)),
        offY _ n1.1 ?_ ?_ (Or.inr (Or.inl rfl))⟩⟩
      · rw [Endp.val_st hta]; omega
      · rw [Endp.val_st hta]; omega
      · rw [Notif.tBlockA_eq]; exact tk y hyT _ (by simp) (by simp) (by simp)
      · rw [Endp.val_prev hta]; omega
      · rw [Endp.val_prev hta]; omega
      · rw [Endp.val_next hta]; omega
      · rw [Endp.val_next hta]; omega
  · obtain ⟨x, hx, hr⟩ := J.ntfn.tcb t ht
    obtain ⟨y, hy, k⟩ := K.tcb hx
    refine ⟨y, hy, ?_, fun q hq => ?_, ?_, ?_⟩
    · exact (E'.at_tcb ht hy).st
    · have e : y.tcbState = x.tcbState := by
        rcases k.st with e | ⟨-, e⟩
        · exact e
        · rcases e with e | e <;> (rw [e] at hq; cases hq)
      rw [Notif.tBlockA_eq, tk t ht _ (by simp) (by simp) (by simp), ← Notif.tBlockA_eq]
      exact hr.blk q (e ▸ hq)
    · rw [Notif.badgeRegA_eq, tk t ht _ (by simp) (by simp) (by simp), ← Notif.badgeRegA_eq]
      unfold Notif.badgeOf
      rw [k.arch]; exact hr.badge
    · rw [Notif.prioA_eq', tk t ht _ (by simp) (by simp) (by simp), ← Notif.prioA_eq', k.prio]
      exact hr.prio

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 1000000 in
/-- **The record across the final Endpoint finaliser** (module docstring). -/
theorem JStage3TA.epFin_recA {ar : machine.Arch A} {ipa : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
    {p b0 : U64} {b1 b2 b3 b4 : Bool} (hH : H p = some .ep)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hon : ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ Z.T,
      specPtr t ∈ z.epQueue → L.mem s (affA t) = L.cpu s) :
    objects.finalise_cap_object st ar s a (.Endpoint p b0 b1 b2 b3 b4) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ' Q R,
        ((), σ') ∈ (cancelAllIpc (Z := Unit) (specPtr p) σ).1 ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.2.1 a σ' m ∧
        OSKeep st OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.cpu r.2.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.2.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        Std6KeepA st Z H OS Bf s σ r.2.1 σ' ⦄ := by
  have hp : p ∈ E := J.ipcHeapCov.ep p hH
  have hc := J.curCore_lt hCs
  have hP := J.iplaced
  have blk : objects.finalise_cap_object st ar s a (.Endpoint p b0 b1 b2 b3 b4) true ⦃ r =>
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ :=
    WP.spec_mono (Fl4ProofsA64.P1.fin_endpoint.blk s a p b0 b1 b2 b3 b4 true J.blkA hH) fun _ h => h.2.2.1
  have rvi := Fl4ProofsA64.P1.fin_endpoint.rvi (ar := ar) s a p b0 b1 b2 b3 b4 true J.blkA hH (J.tcbs ▸ J.runVcpu)
  refine WP.spec_mono (WP.spec_and (WP.spec_and blk rvi) (?main : objects.finalise_cap_object st ar s a (.Endpoint p b0 b1 b2 b3 b4) true
    ⦃ r => r.1 = (.Null, .Null) ∧ r.2.2 = a ∧
      (BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 →
        RunVcpuInv st H.tcbs r.2.1 → ∃ σ' Q R,
        ((), σ') ∈ (cancelAllIpc (Z := Unit) (specPtr p) σ).1 ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.2.1 a σ' m ∧
        OSKeep st OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.cpu r.2.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.2.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        Std6KeepA st Z H OS Bf s σ r.2.1 σ') ⦄)) ?_
  case main =>
    simp only [objects.finalise_cap_object, ↓reduceIte]
    let Q : Set U64 := {q | q ∈ Z.T ∧ L.mem s (Notif.tBlockA q) = p}
    have hQ : Q ⊆ Z.T := fun _ h => h.1
    have hrep : ∀ y, σ.kheap (specPtr p) = some (.endpoint y) → ∀ t ∈ y.epQueue, RepOKA σ t := by
      intro y hy t ht
      obtain ⟨xs, -, hxs, -⟩ := (J.ep.at_ep hp hy).queue
      rw [hxs, List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      have hm : specPtr u ∈ y.epQueue := by rw [hxs]; exact List.mem_map_of_mem hu
      exact J.repOKA ((J.ep.at_ep hp hy).blocked hm).1
    have hQs : ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ Z.T, specPtr t ∈ z.epQueue → t ∈ Q :=
      fun z hz t ht hm => ⟨ht, ((J.ep.at_ep hp hz).blocked hm).2⟩
    refine WP.spec_bind (cancel_all_relF (J.schedOpsEA (ar := ar) hc hmb hmax htu) J.schedFootEA hP.e s σ J.ep
      J.ipcSchedA hp hrep hon hQs) ?_
    rintro s' ⟨-, σ', h', E', SR', K⟩
    refine (WP.spec_ok _).2 ⟨rfl, rfl, fun blk' rv' => ?_⟩
    have F : SchedFrameA σ σ' := cancelAllIpc_presA (specPtr p) σ ((), σ') h'
    have TK : TcbFinKeepA σ σ' := fun q x h => by
      obtain ⟨y, hy, k⟩ := K.keep.tcb h
      exact ⟨y, hy, k.fault, k.frame, k.buf⟩
    have wE : WritesIn st s s' (fun b => EpSigWA Rp Q p b ∨ MWrA (st := st) Z m σ s b) := K.fp
    have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := wE.mono fun _ h => J.epW_stepNA hp hQ h
    have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
          K.val ≠ 3592) → L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h1 h2 h3 =>
      wE.mem_eq (field_aligned (J.sr.core.tcbs t ht) h1 h2) (J.tcbWord_offEpA hp hQ ht h1 h3)
    obtain ⟨Q', R', H3⟩ := SR'
    have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q' R' := by
      obtain ⟨Q0, R0, h0⟩ := blk'.1
      exact SchedQueuesInv.reQA h0 (by rw [J.tcbs]; exact H3.core)
    have kb : L.ksb s' = L.ksb s := w.1
    have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
      have h0 := J.poolOff i
      rw [vspace.asid_table.eq] at h0 ⊢
      have v := AtOff.v i
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
        rw [kb]
        refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
        have h32 := J.j.1.ksbAl
        show (wa (L.ksb s) (AtOff i)).val % 8 = 0
        omega
      rw [e]
      refine (WP.spec_ok _).2 fun hne asid => ?_
      have q := (WP.spec_ok _).1 h0 hne asid
      exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
    have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := J.ntfn_epFr hp (fun q h => h) wE K.keep E'
    have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
      refine J.reply.epFr K.keep fun r hr => ?_
      obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
      have one : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
        intro o o0 o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine wE.mem_eq ?_ (J.reply_offEpA hp hQ hr (by omega) (by omega))
        show (wa r o).val % 8 = 0
        omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega) (by omega), one _ (by omega) (by omega) (by omega)⟩
    have mcp : McpRelA Z.T m (L.mem s') σ' :=
      J.mcp.epFr K.keep fun t ht => ⟨tw t ht 3440#u64 (by simp) (by simp) (by simp),
        tw t ht 3456#u64 (by simp) (by simp) (by simp)⟩
    have yr : YieldRelA Z.T Z.C m (L.mem s') σ' :=
      J.yieldRel.epFr K.keep fun t ht => tw t ht 3472#u64 (by simp) (by simp) (by simp)
    have buf : BufCover st Z.T Bf s' σ' :=
      J.bufCover_wA wE (fun t ht K hK => J.tcbWord_offEpA hp hQ ht (by omega) (by omega))
        (fun q x h => by
          obtain ⟨y, hy, -, b, c⟩ := TK q x h
          exact ⟨y, hy, b, c⟩)
    have bufAl : UtBufAlA Z.T σ' := fun t ht y hy => by
      obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
      obtain ⟨y', hy', -, -, e⟩ := TK _ _ hx
      rw [hy] at hy'; cases hy'
      rw [e]; exact J.bufAl t ht x hx
    have idle : IdleNoFaultA m σ' := fun c hc' => by
      obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc'
      obtain ⟨y, hy, e, -⟩ := TK _ _ hx
      exact ⟨y, hy, e.trans hf⟩
    have scCov : ScCovA Z.C m σ' := fun q x k h => by
      obtain ⟨y, hy⟩ := F.2.1 q x k h
      exact J.scCov q y k hy
    have inv := K.inv m n ⟨J.sinv, J.sidle, J.sact⟩
    have j := J.j57_stepNWA w σ'
    have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stack sc, RBlk st s' q := by
      refine J.vr_specA blk' (fun _ _ h => h) (fun sc _ q _ c _ _ x o hx hs => ?_) E'
        (fun c hc => tw c hc 3360#u64 (by simp) (by simp) (by simp))
      obtain ⟨y, hy, k⟩ := K.keep.tcb hx
      refine ⟨y, hy, ?_⟩
      rcases k.st with e | ⟨⟨-, nr⟩, -⟩
      · exact e
      · exact absurd hs (nr o)
    have bq : BlkQueuedA Z.T E N (L.mem s') σ' := by
      obtain ⟨y, hy, -⟩ := J.ep.ep p hp
      obtain ⟨M, d⟩ := cancelAllIpc_blkA hy h'
      refine J.blkQ.finA M (fun t ht => ?_) (fun t ht => ?_) (fun y' hy' r hr => ?_) (fun y' q hn => ?_)
      · obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
        exact ⟨x, hx⟩
      · rw [Notif.tBlockA_eq]; exact tw t ht 3336#u64 (by simp) (by simp) (by simp)
      · rw [hy] at hy'; cases hy'; exact Or.inl (d r hr)
      · rw [hy] at hn; cases hn
    have J' := JStage3TA.of_schedWrN (blkQ := bq) J (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s')
      (a' := a) (σ' := σ') w F.1 F.2.1 (Sched.qk_of h') F.2.2 J.j.1.ar (fun _ _ => rfl) bufAl (J.ent_stepNWA w blk') sq poolOff H3
      scCov E' ntfn reply buf idle mcp yr inv.sinv inv.sidle (J.tcbs ▸ rv') hvr
      (cancelAllIpc_noSwA (specPtr p) J.noSwitch h') inv.sact j.1 j.2
    exact ⟨σ', Q', R', h', J', J.sigW_osKeepA w, kb, w.2.1,
      F, fun t ht => tw t ht 3664#u64 (by simp) (by simp) (by simp),
      fun {_} sub h => Std6GA.schedStepA J h sub w (J.sigW_osKeepA w) F⟩
  · rintro r ⟨⟨b, rv⟩, h1, h2, h3⟩
    exact ⟨h1, h2, h3 b rv⟩

end

end

end Fl4ProofsA64.P3
