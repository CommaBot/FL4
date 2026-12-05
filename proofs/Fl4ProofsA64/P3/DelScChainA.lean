/-
P3 (AArch64, delete hooks W4, SC finaliser): **the final SC cap's finalisation at the record, scheduler level**:
`finalise_cap_object` of a final SC cap refines the spec's five steps (`sched_context_unbind_all_tcbs`, `_ntfn`,
`_reply`, `_yield_from`, `_set_inactive`), `SchedSRA` and `SInvXA ∧ SIdleA ∧ SActA` hold after, and no switch is
pending. `ScFinEndA` gives the end state's write set, memory values and spec objects; the rebuild of `JStage3TA`
from it is `DelScRecA`.

Hypotheses at the cap: `hp` (a related SC), `hni` (not the current core's idle SC, the record's `ciSc`).
Premises: [P] `hA`, `hCs`, `hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.DelScSpecA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.DelNtfnHookA
import Fl4ProofsA64.P3.DelEpRecA
import Fl4ProofsA64.P3.ScYieldFrameA
import Fl4ProofsA64.P3.NtfnJoinA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3PreemptTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

theorem scBindAssocA {α β γ : Type} (r : Result α) (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind r f) g = Std.bind r (fun x => Std.bind (f x) g) := by
  cases r with
  | ret x => simp only [bind_ok]
  | vis i k => simp only [bind_vis]; congr 1; funext y; cases i; exact PEmpty.elim y
  | div => simp only [bind_div]

/-- The three unbinding calls as one step before a continuation. -/
theorem scUnb3_assocA {S A β : Type} (m1 : Result (S × A)) (g h : S → Result S) (f : S → A → Result β) :
    Std.bind m1 (fun p => Std.bind (g p.1) fun s2 => Std.bind (h s2) fun s3 => f s3 p.2) =
      Std.bind (Std.bind m1 fun p => Std.bind (g p.1) fun s2 => Std.bind (h s2) fun s3 => ok (s3, p.2))
        (fun r => f r.1 r.2) := by
  refine Eq.symm ((scBindAssocA _ _ _).trans ?_)
  congr 1
  funext p
  refine (scBindAssocA _ _ _).trans ?_
  congr 1
  funext s2
  refine (scBindAssocA _ _ _).trans ?_
  congr 1
  funext s3
  exact bind_ok _ _

/-- `scUnb3_assocA` as a `⦃⦄` rule, on the `do` form of the bodies. -/
theorem scUnb3_specA {S A β : Type} {m1 : Result (S × A)} {g h : S → Result S} {f : S → A → Result β}
    {P : S × A → Prop} {Q : β → Prop}
    (H : (do
      let (s1, a1) ← m1
      let s2 ← g s1
      let s3 ← h s2
      ok (s3, a1)) ⦃ r => P r ⦄)
    (K : ∀ r, P r → f r.1 r.2 ⦃ x => Q x ⦄) :
    (do
      let (s1, a1) ← m1
      let s2 ← g s1
      let s3 ← h s2
      f s3 a1) ⦃ x => Q x ⦄ := by
  have H' : Std.bind m1 (fun p => Std.bind (g p.1) fun s2 => Std.bind (h s2) fun s3 => ok (s3, p.2)) ⦃ r => P r ⦄ := H
  show Std.bind m1 (fun p => Std.bind (g p.1) fun s2 => Std.bind (h s2) fun s3 => f s3 p.2) ⦃ x => Q x ⦄
  rw [scUnb3_assocA]
  exact WP.spec_bind H' K

/-- The spec fields the MCP, yield and state relations read: every TCB's state, MCP and yield target, and every SC's
yielder. -/
structure ScKeepYA (σ σ' : State Unit) : Prop where
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbState = x.tcbState ∧
    y.tcbMcpriority = x.tcbMcpriority ∧ y.tcbYieldTo = x.tcbYieldTo ∧ y.tcbFlags = x.tcbFlags
  sc : ∀ p x k, σ.kheap p = some (.schedContext x k) →
    ∃ y, σ'.kheap p = some (.schedContext y k) ∧ y.scYieldFrom = x.scYieldFrom

theorem ScKeepYA.refl (σ : State Unit) : ScKeepYA σ σ :=
  ⟨fun _ x h => ⟨x, h, rfl, rfl, rfl, rfl⟩, fun _ x _ h => ⟨x, h, rfl⟩⟩

theorem ScKeepYA.trans {σ1 σ2 σ3 : State Unit} (h1 : ScKeepYA σ1 σ2) (h2 : ScKeepYA σ2 σ3) : ScKeepYA σ1 σ3 := by
  refine ⟨fun p x h => ?_, fun p x k h => ?_⟩
  · obtain ⟨y, hy, a, b, c, d⟩ := h1.tcb p x h
    obtain ⟨z, hz, a', b', c', d'⟩ := h2.tcb p y hy
    exact ⟨z, hz, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  · obtain ⟨y, hy, a⟩ := h1.sc p x k h
    obtain ⟨z, hz, a'⟩ := h2.sc p y k hy
    exact ⟨z, hz, a'.trans a⟩

/-- A notification replaced by a notification. -/
theorem ScKeepYA.updNtfn {σ : State Unit} {p : ObjRef} {x y : Notification}
    (h : σ.kheap p = some (.notification x)) : ScKeepYA σ (updKSc σ p (.notification y)) := by
  refine ⟨fun q z hz => ⟨z, ?_, rfl, rfl, rfl, rfl⟩, fun q z k hz => ⟨z, ?_, rfl⟩⟩ <;>
    (have e : q ≠ p := fun e => by rw [e, h] at hz; cases hz
     rw [updKSc_kheap, Function.update_of_ne e]; exact hz)

/-- A reply replaced by a reply. -/
theorem ScKeepYA.updReply {σ : State Unit} {p : ObjRef} {x y : Reply}
    (h : σ.kheap p = some (.reply x)) : ScKeepYA σ (updKSc σ p (.reply y)) := by
  refine ⟨fun q z hz => ⟨z, ?_, rfl, rfl, rfl, rfl⟩, fun q z k hz => ⟨z, ?_, rfl⟩⟩ <;>
    (have e : q ≠ p := fun e => by rw [e, h] at hz; cases hz
     rw [updKSc_kheap, Function.update_of_ne e]; exact hz)

/-- An SC replaced by one with the same yielder. -/
theorem ScKeepYA.updSc {σ : State Unit} {p : ObjRef} {x y : SchedContext} {k : Nat}
    (h : σ.kheap p = some (.schedContext x k)) (e : y.scYieldFrom = x.scYieldFrom) :
    ScKeepYA σ (updKSc σ p (.schedContext y k)) := by
  refine ⟨fun q z hz => ⟨z, ?_, rfl, rfl, rfl, rfl⟩, fun q z j hz => ?_⟩
  · have e : q ≠ p := fun e => by rw [e, h] at hz; cases hz
    rw [updKSc_kheap, Function.update_of_ne e]; exact hz
  · by_cases c : q = p
    · subst c; rw [h] at hz; cases hz
      exact ⟨y, by rw [updKSc_kheap, Function.update_self], e⟩
    · exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne c]; exact hz, rfl⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- An IPC word is not a TCB word. -/
theorem JStage3TA.ipc_ne_tcbA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t K b : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) (h : IpcObjWA N E Rp b) : wa t K ≠ b := by
  intro e
  have htH : H t = some .tcb := by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp)
    ⟨by rw [← e, hv]; omega, by rw [← e, hv]; simp only [HKind.bits]; omega⟩ h

/-- A notification's `SC` word is read by no scheduler relation at a later state of the same SCs and TCBs. -/
theorem JStage3TA.nScSc_offRead_laterA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Z' : XSetsA} (eT : Z'.T = Z.T) (eth : Z'.th = Z.th) {s1 : S} {σ1 : State Unit}
    (H1 : SchedSRA st Z' m κ s1 σ1) (kb : L.ksb s1 = L.ksb s) {p : U64} (hp : p ∈ N) :
    ¬ SReadA st Z' m s1 σ1 (nScSc p) := by
  have hna := J.iplaced.n.ntfn p hp
  have v : (nScSc p).val = p.val + 32 := by
    have e : nScSc p = Notif.nScA p := rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  have hw : IpcObjWA N E Rp (nScSc p) := Or.inl ⟨p, hp, by omega, by omega⟩
  have hks := J.ipc_ksA hw
  have hth : Z'.th p = some (.other 64) := by rw [eth]; exact J.ipcPlace.notification p hp
  have ksoff : ∀ o : U64, o.val < ksSizeA → nScSc p ≠ wa (L.ksb s1) o := by
    intro o ho e
    have hfit := J.sr.ksFit
    have hv : (wa (L.ksb s1) o).val = (L.ksb s).val + o.val := by
      rw [kb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rw [e, hv] at hks
    omega
  rintro (⟨c, hc, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h)
  · have := H1.node_in hc ho
    rw [← e, kb] at this
    omega
  · exact ksoff 8#u64 (by decide) e
  · exact ksoff 16#u64 (by decide) e
  · have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact J.ipc_ne_tcbA (eT ▸ ht) k4 hw e.symm
  · have := H1.scp.th_out h hth
    simp only [ObjKindA.size] at this
    omega

/-- **`EntryInvA3` across a step that re-establishes `BlkOK` at a new active SC set** (the SC finaliser deactivates
its SC: P1's `K7.fin_sc.blk`). -/
theorem JStage3TA.ent_stepAcA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {s' : S} {Ac' : Set U64} (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    EntryInvA3 st H Z.Cs OS U Ac' Pp Tb Lv s' := by
  have kb : L.ksb s' = L.ksb s := w.1
  have hvs : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' := by
    refine (utVsPt_keepA J.ent.vs kb fun b hb => ?_).1
    have vr := J.vsOk
    refine w.mem_eq (vr.al _ hb) ?_
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA vr hb h
  obtain ⟨b1, b2, b3, b4, b5⟩ := blk
  exact ⟨J.ent.heap, ⟨b1, b2, b3, b5, b4⟩, J.ent.os, J.ent.user.ksb kb, hvs, by rw [kb]; exact J.ent.ksw⟩

theorem tcbSchedDeq_kheapA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1) : r.2.kheap = σ.kheap := by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, -, hr⟩ := eqPres_mem hq hr
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq'
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]

theorem tcbReleaseRemove_kheapA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbReleaseRemove (Z := Unit) t σ).1) : r.2.kheap = σ.kheap := by
  have e : r = ((), releaseRemoveStA σ t) := by rw [tcbReleaseRemove_eqA] at hr; exact hr
  rw [e]; rfl

/-- `sched_context_unbind_all_tcbs` keeps every SC's reply list. -/
theorem unbindAllTcbs_repA {σ : State Unit} {p : ObjRef} {x : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext x k)) {r : Unit × State Unit}
    (hr : r ∈ (schedContextUnbindAllTcbs (Z := Unit) p σ).1) :
    ∀ q y n, σ.kheap q = some (.schedContext y n) →
      ∃ y', r.2.kheap q = some (.schedContext y' n) ∧ y'.scReplies = y.scReplies := by
  intro q z n hq
  unfold schedContextUnbindAllTcbs at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk)] at hr
  unfold Fl4Spec.NonDet.when at hr
  split_ifs at hr with hc
  swap
  · have : r = ((), σ) := hr
    rw [this]; exact ⟨z, hq, rfl⟩
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hc.1
  unfold schedContextUnbindTcb at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk), ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A : a.2.kheap = σ.kheap := by
    unfold Fl4Spec.NonDet.when at ha
    split_ifs at ha
    · have e := (rescheduleRequired_memA ha).1.1
      rw [e]
    · have : a = ((), σ) := ha
      rw [this]
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have B : b.2.kheap = σ.kheap := (tcbSchedDeq_kheapA t hb).trans A
  obtain ⟨c, hc', hr⟩ := mem_bindA.1 hr
  have C : c.2.kheap = σ.kheap := (tcbReleaseRemove_kheapA t hc').trans B
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  unfold setTcbObjRef at hd
  obtain ⟨zt, hzt, ez⟩ := threadSet_memA _ _ hd
  unfold setScObjRef at hr
  obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ hr
  have D : d.2.kheap q = some (.schedContext z n) := by
    have ne : q ≠ t := fun e => by rw [e, ← C, hzt] at hq; cases hq
    rw [ez]
    change Function.update c.2.kheap t _ q = _
    rw [Function.update_of_ne ne, C]; exact hq
  rw [ey]
  by_cases e : q = p
  · subst e
    rw [D] at hy; cases hy
    exact ⟨scTcbUpdate (fun _ => none) z, by change Function.update d.2.kheap q _ q = _; rw [Function.update_self], rfl⟩
  · exact ⟨z, by change Function.update d.2.kheap p _ q = _; rw [Function.update_of_ne e]; exact D, rfl⟩

/-- `unbind_reply` leaves the head reply's `next` word zero. -/
theorem sc_unbind_reply_next0A {s : S} {sc : U64} (hsc0 : sc ≠ 0#u64) (hal : Aligned (scReplyA sc))
    (hr : L.mem s (scReplyA sc) ≠ 0#u64 → Aligned (rNextA (L.mem s (scReplyA sc)))) :
    schedcontext.unbind_reply st s sc ⦃ s' => L.mem s (scReplyA sc) ≠ 0#u64 →
      L.mem s' (rNextA (L.mem s (scReplyA sc))) = 0#u64 ⦄ := by
  unfold schedcontext.unbind_reply
  refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
  rintro b rfl
  rw [if_neg (by simpa using hsc0)]
  refine WP.spec_bind (obj.Sc.reply.val s sc) ?_
  rintro w rfl
  by_cases hw0 : L.mem s (scReplyA sc) = 0#u64
  · have hb : ¬ ((L.mem s (scReplyA sc) != 0#u64) = true) := by simp [hw0]
    rw [if_neg hb, WP.spec_ok]
    exact fun h => absurd hw0 h
  · have hb : (L.mem s (scReplyA sc) != 0#u64) = true := by simpa using hw0
    rw [if_pos hb]
    refine WP.spec_bind (obj.Reply.set_next.val0 s _ 0#u64) ?_
    rintro s1 rfl
    refine WP.spec_mono (obj.Sc.set_reply.spec _ sc 0#u64) ?_
    rintro s2 rfl
    intro _
    have z : (0#u64 &&& ~~~1#u64) ||| 0#u64 = 0#u64 := by decide
    rcases mem_wr_cases (st := st) hal (hr hw0)
        (s := L.wr s (rNextA (L.mem s (scReplyA sc))) ((0#u64 &&& ~~~1#u64) ||| 0#u64)) (v := 0#u64) with
      ⟨-, e⟩ | ⟨-, e⟩
    · exact e
    · rw [e, L.mem_wr_same (hr hw0), z]

/-- The words the five steps write: the scheduler / SC words, the unbound notification's `SC` word, the head reply's
`next`, and the yielder's reply registers and yield target. -/
def ScFinWA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : Fl4SpecA64.McState)
    (σ : Fl4SpecA64.State Unit) (s : S) (q h yf b : U64) : Prop :=
  MWrA (st := st) Z m σ s b ∨ (q ≠ 0#u64 ∧ b = nScSc q) ∨ (h ≠ 0#u64 ∧ b = rNextA h) ∨
    (yf ≠ 0#u64 ∧ (ScConsumedRegsA yf b ∨ b = yieldA yf))

/-- **The end state of the five steps**, against the state `s`/`σ` before them: `q` the unbound notification, `h` the
head reply of the SC's stack, `yf` the yielder, `d` the consumed time it was told. -/
structure ScFinEndA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (N Rp : Set U64) (m : Fl4SpecA64.McState)
    (s s' : S) (σ σ' : Fl4SpecA64.State Unit) (p q h yf : U64) (d : Fl4SpecA64.Data) : Prop where
  wr : WritesIn st s s' (ScFinWA st Z m σ s q h yf)
  ntf : q ≠ 0#u64 → q ∈ N ∧ L.mem s' (nScSc q) = 0#u64
  rep : h ≠ 0#u64 → h ∈ Rp ∧ L.mem s' (rNextA h) = 0#u64
  head : ∃ x n, σ.kheap (scNameA m p) = some (.schedContext x n) ∧ x.scReplies.head? = optRefS h
  yT : yf ≠ 0#u64 → yf ∈ Z.T ∧ L.mem s' (wa yf 256#u64) = 0#u64 ∧
    (L.mem s' (wa yf 264#u64)).bv = Fl4SpecA64.messageInfoToData ⟨Fl4SpecA64.natToLen 1, 0, 0, 0⟩ ∧
    (L.mem s' (wa yf 272#u64)).bv = d
  tcb : ∀ r x, σ.kheap r = some (.tcb x) → ∃ y o, σ'.kheap r = some (.tcb y) ∧
    ((yf ≠ 0#u64 ∧ r = specPtr yf → y = { yieldDoneA x d with tcbSchedContext := o }) ∧
      (¬ (yf ≠ 0#u64 ∧ r = specPtr yf) → y = { x with tcbSchedContext := o }))
  ep : ∀ r x, σ.kheap r = some (.endpoint x) → σ'.kheap r = some (.endpoint x)
  nt : ∀ r x, σ.kheap r = some (.notification x) → ∃ o, σ'.kheap r = some (.notification { x with ntfnSc := o }) ∧
    (q ≠ 0#u64 ∧ r = specPtr q → o = none) ∧ (¬ (q ≠ 0#u64 ∧ r = specPtr q) → o = x.ntfnSc)
  re : ∀ r x, σ.kheap r = some (.reply x) → ∃ o, σ'.kheap r = some (.reply { x with replySc := o }) ∧
    (h ≠ 0#u64 ∧ r = specPtr h → o = none) ∧ (¬ (h ≠ 0#u64 ∧ r = specPtr h) → o = x.replySc)
  sc : ∀ r x n, σ.kheap r = some (.schedContext x n) → ∃ y, σ'.kheap r = some (.schedContext y n) ∧
    (r = scNameA m p → y.scReplies = []) ∧ (r ≠ scNameA m p → y.scReplies = x.scReplies)
  mcp : McpRelA Z.T m (L.mem s') σ'
  yield : YieldRelA Z.T Z.C m (L.mem s') σ'

set_option maxHeartbeats 3200000 in
/-- **The SC's first three unbinding steps** (`unbind_all_tcbs`, `unbind_ntfn`, `unbind_reply`) at the scheduler level:
the finaliser's prefix and the whole body of the `SchedContextUnbind` label. -/
theorem JStage3TA.scUnb_schedA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ Z.C) (hni : specPtr p ≠ m.idleScOf m.curCore)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1) :
    (do
      let (s1, a1) ← schedcontext.unbind_all_tcbs st ar s a p
      let s2 ← schedcontext.unbind_ntfn st s1 p
      let s3 ← schedcontext.unbind_reply st s2 p
      ok (s3, a1)) ⦃ r => r.2 = a ∧ ∃ (s1 s2 : S) (σ1 σ2 σ3 : State Unit) (Q1 : U64 → U64 → List U64)
        (R1 : U64 → List U64) (x1 x2 : SchedContext) (n1 : Nat),
      MFrA (st := st) Z m s s1 σ σ1 ∧
      schedContextUnbindAllTcbs (Z := Unit) (scNameA m p) σ = ({((), σ1)}, False) ∧
      RStepA m n σ σ1 ∧ σ1.kheap (scNameA m p) = some (.schedContext x1 n1) ∧
      schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1 = ({((), σ2)}, False) ∧ RefK σ1 σ2 ∧
      σ2.kheap (scNameA m p) = some (.schedContext x2 n1) ∧
      (L.mem s1 (scWA p 40#u64) = 0#u64 ∧ σ2 = σ1 ∨ L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧
        L.mem s1 (scWA p 40#u64) ∈ N ∧ L.mem s2 (nScSc (L.mem s1 (scWA p 40#u64))) = 0#u64 ∧
        ∃ xn, σ1.kheap (specPtr (L.mem s1 (scWA p 40#u64))) = some (.notification xn) ∧
          σ2 = scNtfnLinkStA σ1 (scNameA m p) (specPtr (L.mem s1 (scWA p 40#u64))) x1 n1 xn false) ∧
      WritesIn st s s2 (fun b => MWrA (st := st) Z m σ s b ∨
        (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ b = nScSc (L.mem s1 (scWA p 40#u64)))) ∧
      L.ksb s2 = L.ksb s ∧ SSzA σ σ2 ∧
      schedContextUnbindReply (Z := Unit) (scNameA m p) σ2 = ({((), σ3)}, False) ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ r.1 σ3 ∧
      WritesIn st s2 r.1 (fun b => MWrA (st := st) { Z with Q := Q1, R := R1 } m σ2 s2 b ∨
        (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ b = rNextA (L.mem s2 (scReplyA p)))) ∧
      SSzA σ2 σ3 ∧ (LoopInvA σ3 m n ∧ σ3.schedulerAction = σ2.schedulerAction) ∧
      (∃ x3, σ3.kheap (scNameA m p) = some (.schedContext x3 n1) ∧ x3.scTcb = none) ∧ ScKeepYA σ σ3 ∧
      (L.mem s2 (scReplyA p) ≠ 0#u64 → L.mem s2 (scReplyA p) ∈ Rp ∧ L.mem r.1 (rNextA (L.mem s2 (scReplyA p))) = 0#u64 ∧
        Aligned (rNextA (L.mem s2 (scReplyA p))) ∧ IpcObjWA N E Rp (rNextA (L.mem s2 (scReplyA p)))) ∧
      x2.scReplies.head? = optRefS (L.mem s2 (scReplyA p)) ∧
      ((∀ r o, σ2.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → (∀ z, o ≠ .reply z) → σ3.kheap r = some o) ∧
        (∀ r z, σ2.kheap r = some (.reply z) → ∃ o, σ3.kheap r = some (.reply { z with replySc := o }) ∧
          (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p)) → o = none) ∧
          (¬ (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p))) → o = z.replySc)) ∧
        (∀ r y n, σ2.kheap r = some (.schedContext y n) → ∃ y', σ3.kheap r = some (.schedContext y' n) ∧
          (r = scNameA m p → y'.scReplies = []) ∧ (r ≠ scNameA m p → y'.scReplies = y.scReplies))) ∧
      (∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem r.1 (wa t K) = L.mem s (wa t K)) ∧
      StEqA Z.T (L.mem r.1) σ3 ∧ McpRelA Z.T m (L.mem r.1) σ3 ∧ YieldRelA Z.T Z.C m (L.mem r.1) σ3 ⦄ := by
  have hcc := J.curCore_lt hCs
  have hpS : p ∈ H.scs := by rw [J.scs]; exact hp
  have hp0 := J.scNZ p hp
  have hnm : scNameA m p = specPtr p := if_neg hni
  have hni' : scNameA m p ≠ idleScPtr := by rw [hnm]; exact J.sr.sch.scOff p hp hni
  have hniI : ¬ IdleScA m p := by
    rintro ⟨k, hk, e⟩
    have : k = m.curCore := by
      rw [h1] at hk hcc
      exact (Nat.lt_one_iff.1 hk).trans (Nat.lt_one_iff.1 hcc).symm
    exact hni (this ▸ e.symm)
  have L0 : LoopInvA σ m n := ⟨J.sinv, J.sidle, J.sact⟩
  obtain ⟨xs, ns, hk, hx⟩ := J.sr.scr.sc p hp
  have hbind : ∀ t, L.mem s (scTcbA p) = t → t ≠ 0#u64 →
      t ∈ Z.T ∧ L.mem s (scA t) = p ∧ L.mem s (affA t) = L.cpu s ∧
        smp.remote_tcb_stall st ar s a t = ok (s, a) := by
    intro t e h0
    have h0' : L.mem s (scTcbA p) ≠ 0#u64 := e ▸ h0
    have ht : t ∈ Z.T := by rw [← J.tcbs, ← e]; exact J.blkA.2.2.1.2.2.yt.1 p hpS h0'
    exact ⟨ht, e ▸ J.blkA.2.2.1.2.2.tsc p hpS hp0 h0', J.onCore_single hCs h1 ht, J.stall_singleA hCs h1 ht⟩
  have hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p) := by
    intro h0 e
    have ht := (hbind _ rfl h0).1
    refine J.noSwitch (specPtr (L.mem s (scTcbA p))) ?_
    rw [J.sr.sch.act, e]
    unfold actOfA
    rw [if_neg h0, if_neg]
    intro c
    have := (J.sr.core.tcbs _ ht).align
    rw [c] at this
    simp at this
  have hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p) := by
    intro h0 e
    have hxT : xs.scTcb = some σ.idleThread := by
      rw [J.sr.sch.idle, e, ← optRefS_ne h0, scTcbA_eqSc]
      exact hx.tcb
    exact hni' (J.sidle.f5 _ xs ns hk hxT)
  have hst : StEqA Z.T (L.mem s) σ := by
    intro t ht x hxt
    obtain ⟨y, hy, rel⟩ := J.ep.tcb t ht
    rw [hxt] at hy; cases hy
    rw [← Notif.tsCode_eqA]; exact rel.st
  -- `unbind_all_tcbs`
  refine WP.spec_bind (WP.spec_and (sc_unbind_all_tcbs_stA J.sr hst a hp hp0 hni' hbind)
    (K7.schedcontext.unbind_all_tcbs.blk (ar := ar) hA s a p J.blkA hpS hp0 hna hidle)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨ea1, σ1, Q1, R1, sp1, H1, F1⟩, blk1⟩
  simp only [WP.uncurry'_pair] at blk1 ⊢
  obtain ⟨blk1, -, -, -, t1, -⟩ := blk1
  dsimp only at H1 F1
  have m1 : ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p) σ).1 := by rw [sp1]; exact rfl
  have S1 := unbindAllTcbs_stepA L0 hk hni' m1
  -- `unbind_ntfn`
  obtain ⟨x1, n1, hk1, hx1⟩ := H1.scr.sc p hp
  have tc1 : x1.scTcb = none := by
    rw [hx1.tcb, ← scTcbA_eqSc, t1, optRefS_zero]
  have e40 : scNtfnA p = scWA p 40#u64 := by unfold scNtfnA scWA layout.sc.NTFN; rfl
  have step2 : schedcontext.unbind_ntfn st s1 p ⦃ s2 => ∃ σ2 x2,
      schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1 = ({((), σ2)}, False) ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ s2 σ2 ∧
      σ2.kheap (scNameA m p) = some (.schedContext x2 n1) ∧ x2.scTcb = none ∧
      RefK σ1 σ2 ∧ ScKeepYA σ1 σ2 ∧
      (∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s2 (wa t K) = L.mem s1 (wa t K)) ∧
      L.ksb s2 = L.ksb s1 ∧ SSzA σ1 σ2 ∧
      WritesIn st s1 s2 (fun b => MWrA (st := st) { Z with Q := Q1, R := R1 } m σ1 s1 b ∨
        (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ b = nScSc (L.mem s1 (scWA p 40#u64)))) ∧
      (L.mem s1 (scWA p 40#u64) = 0#u64 ∧ σ2 = σ1 ∨ L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧
        L.mem s1 (scWA p 40#u64) ∈ N ∧ L.mem s2 (nScSc (L.mem s1 (scWA p 40#u64))) = 0#u64 ∧
        ∃ xn, σ1.kheap (specPtr (L.mem s1 (scWA p 40#u64))) = some (.notification xn) ∧
          σ2 = scNtfnLinkStA σ1 (scNameA m p) (specPtr (L.mem s1 (scWA p 40#u64))) x1 n1 xn false) ⦄ := by
    by_cases h0 : L.mem s1 (scWA p 40#u64) = 0#u64
    · have ev : schedcontext.unbind_ntfn st s1 p ⦃ s2 => s2 = s1 ⦄ := by
        unfold schedcontext.unbind_ntfn
        refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
        rintro _ rfl
        simp only [decide_eq_false hp0, Bool.false_eq_true, ↓reduceIte]
        refine WP.spec_bind (obj.Sc.ntfn.valA s1 p) ?_
        rintro _ rfl
        rw [h0, if_neg (by simp), WP.spec_ok]
      have hn : x1.scNtfn = none := by rw [hx1.ntfn, h0, optRefS_zero]
      have sp : schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1 = ({((), σ1)}, False) := by
        unfold schedContextUnbindNtfn getScObjRef
        rw [nd_bind_assocSc, nd_bind_oneSc (Sched.getSchedContext_eqA hk1), nd_pure_bindSc, hn]
        rfl
      refine WP.spec_mono ev ?_
      rintro s2 rfl
      exact ⟨σ1, x1, sp, H1, hk1, tc1, RefK.refl _, ScKeepYA.refl _,
        fun _ _ _ _ _ _ => rfl, rfl, SSzA.refl _, WritesIn.refl _ _, Or.inl ⟨h0, rfl⟩⟩
    · obtain ⟨q, eq⟩ : ∃ q, L.mem s1 (scWA p 40#u64) = q := ⟨_, rfl⟩
      have q0 : q ≠ 0#u64 := eq ▸ h0
      have qH : q ∈ H.ntfns := by
        rw [← eq, ← e40]; exact blk1.2.2.1.2.2.scn p hpS (by rw [e40]; exact h0)
      have qN : q ∈ N := J.ipcHeapCov.ntfn q qH
      have al : Aligned (nScSc q) := by
        have e : nScSc q = Notif.nScA q := rfl
        rw [e, Notif.nScA_eq]; exact Notif.nfield_aligned (J.iplaced.n.ntfn q qN) (by simp) (by simp)
      have hout : ¬ SReadA st { Z with Q := Q1, R := R1 } m s1 σ1 (nScSc q) :=
        J.nScSc_offRead_laterA (Z' := { Z with Q := Q1, R := R1 }) rfl rfl H1 F1.wr.1 qN
      obtain ⟨xn, hkn, -⟩ := J.ntfn.ntfn q qN
      have hkn1 : σ1.kheap (specPtr q) = some (.notification xn) :=
        F1.keep.obj _ _ hkn (fun _ _ e => by cases e) (fun _ e => by cases e)
      have hn : x1.scNtfn = some (specPtr q) := by rw [hx1.ntfn, eq, optRefS_ne q0]
      have sp := schedContextUnbindNtfn_someA hk1 hkn1 hn
      refine WP.spec_mono (sc_unbind_ntfn_someA H1 hp hp0 q0 al hout eq hkn1) ?_
      rintro s2 ⟨σ2, sp2, H2, nq, w⟩
      have e2 : σ2 = scNtfnLinkStA σ1 (scNameA m p) (specPtr q) x1 n1 xn false := by
        have h : ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1).1 := by rw [sp2]; exact rfl
        rw [sp] at h
        exact (Prod.mk.inj h).2
      have ne : specPtr q ≠ scNameA m p := fun e => by rw [e, hk1] at hkn1; cases hkn1
      have mid : (updKSc σ1 (specPtr q) (.notification { xn with ntfnSc := none })).kheap (scNameA m p) =
          some (.schedContext x1 n1) := by rw [updKSc_kheap, Function.update_of_ne ne.symm]; exact hk1
      have at2 : σ2.kheap (scNameA m p) = some (.schedContext { x1 with scNtfn := none } n1) := by
        rw [e2]; unfold scNtfnLinkStA; rw [updKSc_kheap, Function.update_self]; rfl
      have z0 : L.mem s2 (nScSc q) = 0#u64 := by
        obtain ⟨z, hz, ez⟩ := nq
        have : z.ntfnSc = none := by
          rw [e2] at hz
          unfold scNtfnLinkStA at hz
          rw [updKSc_kheap, Function.update_of_ne ne, updKSc_kheap, Function.update_self] at hz
          cases hz; rfl
        rw [this] at ez
        by_contra c
        unfold optScA at ez
        rw [if_neg c] at ez
        cases ez
      have wr2 : WritesIn st s1 s2 (fun b => MWrA (st := st) { Z with Q := Q1, R := R1 } m σ1 s1 b ∨
          (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ b = nScSc (L.mem s1 (scWA p 40#u64)))) :=
        w.mono fun _ hb => hb.imp id (fun e => ⟨h0, e.trans (by rw [eq])⟩)
      have desc : L.mem s1 (scWA p 40#u64) = 0#u64 ∧ σ2 = σ1 ∨ L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧
          L.mem s1 (scWA p 40#u64) ∈ N ∧ L.mem s2 (nScSc (L.mem s1 (scWA p 40#u64))) = 0#u64 ∧
          ∃ xn, σ1.kheap (specPtr (L.mem s1 (scWA p 40#u64))) = some (.notification xn) ∧
            σ2 = scNtfnLinkStA σ1 (scNameA m p) (specPtr (L.mem s1 (scWA p 40#u64))) x1 n1 xn false := by
        refine Or.inr ⟨h0, ?_⟩
        rw [eq]
        exact ⟨qN, z0, xn, hkn1, e2⟩
      refine ⟨σ2, _, sp2, H2, at2, tc1, e2 ▸ scNtfnUnlink_refKA hk1 hkn1 false, ?_, ?_, w.1, ?_,
        wr2, desc⟩
      · rw [e2]
        exact (ScKeepYA.updNtfn hkn1).trans (ScKeepYA.updSc mid rfl)
      · intro t ht K hK h8 hne
        refine w.mem_eq (field_aligned (J.sr.core.tcbs t ht) hK h8) ?_
        rintro (h | h)
        · exact J.tcbWord_offMA ht hK hne (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl F1.sz F1.wr.1 h)
        · have v : (nScSc q).val = q.val + 32 := by
            have e : nScSc q = Notif.nScA q := rfl
            rw [e, Notif.nScA_eq, Notif.nfield_val (J.iplaced.n.ntfn q qN) (by simp)]; simp
          exact J.ipc_ne_tcbA ht hK (Or.inl ⟨q, qN, by omega, by omega⟩) h
      · rw [e2]
        intro r y k h
        unfold scNtfnLinkStA at h
        by_cases c : r = scNameA m p
        · subst c; rw [updKSc_kheap, Function.update_self] at h; cases h; exact ⟨x1, hk1⟩
        · rw [updKSc_kheap, Function.update_of_ne c, updKSc_kheap] at h
          by_cases d : r = specPtr q
          · subst d; rw [Function.update_self] at h; cases h
          · rw [Function.update_of_ne d] at h; exact ⟨y, h⟩
  refine WP.spec_bind (WP.spec_and step2 (K7.schedcontext.unbind_ntfn.blk s1 p blk1 fun _ => hpS)) ?_
  rintro s2 ⟨⟨σ2, x2, m2, H2, hk2, tc2, K2, Y2, w2, kb2, z2, wr2, desc2⟩, blk2, -⟩
  have L2 := S1.inv.refK K2
  -- `unbind_reply`
  have kb02 : L.ksb s2 = L.ksb s := kb2.trans F1.wr.1
  have z02 : SSzA σ σ2 := F1.sz.trans z2
  have rep : L.mem s2 (scReplyA p) ≠ 0#u64 → L.mem s2 (scReplyA p) ∈ Rp :=
    fun h => J.ipcHeapCov.reply _ (blk2.2.2.1.2.1.screp p hpS h)
  have hkr : ∀ R, x2.scReplies.head? = some R → ∃ xr, σ2.kheap R = some (.reply xr) := by
    intro R hR
    have e : x2.scReplies.head? = optRefS (L.mem s2 (scReplyA p)) := by
      obtain ⟨y, k, hy, rel⟩ := H2.scr.sc p hp
      rw [hk2] at hy; cases hy
      rw [scReplyA_eqS]; exact rel.reply
    rw [e] at hR
    by_cases h0 : L.mem s2 (scReplyA p) = 0#u64
    · rw [h0, optRefS_zero] at hR; cases hR
    · rw [optRefS_ne h0] at hR
      cases hR
      obtain ⟨xr, hr, -⟩ := J.ep.reply _ (rep h0)
      have hr1 := F1.keep.obj _ _ hr (fun _ _ e => by cases e) (fun _ e => by cases e)
      have K := K2.2.1 (specPtr (L.mem s2 (scReplyA p)))
      rw [hr1] at K
      generalize σ2.kheap (specPtr (L.mem s2 (scReplyA p))) = o at K ⊢
      cases K
      all_goals exact ⟨_, rfl⟩
  have hrw : L.mem s2 (scReplyA p) ≠ 0#u64 → Aligned (rNextA (L.mem s2 (scReplyA p))) ∧
      ¬ SReadA st { Z with Q := Q1, R := R1 } m s2 σ2 (rNextA (L.mem s2 (scReplyA p))) ∧
      IpcObjWA N E Rp (rNextA (L.mem s2 (scReplyA p))) := by
    intro h0
    have hr := rep h0
    obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep _ hr
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have v : (rNextA (L.mem s2 (scReplyA p))).val = (L.mem s2 (scReplyA p)).val + 16 := by
      have e : rNextA (L.mem s2 (scReplyA p)) = wa (L.mem s2 (scReplyA p)) layout.reply.NEXT := by
        unfold rNextA; rfl
      rw [e, wa_valm, n16]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by unfold Aligned; rw [v]; omega, ?_, Or.inr (Or.inr ⟨_, hr, by omega, by omega⟩)⟩
    exact (replyWordOffSchedA H2.toSchedSRN J.ipcPlace hr (by omega) (by omega)).1
  have alr : Aligned (scReplyA p) := by
    obtain ⟨y, k, hy, rel⟩ := H2.scr.sc p hp
    rw [scReplyA_eqS]
    exact (rel.hdr (K := 32#u64) (by simp) (by simp)).1
  refine WP.spec_bind (WP.spec_and (sc_unbind_replyA H2 hp hp0 (fun x k h R hR => by
    rw [hk2] at h; cases h; exact hkr R hR) (fun h => ⟨(hrw h).1, (hrw h).2.1⟩))
    (sc_unbind_reply_next0A hp0 alr (fun h => (hrw h).1))) ?_
  rintro s3 ⟨⟨x, k, hx2, sp3, H3, w3, z3⟩, n0⟩
  rw [hk2] at hx2; cases hx2
  have L3 := scUnbRep_invA L2 hk2 hni' hkr
  obtain ⟨x3, hk3, tc3, Y3⟩ : ∃ x3, (unbRepStA σ2 (scNameA m p) x2 n1).kheap (scNameA m p) =
      some (.schedContext x3 n1) ∧ x3.scTcb = none ∧ ScKeepYA σ2 (unbRepStA σ2 (scNameA m p) x2 n1) := by
    cases hl : x2.scReplies with
    | nil => rw [unbRepStA_nil hl]; exact ⟨x2, hk2, tc2, ScKeepYA.refl _⟩
    | cons R l =>
      obtain ⟨xr, hr⟩ := hkr R (by rw [hl]; rfl)
      have ne : scNameA m p ≠ R := fun e => by rw [e, hr] at hk2; cases hk2
      rw [unbRepStA_cons hl, rscA_of hr]
      have mid : (updKSc σ2 R (.reply { xr with replySc := none })).kheap (scNameA m p) =
          some (.schedContext x2 n1) := by rw [updKSc_kheap, Function.update_of_ne ne]; exact hk2
      refine ⟨{ x2 with scReplies := [] }, by unfold repStA; rw [updKSc_kheap, Function.update_self], tc2, ?_⟩
      exact (ScKeepYA.updReply hr).trans (ScKeepYA.updSc mid rfl)
  have hhead : x2.scReplies.head? = optRefS (L.mem s2 (scReplyA p)) := by
    obtain ⟨y, k, hy, rel⟩ := H2.scr.sc p hp
    rw [hk2] at hy; cases hy
    rw [scReplyA_eqS]; exact rel.reply
  have desc3 : (∀ r o, σ2.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → (∀ z, o ≠ .reply z) →
        (unbRepStA σ2 (scNameA m p) x2 n1).kheap r = some o) ∧
      (∀ r z, σ2.kheap r = some (.reply z) → ∃ o,
        (unbRepStA σ2 (scNameA m p) x2 n1).kheap r = some (.reply { z with replySc := o }) ∧
        (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p)) → o = none) ∧
        (¬ (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p))) → o = z.replySc)) ∧
      (∀ r y n, σ2.kheap r = some (.schedContext y n) → ∃ y',
        (unbRepStA σ2 (scNameA m p) x2 n1).kheap r = some (.schedContext y' n) ∧
        (r = scNameA m p → y'.scReplies = []) ∧ (r ≠ scNameA m p → y'.scReplies = y.scReplies)) := by
    cases hl : x2.scReplies with
    | nil =>
      have h0 : L.mem s2 (scReplyA p) = 0#u64 := by
        by_contra c
        rw [hl, optRefS_ne c] at hhead
        cases hhead
      rw [unbRepStA_nil hl]
      refine ⟨fun _ _ h _ _ => h, fun r z h => ⟨z.replySc, h, fun c => absurd h0 c.1, fun _ => rfl⟩,
        fun r y n h => ⟨y, h, fun e => ?_, fun _ => rfl⟩⟩
      rw [e, hk2] at h; cases h; exact hl
    | cons R l =>
      have h0 : L.mem s2 (scReplyA p) ≠ 0#u64 := by
        intro c
        rw [hl, c, optRefS_zero] at hhead
        cases hhead
      have eR : R = specPtr (L.mem s2 (scReplyA p)) := by
        rw [hl, optRefS_ne h0] at hhead
        exact Option.some.inj hhead
      obtain ⟨xr, hr⟩ := hkr R (by rw [hl]; rfl)
      have ne : scNameA m p ≠ R := fun e => by rw [e, hr] at hk2; cases hk2
      rw [unbRepStA_cons hl, rscA_of hr]
      unfold repStA
      refine ⟨fun r o h h1 h2 => ?_, fun r z h => ?_, fun r y n h => ?_⟩
      · have a : r ≠ scNameA m p := fun e => by rw [e, hk2] at h; cases h; exact h1 _ _ rfl
        have b : r ≠ R := fun e => by rw [e, hr] at h; cases h; exact h2 _ rfl
        simp only [updKSc_kheap, Function.update_of_ne a, Function.update_of_ne b]
        exact h
      · have a : r ≠ scNameA m p := fun e => by rw [e, hk2] at h; cases h
        by_cases b : r = R
        · subst b
          rw [hr] at h; cases h
          refine ⟨none, ?_, fun _ => rfl, fun c => absurd ⟨h0, eR⟩ c⟩
          simp only [updKSc_kheap, Function.update_of_ne a, Function.update_self]
        · refine ⟨z.replySc, ?_, fun c => absurd (c.2.trans eR.symm) b, fun _ => rfl⟩
          simp only [updKSc_kheap, Function.update_of_ne a, Function.update_of_ne b]
          exact h
      · have b : r ≠ R := fun e => by rw [e, hr] at h; cases h
        by_cases a : r = scNameA m p
        · subst a
          exact ⟨{ x2 with scReplies := [] }, by rw [updKSc_kheap, Function.update_self]; rw [hk2] at h; cases h; rfl,
            fun _ => rfl, fun c => absurd rfl c⟩
        · refine ⟨y, ?_, fun c => absurd c a, fun _ => rfl⟩
          simp only [updKSc_kheap, Function.update_of_ne a, Function.update_of_ne b]
          exact h
  generalize unbRepStA σ2 (scNameA m p) x2 n1 = σ3 at sp3 H3 z3 L3 hk3 Y3 desc3
  -- the relations of the yield step, back from the start
  have Y1 : ScKeepYA σ σ1 := ⟨fun q z h => by
    obtain ⟨y, hy, o, rfl⟩ := F1.keep.tcb q z h
    exact ⟨_, hy, rfl, rfl, rfl, rfl⟩, fun q x k hx => by
      obtain ⟨y, hy, e, -⟩ := S1.sc q x k hx
      exact ⟨y, hy, e⟩⟩
  have Y03 : ScKeepYA σ σ3 := Y1.trans (Y2.trans Y3)
  have words : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s3 (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8 hne
    have al := field_aligned (J.sr.core.tcbs t ht) hK h8
    have a1 : L.mem s1 (wa t K) = L.mem s (wa t K) := F1.wr.mem_eq al (J.tcbWord_offMA ht hK hne)
    have a3 : L.mem s3 (wa t K) = L.mem s2 (wa t K) := by
      refine w3.mem_eq al ?_
      rintro (h | ⟨h0, h⟩)
      · exact J.tcbWord_offMA ht hK hne
          (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z02 kb02 h)
      · exact J.ipc_ne_tcbA ht hK (hrw h0).2.2 h
    rw [a3, w2 t ht K hK h8 hne, a1]
  have hst3 : StEqA Z.T (L.mem s3) σ3 := by
    intro t ht z hz
    obtain ⟨z0, hz0, -⟩ := J.sr.sch.tcb t ht
    obtain ⟨y, hy, es, -⟩ := Y03.tcb _ _ hz0
    rw [hz] at hy; cases hy
    have e : stA t = wa t 3328#u64 := by rw [stA_eq]
    rw [e, words t ht 3328#u64 (by simp) (by simp) (by simp), ← e, es]
    exact hst t ht z0 hz0
  obtain ⟨M3, R3⟩ := yieldFrameA (mem' := L.mem s3) (σ' := σ3) J.mcp J.yieldRel
    (fun t ht => ⟨words t ht 3440#u64 (by simp) (by simp) (by simp), words t ht 3456#u64 (by simp) (by simp) (by simp)⟩)
    (fun t ht => words t ht 3472#u64 (by simp) (by simp) (by simp))
    (fun t _ z hz => by
      obtain ⟨y, hy, -, b, c, d⟩ := Y03.tcb _ _ hz
      exact ⟨y, hy, b, c, d⟩)
    (fun c hc => by
      obtain ⟨z, k, hz, -⟩ := J.sr.scr.sc c hc
      obtain ⟨y, hy, e⟩ := Y03.sc _ _ _ hz
      exact ⟨z, k, y, hz, hy, e⟩)
  rw [WP.spec_ok]
  have hrp : L.mem s2 (scReplyA p) ≠ 0#u64 → L.mem s2 (scReplyA p) ∈ Rp ∧
      L.mem s3 (rNextA (L.mem s2 (scReplyA p))) = 0#u64 ∧
      Aligned (rNextA (L.mem s2 (scReplyA p))) ∧ IpcObjWA N E Rp (rNextA (L.mem s2 (scReplyA p))) :=
    fun h0 => ⟨rep h0, n0 h0, (hrw h0).1, (hrw h0).2.2⟩
  have sp1' : schedContextUnbindAllTcbs (Z := Unit) (scNameA m p) σ = ({((), σ1)}, False) := sp1
  exact ⟨ea1, s1, s2, σ1, σ2, σ3, Q1, R1, x1, x2, n1, F1, sp1', S1, hk1, m2, K2, hk2, desc2, F1.wr.trans wr2 |>.mono
    (fun b h => h.elim Or.inl fun h => h.imp (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl F1.sz F1.wr.1) id),
    kb02, z02, sp3, H3, w3, z3, L3, ⟨x3, hk3, tc3⟩, Y03, hrp, hhead, desc3, words, hst3, M3, R3⟩

set_option maxHeartbeats 3200000 in
/-- **The final SC cap's finalisation at the scheduler level** (module docstring). -/
theorem JStage3TA.scFin_schedA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p b : U64} (hp : p ∈ Z.C) (hni : specPtr p ≠ m.idleScOf m.curCore)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    objects.finalise_cap_object st ar s a (.SchedContext p b) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ1 σ2 σ3 σ4 σ5 Q R,
        ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (specPtr p) σ).1 ∧
        ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (specPtr p) σ1).1 ∧
        ((), σ3) ∈ (schedContextUnbindReply (Z := Unit) (specPtr p) σ2).1 ∧
        ((), σ4) ∈ (schedContextUnbindYieldFrom (Z := Unit) (specPtr p) σ3).1 ∧
        ((), σ5) ∈ (schedContextSetInactive (Z := Unit) (specPtr p) σ4).1 ∧
        SchedSRA st { Z with Q := Q, R := R } m κ r.2.1 σ5 ∧ LoopInvA σ5 m n ∧ NoSwA σ5 ∧ SchedFrameA σ σ5 ∧
        ∃ q h yf d, ScFinEndA st Z N Rp m s r.2.1 σ σ5 p q h yf d ⦄ := by
  have hcc := J.curCore_lt hCs
  have hp0 := J.scNZ p hp
  have hnm : scNameA m p = specPtr p := if_neg hni
  have hni' : scNameA m p ≠ idleScPtr := by rw [hnm]; exact J.sr.sch.scOff p hp hni
  have hniI : ¬ IdleScA m p := by
    rintro ⟨k, hk, e⟩
    have : k = m.curCore := by
      rw [h1] at hk hcc
      exact (Nat.lt_one_iff.1 hk).trans (Nat.lt_one_iff.1 hcc).symm
    exact hni (this ▸ e.symm)
  obtain ⟨xs, ns, hk, -⟩ := J.sr.scr.sc p hp
  simp only [objects.finalise_cap_object, ↓reduceIte]
  refine scUnb3_specA (J.scUnb_schedA hp hni hA hCs h1) ?_
  rintro ⟨s3, a1⟩ ⟨ea1, s1, s2, σ1, σ2, σ3, Q1, R1, x1, x2, n1, F1, sp1, S1, hk1, sp2, K2, hk2, desc2, w02, kb02, z02,
    sp3, H3, w3, z3, L3, ⟨x3, hk3, tc3⟩, Y03, hrp, hhead, desc3, words, hst3, M3, R3⟩
  have m1 : ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p) σ).1 := by rw [sp1]; exact rfl
  have m2 : ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1).1 := by rw [sp2]; exact rfl
  -- `unbind_yield_from`
  have hyw : x3.scYieldFrom = optRefS (L.mem s3 (scYieldFromA p)) := by
    obtain ⟨y, k, hy, rel⟩ := H3.scr.sc p hp
    rw [hk3] at hy; cases hy
    have e : scYieldFromA p = scWA p 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
    rw [e]; exact rel.yieldFrom
  refine WP.spec_bind (obj.Sc.yield_from.val s3 p) ?_
  intro i ei
  have ei' : i = L.mem s3 (scYieldFromA p) := by
    rw [ei]
  refine WP.spec_bind (obj.Tcb.is_null.spec i) ?_
  intro bb ebb
  have step4 : (if bb = true then ok (s3, a1) else schedcontext.complete_yield_to st ar s3 a1 i) ⦃ r => ∃ σ4 x4,
      ((), σ4) ∈ (schedContextUnbindYieldFrom (Z := Unit) (scNameA m p) σ3).1 ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ r.1 σ4 ∧
      σ4.kheap (scNameA m p) = some (.schedContext x4 n1) ∧ x4.scTcb = none ∧ RefK σ3 σ4 ∧ r.2 = a1 ∧
      McpRelA Z.T m (L.mem r.1) σ4 ∧ YieldRelA Z.T Z.C m (L.mem r.1) σ4 ∧
      WritesIn st s3 r.1 (fun b => MWrA (st := st) { Z with Q := Q1, R := R1 } m σ3 s3 b ∨
        (i ≠ 0#u64 ∧ (ScConsumedRegsA i b ∨ b = yieldA i))) ∧
      (i = 0#u64 ∧ σ4 = σ3 ∨ i ≠ 0#u64 ∧ i ∈ Z.T ∧
        (∀ r, r ≠ scNameA m p → r ≠ specPtr i → σ4.kheap r = σ3.kheap r) ∧
        ∃ d : Fl4SpecA64.Data, (∀ x, σ3.kheap (specPtr i) = some (.tcb x) →
            σ4.kheap (specPtr i) = some (.tcb (yieldDoneA x d))) ∧
          L.mem r.1 (wa i 256#u64) = 0#u64 ∧
          (L.mem r.1 (wa i 264#u64)).bv = Fl4SpecA64.messageInfoToData ⟨Fl4SpecA64.natToLen 1, 0, 0, 0⟩ ∧
          (L.mem r.1 (wa i 272#u64)).bv = d) ⦄ := by
    subst ebb
    by_cases h0 : i = 0#u64
    · rw [if_pos (by simpa using h0), WP.spec_ok]
      have hn : x3.scYieldFrom = none := by rw [hyw, ← ei', h0, optRefS_zero]
      have sp : schedContextUnbindYieldFrom (Z := Unit) (scNameA m p) σ3 = ({((), σ3)}, False) := by
        unfold schedContextUnbindYieldFrom
        rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk3), hn]
        rfl
      exact ⟨σ3, x3, by rw [sp]; exact rfl, H3, hk3, tc3, RefK.refl _, rfl, M3, R3, WritesIn.refl _ _,
        Or.inl ⟨h0, rfl⟩⟩
    · rw [if_neg (by simpa using h0)]
      have hyf : x3.scYieldFrom = some (specPtr i) := by rw [hyw, ← ei', optRefS_ne h0]
      refine WP.spec_mono (yield_complete_liveWithA H3 hst3 M3 R3 a1 hp J.scNZ h0 ei'.symm maxTicksToUs ticksToUs
        hmax (htu a1)) ?_
      rintro r ⟨ea4, σ4, -, H4, -, M4, R4, -, -, -, -, scs, wr4, ev, far, d, done, v0, v1, v2⟩
      rw [completeYieldToWith_eq_l4v] at ev
      have sp : schedContextUnbindYieldFrom (Z := Unit) (scNameA m p) σ3 = ({((), σ4)}, False) := by
        unfold schedContextUnbindYieldFrom
        rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk3), hyf]
        exact ev
      obtain ⟨y4, hy4, et, -⟩ := scs x3 n1 hk3
      obtain ⟨t, ht, e, hw⟩ := R3.frm p hp x3 n1 hk3 _ hyf
      have : t = i := specPtr_inj e
      subst this
      obtain ⟨z, hz, hzy⟩ := R3.tcb t ht
      have hzy' : z.tcbYieldTo = some (scNameA m p) := by
        rw [hzy, hw]; simp [optScA, hp0, scNameA_eq]
      exact ⟨σ4, y4, by rw [sp]; exact rfl, H4, hy4, et.trans tc3,
        completeYieldTo_refKA hz hzy' hk3 (r := ((), σ4)) (by rw [ev]; exact rfl), ea4, M4, R4,
        wr4.mono fun _ hb => by
          rcases hb with hb | hb | hb
          · exact Or.inl hb
          · exact Or.inr ⟨h0, Or.inl hb⟩
          · exact Or.inr ⟨h0, Or.inr hb⟩,
        Or.inr ⟨h0, ht, far, d, done, v0, v1, v2⟩⟩
  refine WP.spec_bind step4 ?_
  rintro ⟨s4, a2⟩ ⟨σ4, x4, m4, H4, hk4, tc4, K4, ea2, M4, R4, wr4, desc4⟩
  simp only [WP.uncurry'_pair, uncurry_apply_pair]
  have L4 := L3.1.refK K4
  -- `set_inactive`
  have inact := sc_set_inactiveA H4 hp hniI (fun x k h => by
    rw [hk4] at h; cases h; exact tc4)
  have assoc : ∀ f : S → Result ((capability.Cap × capability.Cap) × S × A),
      (do
        let s5 ← obj.Sc.set_refill_max st p s4 0#u64
        let s6 ← obj.Sc.set_sporadic st p s5 0#u64
        f s6) = ((do
        let s5 ← obj.Sc.set_refill_max st p s4 0#u64
        obj.Sc.set_sporadic st p s5 0#u64) >>= f) := fun f => (scBindAssocA _ _ _).symm
  rw [assoc]
  refine WP.spec_bind inact ?_
  rintro s6 ⟨x, k, hx4, sp5, H5, wr6, F6, -⟩
  rw [hk4] at hx4; cases hx4
  have F5 : SchedFrameA σ (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)) := by
    have f1 : SchedFrameA σ σ1 :=
      (inferInstance : SPresInst (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p))).pres σ ((), σ1) m1
    have f2 : SchedFrameA σ1 σ2 :=
      (inferInstance : SPresInst (schedContextUnbindNtfn (Z := Unit) (scNameA m p))).pres σ1 ((), σ2) m2
    have f3 : SchedFrameA σ2 σ3 :=
      (inferInstance : SPresInst (schedContextUnbindReply (Z := Unit) (scNameA m p))).pres σ2 ((), σ3)
        (by rw [sp3]; exact rfl)
    have u4 : SPresA (schedContextUnbindYieldFrom (Z := Unit) (scNameA m p)) := by
      unfold schedContextUnbindYieldFrom; spres
    have u5 : SPresA (schedContextSetInactive (Z := Unit) (scNameA m p)) := by
      unfold schedContextSetInactive; spres
    have f4 : SchedFrameA σ3 σ4 := u4 σ3 ((), σ4) m4
    have f5 := u5 σ4 ((), updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)) (by rw [sp5]; exact rfl)
    exact PreO.trans f1 (PreO.trans f2 (PreO.trans f3 (PreO.trans f4 f5)))
  have kb23 : L.ksb s3 = L.ksb s2 := w3.1
  have kb03 : L.ksb s3 = L.ksb s := kb23.trans kb02
  have z03 : SSzA σ σ3 := z02.trans z3
  have kb04 : L.ksb s4 = L.ksb s := wr4.1.trans kb03
  have z04 : SSzA σ σ4 := z03.trans (by
    intro r y n h
    have h' := K4.2.1 r
    rw [h] at h'
    generalize e : σ3.kheap r = o at h'
    cases h' with
    | same => exact ⟨y, rfl⟩
    | sc x _ _ _ => exact ⟨x, rfl⟩)
  have wrAll : WritesIn st s s6 (ScFinWA st Z m σ s (L.mem s1 (scWA p 40#u64)) (L.mem s2 (scReplyA p)) i) := by
    refine (((w02.trans w3).trans wr4).trans F6.wr).mono fun b hb => ?_
    rcases hb with ((hb | hb) | hb) | hb
    · rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
    · rcases hb with hb | hb
      · exact Or.inl (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z02 kb02 hb)
      · exact Or.inr (Or.inr (Or.inl hb))
    · rcases hb with hb | hb
      · exact Or.inl (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z03 kb03 hb)
      · exact Or.inr (Or.inr (Or.inr hb))
    · exact Or.inl (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z04 kb04 hb)
  -- the head reply
  have h2s : L.mem s2 (scReplyA p) ≠ 0#u64 → L.mem s2 (scReplyA p) ∈ Rp := fun h => (hrp h).1
  have offT : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      ∀ s' s'', WritesIn st s' s'' (MWrA (st := st) { Z with Q := Q1, R := R1 } m σ4 s4) →
        L.mem s'' (wa t K) = L.mem s' (wa t K) := by
    intro t ht K hK h8 hne s' s'' w
    exact w.mem_eq (field_aligned (J.sr.core.tcbs t ht) hK h8) fun h =>
      J.tcbWord_offMA ht hK hne (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z04 kb04 h)
  have offI : ∀ b, Aligned b → IpcObjWA N E Rp b → L.mem s6 b = L.mem s4 b := fun b al h =>
    F6.wr.mem_eq al fun h' =>
      J.ipc_offMA h (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z04 kb04 h')
  have off34 : ∀ b, Aligned b → IpcObjWA N E Rp b → L.mem s4 b = L.mem s3 b := fun b al h => by
    refine wr4.mem_eq al ?_
    rintro (h' | ⟨h0, h'⟩)
    · exact J.ipc_offMA h (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z03 kb03 h')
    · have hi : i ∈ Z.T := by
        rcases desc4 with ⟨c, -⟩ | ⟨-, hi, -⟩
        · exact absurd c h0
        · exact hi
      rcases h' with (e | e | e) | e
      · exact J.ipc_ne_tcbA hi (K := 256#u64) (by simp) h e.symm
      · exact J.ipc_ne_tcbA hi (K := 264#u64) (by simp) h e.symm
      · exact J.ipc_ne_tcbA hi (K := 272#u64) (by simp) h e.symm
      · exact J.ipc_ne_tcbA hi (K := 3472#u64) (by simp) h e.symm
  have ntf : L.mem s1 (scWA p 40#u64) ≠ 0#u64 →
      L.mem s1 (scWA p 40#u64) ∈ N ∧ L.mem s6 (nScSc (L.mem s1 (scWA p 40#u64))) = 0#u64 := by
    intro h0
    rcases desc2 with ⟨c, -⟩ | ⟨-, qN, z0, -⟩
    · exact absurd c h0
    refine ⟨qN, ?_⟩
    have v : (nScSc (L.mem s1 (scWA p 40#u64))).val = (L.mem s1 (scWA p 40#u64)).val + 32 := by
      have e : ∀ q, nScSc q = Notif.nScA q := fun _ => rfl
      rw [e, Notif.nScA_eq, Notif.nfield_val (J.iplaced.n.ntfn _ qN) (by simp)]; simp
    have al : Aligned (nScSc (L.mem s1 (scWA p 40#u64))) := by
      have e : ∀ q, nScSc q = Notif.nScA q := fun _ => rfl
      rw [e, Notif.nScA_eq]; exact Notif.nfield_aligned (J.iplaced.n.ntfn _ qN) (by simp) (by simp)
    have hw : IpcObjWA N E Rp (nScSc (L.mem s1 (scWA p 40#u64))) := Or.inl ⟨_, qN, by omega, by omega⟩
    rw [offI _ al hw, off34 _ al hw, w3.mem_eq al ?_, z0]
    rintro (h' | ⟨h0', h'⟩)
    · exact J.ipc_offMA hw (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z02 kb02 h')
    · have hr := h2s h0'
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      obtain ⟨-, -, rfit⟩ := J.iplaced.e.rep _ hr
      have vr : (rNextA (L.mem s2 (scReplyA p))).val = (L.mem s2 (scReplyA p)).val + 16 := by
        have e : rNextA (L.mem s2 (scReplyA p)) = wa (L.mem s2 (scReplyA p)) layout.reply.NEXT := by
          unfold rNextA; rfl
        rw [e, wa_valm, n16]; exact Nat.mod_eq_of_lt (by omega)
      have := J.iplaced.nr _ qN _ hr
      have := congrArg (fun w : U64 => w.val) h'
      simp only [v, vr] at this
      omega
  have rp : L.mem s2 (scReplyA p) ≠ 0#u64 →
      L.mem s2 (scReplyA p) ∈ Rp ∧ L.mem s6 (rNextA (L.mem s2 (scReplyA p))) = 0#u64 := by
    intro h0
    refine ⟨h2s h0, ?_⟩
    rw [offI _ (hrp h0).2.2.1 (hrp h0).2.2.2, off34 _ (hrp h0).2.2.1 (hrp h0).2.2.2]
    exact (hrp h0).2.1
  have yT : i ≠ 0#u64 → i ∈ Z.T ∧ L.mem s6 (wa i 256#u64) = 0#u64 ∧
      (L.mem s6 (wa i 264#u64)).bv = Fl4SpecA64.messageInfoToData ⟨Fl4SpecA64.natToLen 1, 0, 0, 0⟩ := by
    intro h0
    rcases desc4 with ⟨c, -⟩ | ⟨-, hi, -, d, -, v0, v1, -⟩
    · exact absurd c h0
    exact ⟨hi, by rw [offT i hi 256#u64 (by simp) (by simp) (by simp) s4 s6 F6.wr]; exact v0,
      by rw [offT i hi 264#u64 (by simp) (by simp) (by simp) s4 s6 F6.wr]; exact v1⟩
  obtain ⟨d, done, v272⟩ : ∃ d : Fl4SpecA64.Data,
      (i ≠ 0#u64 → (∀ r, r ≠ scNameA m p → r ≠ specPtr i → σ4.kheap r = σ3.kheap r) ∧
        ∀ x, σ3.kheap (specPtr i) = some (.tcb x) → σ4.kheap (specPtr i) = some (.tcb (yieldDoneA x d))) ∧
      (i ≠ 0#u64 → (L.mem s6 (wa i 272#u64)).bv = d) := by
    rcases desc4 with ⟨c, -⟩ | ⟨-, hi, far, d, done, -, -, v2⟩
    · exact ⟨0, fun h => absurd c h, fun h => absurd c h⟩
    · exact ⟨d, fun _ => ⟨far, done⟩,
        fun _ => by rw [offT i hi 272#u64 (by simp) (by simp) (by simp) s4 s6 F6.wr]; exact v2⟩
  -- the spec objects
  have rep1 := unbindAllTcbs_repA hk m1
  have K1 := F1.keep
  have e5 : ∀ r, r ≠ scNameA m p → (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = σ4.kheap r :=
    fun r h => by rw [updKSc_kheap, Function.update_of_ne h]
  have ne5 : ∀ r o, σ4.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → r ≠ scNameA m p :=
    fun r o h hn e => by rw [e, hk4] at h; cases h; exact hn _ _ rfl
  have o2 : ∀ r o, σ1.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → (∀ z, o ≠ .notification z) →
      σ2.kheap r = some o := by
    intro r o h hs hnn
    rcases desc2 with ⟨-, e⟩ | ⟨-, -, -, xn, hxn, e⟩
    · rw [e]; exact h
    · have a : r ≠ scNameA m p := fun e => by
        obtain ⟨y, hy, -⟩ := rep1 _ _ _ hk
        rw [e, hy] at h; cases h; exact hs _ _ rfl
      have b : r ≠ specPtr (L.mem s1 (scWA p 40#u64)) := fun e => by rw [e, hxn] at h; cases h; exact hnn _ rfl
      rw [e]
      unfold scNtfnLinkStA
      rw [updKSc_kheap, Function.update_of_ne a, updKSc_kheap, Function.update_of_ne b]; exact h
  have tcbE : ∀ r z, σ.kheap r = some (.tcb z) → ∃ y o,
      (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = some (.tcb y) ∧
      ((i ≠ 0#u64 ∧ r = specPtr i → y = { yieldDoneA z d with tcbSchedContext := o }) ∧
        (¬ (i ≠ 0#u64 ∧ r = specPtr i) → y = { z with tcbSchedContext := o })) := by
    intro r z h
    obtain ⟨y1, h1, o, e1⟩ := K1.tcb r z h
    have h2 := o2 r _ h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
    have h3 := desc3.1 r _ h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
    by_cases c : i ≠ 0#u64 ∧ r = specPtr i
    · have h4 := (done c.1).2 y1 (by rw [← c.2]; exact h3)
      rw [← c.2] at h4
      have a := ne5 r _ h4 (fun _ _ e => by cases e)
      refine ⟨_, o, (e5 r a).trans h4, fun _ => ?_, fun n => absurd c n⟩
      rw [e1]; rfl
    · have h4 : σ4.kheap r = some (.tcb y1) := by
        rcases desc4 with ⟨-, e⟩ | ⟨h0, -⟩
        · rw [e]; exact h3
        · have a : r ≠ scNameA m p := fun e => by rw [e, hk3] at h3; cases h3
          rw [(done h0).1 r a (fun e => c ⟨h0, e⟩)]; exact h3
      have a := ne5 r _ h4 (fun _ _ e => by cases e)
      exact ⟨y1, o, (e5 r a).trans h4, fun c' => absurd c' c, fun _ => e1⟩
  have keep45 : ∀ r o, σ3.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → (∀ z, o ≠ .tcb z) →
      (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = some o := by
    intro r o h hs ht
    have h4 : σ4.kheap r = some o := by
      rcases desc4 with ⟨-, e⟩ | ⟨h0, hi, -⟩
      · rw [e]; exact h
      · have a : r ≠ scNameA m p := fun e => by rw [e, hk3] at h; cases h; exact hs _ _ rfl
        obtain ⟨z, hz, -⟩ := J.sr.sch.tcb i hi
        obtain ⟨y, hy, -⟩ := Y03.tcb _ _ hz
        have b : r ≠ specPtr i := fun e => by rw [e, hy] at h; cases h; exact ht _ rfl
        rw [(done h0).1 r a b]; exact h
    rw [e5 r (ne5 r o h4 hs)]; exact h4
  have epE : ∀ r z, σ.kheap r = some (.endpoint z) →
      (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = some (.endpoint z) := by
    intro r z h
    have h1 := K1.obj r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    have h2 := o2 r _ h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
    have h3 := desc3.1 r _ h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
    exact keep45 r _ h3 (fun _ _ e => by cases e) (fun _ e => by cases e)
  have ntE : ∀ r z, σ.kheap r = some (.notification z) → ∃ o,
      (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r =
        some (.notification { z with ntfnSc := o }) ∧
      (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ r = specPtr (L.mem s1 (scWA p 40#u64)) → o = none) ∧
      (¬ (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ r = specPtr (L.mem s1 (scWA p 40#u64))) → o = z.ntfnSc) := by
    intro r z h
    have h1 := K1.obj r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    have done2 : ∀ w : Notification, σ2.kheap r = some (.notification w) →
        (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = some (.notification w) := by
      intro w h2
      have h3 := desc3.1 r _ h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
      exact keep45 r _ h3 (fun _ _ e => by cases e) (fun _ e => by cases e)
    by_cases c : L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ r = specPtr (L.mem s1 (scWA p 40#u64))
    · rcases desc2 with ⟨c0, -⟩ | ⟨-, -, -, xn, hxn, e⟩
      · exact absurd c0 c.1
      have : xn = z := by
        rw [← c.2, h1] at hxn
        cases hxn; rfl
      subst this
      have a : r ≠ scNameA m p := fun e' => by
        obtain ⟨y, hy, -⟩ := rep1 _ _ _ hk
        rw [e', hy] at h1; cases h1
      refine ⟨none, done2 _ ?_, fun _ => rfl, fun n => absurd c n⟩
      rw [e]
      unfold scNtfnLinkStA
      rw [updKSc_kheap, Function.update_of_ne a, updKSc_kheap, ← c.2, Function.update_self]
      rfl
    · refine ⟨z.ntfnSc, done2 _ ?_, fun c' => absurd c' c, fun _ => rfl⟩
      rcases desc2 with ⟨-, e⟩ | ⟨h0, -, -, xn, -, e⟩
      · rw [e]; exact h1
      · have a : r ≠ scNameA m p := fun e' => by
          obtain ⟨y, hy, -⟩ := rep1 _ _ _ hk
          rw [e', hy] at h1; cases h1
        rw [e]
        unfold scNtfnLinkStA
        rw [updKSc_kheap, Function.update_of_ne a, updKSc_kheap, Function.update_of_ne (fun e' => c ⟨h0, e'⟩)]
        exact h1
  have reE : ∀ r z, σ.kheap r = some (.reply z) → ∃ o,
      (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = some (.reply { z with replySc := o }) ∧
      (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p)) → o = none) ∧
      (¬ (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p))) → o = z.replySc) := by
    intro r z h
    have h1 := K1.obj r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    have h2 := o2 r _ h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
    obtain ⟨o, h3, a, b⟩ := desc3.2.1 r z h2
    exact ⟨o, keep45 r _ h3 (fun _ _ e => by cases e) (fun _ e => by cases e), a, b⟩
  have scE : ∀ r y n, σ.kheap r = some (.schedContext y n) → ∃ y',
      (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)).kheap r = some (.schedContext y' n) ∧
      (r = scNameA m p → y'.scReplies = []) ∧ (r ≠ scNameA m p → y'.scReplies = y.scReplies) := by
    intro r y n h
    obtain ⟨y1, h1, e1⟩ := rep1 r y n h
    obtain ⟨y2, h2, e2⟩ : ∃ y2, σ2.kheap r = some (.schedContext y2 n) ∧ y2.scReplies = y1.scReplies := by
      rcases desc2 with ⟨-, e⟩ | ⟨-, -, -, xn, hxn, e⟩
      · exact ⟨y1, by rw [e]; exact h1, rfl⟩
      · have b : r ≠ specPtr (L.mem s1 (scWA p 40#u64)) := fun e' => by rw [e', hxn] at h1; cases h1
        by_cases a : r = scNameA m p
        · subst a
          rw [h1] at hk1
          have : y1 = x1 ∧ n = n1 := by
            obtain ⟨u, hu, -⟩ := rep1 _ _ _ hk
            cases hk1; exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := this
          refine ⟨{ y1 with scNtfn := none }, ?_, rfl⟩
          rw [e]
          unfold scNtfnLinkStA
          rw [updKSc_kheap, Function.update_self]
          rfl
        · refine ⟨y1, ?_, rfl⟩
          rw [e]
          unfold scNtfnLinkStA
          rw [updKSc_kheap, Function.update_of_ne a, updKSc_kheap, Function.update_of_ne b]
          exact h1
    obtain ⟨y3, h3, a3, b3⟩ := desc3.2.2 r y2 n h2
    by_cases c : r = scNameA m p
    · subst c
      rw [hk3] at h3
      cases h3
      have e4 : x4.scReplies = x3.scReplies := by
        have h' := K4.2.1 (scNameA m p)
        rw [hk3, hk4] at h'
        cases h' with
        | same => rfl
        | sc _ _ _ q => exact q.2.1
      refine ⟨inactScA x4, by rw [updKSc_kheap, Function.update_self], fun _ => ?_, fun c => absurd rfl c⟩
      show x4.scReplies = []
      rw [e4]; exact a3 rfl
    · have h4 : ∃ y4, σ4.kheap r = some (.schedContext y4 n) ∧ y4.scReplies = y3.scReplies := by
        have h' := K4.2.1 r
        rw [h3] at h'
        generalize e : σ4.kheap r = o at h'
        cases h' with
        | same => exact ⟨y3, rfl, rfl⟩
        | sc _ z _ q => exact ⟨z, rfl, q.2.1⟩
      obtain ⟨y4, h4, e4⟩ := h4
      exact ⟨y4, (e5 r c).trans h4, fun c' => absurd c' c, fun _ => e4.trans ((b3 c).trans (e2.trans e1))⟩
  -- MCP and yield across `set_inactive`
  have words6 : ∀ t ∈ Z.T, ∀ K : U64, K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3456#u64 →
      L.mem s6 (wa t K) = L.mem s4 (wa t K) := by
    intro t ht K hK
    rcases hK with rfl | rfl | rfl <;> exact offT t ht _ (by simp) (by simp) (by simp) s4 s6 F6.wr
  obtain ⟨M6, R6⟩ := yieldFrameA (mem' := L.mem s6) (σ' := updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1))
    M4 R4 (fun t ht => ⟨words6 t ht _ (Or.inl rfl), words6 t ht _ (Or.inr (Or.inr rfl))⟩)
    (fun t ht => words6 t ht _ (Or.inr (Or.inl rfl)))
    (fun t _ z hz => ⟨z, (e5 _ (ne5 _ _ hz (fun _ _ e => by cases e))).trans hz, rfl, rfl, rfl⟩)
    (fun c hc => by
      obtain ⟨z, k, hz, -⟩ := H4.scr.sc c hc
      by_cases e : scNameA m c = scNameA m p
      · rw [e] at hz ⊢
        rw [hk4] at hz; cases hz
        exact ⟨x4, n1, inactScA x4, hk4, by rw [updKSc_kheap, Function.update_self], rfl⟩
      · exact ⟨z, k, z, hz, (e5 _ e).trans hz, rfl⟩)
  have END : ScFinEndA st Z N Rp m s s6 σ (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)) p
      (L.mem s1 (scWA p 40#u64)) (L.mem s2 (scReplyA p)) i d := by
    refine ⟨wrAll, ntf, rp, ?_, fun h0 => ⟨(yT h0).1, (yT h0).2.1, (yT h0).2.2, v272 h0⟩, tcbE, epE, ntE, reE, scE,
      M6, R6⟩
    obtain ⟨y1, h1, e1⟩ := rep1 _ _ _ hk
    refine ⟨xs, ns, hk, ?_⟩
    have e2 : x2.scReplies = xs.scReplies := by
      rcases desc2 with ⟨-, e⟩ | ⟨-, -, -, xn, hxn, e⟩
      · rw [e, h1] at hk2
        cases hk2; exact e1
      · have h2 := hk2
        rw [e] at h2
        unfold scNtfnLinkStA at h2
        rw [updKSc_kheap, Function.update_self] at h2
        rw [h1] at hk1
        cases h2
        cases hk1
        exact e1
    rw [← e2]; exact hhead
  refine (WP.spec_ok _).2 ⟨rfl, ea2.trans ea1, σ1, σ2, σ3, σ4, _, Q1, R1, ?_, ?_, ?_, ?_, ?_, H5, L4.inactScA hk4 hni',
    ?_, F5, _, _, _, _, END⟩
  · rw [← hnm]; exact m1
  · rw [← hnm]; exact m2
  · rw [← hnm, sp3]; exact rfl
  · rw [← hnm]; exact m4
  · rw [← hnm, sp5]; exact rfl
  · intro u c
    have n1' : NoSwA σ1 := S1.ns J.noSwitch
    have e2 : σ2.schedulerAction = σ1.schedulerAction := by rw [K2.1]
    have e4 : σ4.schedulerAction = σ3.schedulerAction := by rw [K4.1]
    exact n1' u (by rw [← e2, ← L3.2, ← e4]; exact c)

end

end

end Fl4ProofsA64.P3
