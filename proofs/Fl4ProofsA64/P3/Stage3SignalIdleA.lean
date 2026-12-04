/-
P3 (aarch64, A64-P3 Stage 3, Lift 2): **`send_signal` on the arms that wake no thread, at the record**: an idle
notification whose bound TCB (if any) is not receiving and runs no VCPU, or an active one.

* `NObjW`: the words of one notification object; **`send_signal_quietA`**: in these arms FL4 writes only them, and the
  spec only makes `n` active.
* **`JStage3A.of_ntfnQuietA`**: the record across that step (`Stage3IpcGlueA`'s `of_ipcStepA`).
* **`JSyscallA.signalQuietA`**: `decode_invocation` on a Notification send cap at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hc`, `hmb`, `hmax`, `htu`.
New module.
-/
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SignalFootA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.IpcScGlueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A terminating triple names its result. -/
theorem exists_of_specA {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ x, m = ok x ∧ P x := by
  revert h
  cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- The words of the notification object at `n` (its five fields). -/
def NObjW (n b : U64) : Prop := n.val ≤ b.val ∧ b.val < n.val + 40

/-- The arms of `send_signal` that wake no thread. -/
def QuietSigA (σ : State Unit) (x : Notification) : Prop :=
  (x.ntfnObj = .idleNtfn ∧ ∀ t, x.ntfnBoundTcb = some t →
      ∃ y, σ.kheap t = some (.tcb y) ∧ receiveBlocked y.tcbState = false ∧ y.tcbState ≠ .ext .runningVM) ∨
    ∃ b0, x.ntfnObj = .activeNtfn b0

/-- The notification after a quiet signal. -/
def quietNtfnA (x : Notification) (b : Badge) : Notification :=
  ntfnObjUpdate (fun _ => .activeNtfn b) x

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {N T : Set U64}

/-- **A quiet `send_signal`** (module docstring). -/
theorem send_signal_quietA (hP : NPlaced T N) (s : S) (a : A) (σ : State Unit)
    (hR : NtfnStateRel N T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hq : QuietSigA σ x) (badge : U64) :
    notification.send_signal st ar s a n badge ⦃ r =>
      r.2 = a ∧ ∃ b : Badge,
        sendSignal (Z := Unit) (specPtr n) badge.bv σ =
          ({((), updK σ (specPtr n) (.notification (quietNtfnA x b)))}, False) ∧
        NtfnStateRel N T (L.mem r.1) (updK σ (specPtr n) (.notification (quietNtfnA x b))) ∧
        WritesIn st s r.1 (NObjW n) ⦄ := by
  have hx := hR.at_ntfn hn hk
  have hna := hP.ntfn n hn
  have eAl : Aligned (epTSA n) ∧ NObjW n (epTSA n) := by
    rw [epTSA_eq]
    refine ⟨nfield_aligned hna (by simp) (by simp), ?_⟩
    unfold NObjW
    rw [nfield_val hna (by simp)]; simp
  have bAl : Aligned (nBadgeA n) ∧ NObjW n (nBadgeA n) := by
    rw [nBadgeA_eq]
    refine ⟨nfield_aligned hna (by simp) (by simp), ?_⟩
    unfold NObjW
    rw [nfield_val hna (by simp)]; simp
  have w1 : ∀ (s : S) (v : U64), WritesIn st s (L.wr s (nBadgeA n) v) (NObjW n) := fun s v =>
    (writesIn_wr bAl.1).mono fun _ h => h ▸ bAl.2
  have w2 : ∀ (s : S) (v : U64), WritesIn st s (L.wr s (epTSA n) v) (NObjW n) := fun s v =>
    (writesIn_wr eAl.1).mono fun _ h => h ▸ eAl.2
  have w12 : ∀ (v v' : U64), WritesIn st s (L.wr (L.wr s (epTSA n) v) (nBadgeA n) v') (NObjW n) := fun v v' =>
    ((w2 s v).trans (w1 _ v')).mono fun _ h => by rcases h with h | h <;> exact h
  rcases hq with ⟨hidle, hb⟩ | ⟨b0, hact⟩
  · cases hbt0 : x.ntfnBoundTcb with
    | none =>
      have h0 : L.mem s (nBoundA n) = 0#u64 := optRef_none (hx.bound ▸ hbt0)
      unfold notification.send_signal
      step with obj.Ntfn.state.spec as ⟨v, hv⟩
      have : v = obj.NTFN_IDLE := by rw [hv]; exact stOf_idle hx.obj hidle
      simp only [this, ↓reduceIte]
      step with obj.Ntfn.bound_tcb.val as ⟨i, ei⟩
      step with obj.Tcb.is_null.spec as ⟨b, eb⟩
      simp only [eb, ei, show ntfnBtA n = nBoundA n from rfl, h0, decide_true, ↓reduceIte]
      step
      subst s1_post
      obtain ⟨hR', -⟩ := set_active_rel hP hR hn hk hidle badge
      exact ⟨badge.bv, sendSignal_activate hk hidle (Or.inl hbt0) badge.bv, hR', w12 _ _⟩
    | some t =>
      obtain ⟨tcb, hkt, hrb, hvm⟩ := hb t hbt0
      obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hbt0)
      have hbT := hx.bound_mem hb0
      have hy := hR.at_tcb hbT (hbt ▸ hkt)
      have hns : L.mem s (stA (L.mem s (nBoundA n))) ≠ sched.TS_BLOCKED_ON_RECV := by
        intro e
        have h3 := hy.st
        rw [e, tsVals.2.2.1] at h3
        revert hrb h3
        cases tcb.tcbState with
        | ext e => cases e <;> simp [tsCode]
        | _ => simp [tsCode, receiveBlocked]
      have hnvm : L.mem s (stA (L.mem s (nBoundA n))) ≠ sched.TS_RUNNING_VM := by
        intro e
        have h3 := hy.st
        rw [e] at h3
        simp only [sched.TS_RUNNING_VM] at h3
        cases hst : tcb.tcbState with
        | ext e => cases e; exact hvm hst
        | _ => simp_all [tsCode]
      unfold notification.send_signal
      step with obj.Ntfn.state.spec as ⟨v, hv⟩
      have : v = obj.NTFN_IDLE := by rw [hv]; exact stOf_idle hx.obj hidle
      simp only [this, ↓reduceIte]
      step with obj.Ntfn.bound_tcb.val as ⟨i, ei⟩
      step with obj.Tcb.is_null.spec as ⟨b, eb⟩
      simp only [eb, ei, show ntfnBtA n = nBoundA n from rfl, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with obj.Tcb.state.spec as ⟨i1, ei1⟩
      simp only [ei1, ei, show ntfnBtA n = nBoundA n from rfl, hns, hnvm, ↓reduceIte]
      step
      subst s1_post
      obtain ⟨hR', -⟩ := set_active_rel hP hR hn hk hidle badge
      have hst' : L.mem (L.wr (L.wr s (epTSA n)
          ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) (nBadgeA n) badge)
          (stA (L.mem s (nBoundA n))) = L.mem s (stA (L.mem s (nBoundA n))) := by
        have h1 := nwr_wr (L := L) hP (K := 8#u64) hn (by simp) (by simp) s
          ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))
        rw [← epTSA_eq] at h1
        have h2 := nwr_wr (L := L) hP (K := 16#u64) hn (by simp) (by simp)
          (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) badge
        rw [← nBadgeA_eq] at h2
        exact ((h1.trans h2).tcb _ hbT).1.st
      step with obj.Tcb.state.spec as ⟨vm_state, hvs⟩
      simp only [hvs, hst', hnvm, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
      exact ⟨trivial, badge.bv, sendSignal_activate hk hidle (Or.inr ⟨t, tcb, hbt0, hkt, hrb⟩) badge.bv, hR', w12 _ _⟩
  · have hb0 : (L.mem s (nBadgeA n)).bv = b0 := by
      have := hx.obj; rw [hact] at this; exact this.2.2
    unfold notification.send_signal
    step with obj.Ntfn.state.spec as ⟨v, hv⟩
    have : v = obj.NTFN_ACTIVE := by rw [hv]; exact stOf_active hx.obj hact
    simp only [this, ntfn_consts.1, ntfn_consts.2.1, ntfn_consts.2.2]
    simp only [show (2#u64 : U64) ≠ 0#u64 by decide, show (2#u64 : U64) ≠ 1#u64 by decide, ↓reduceIte]
    step
    step
    step
    subst s1_post
    obtain ⟨hR', -⟩ := set_badge_rel hP hR hn hk hact b
    have e : b.bv = combineNtfnBadges badge.bv b0 := by
      have h := b_post1
      rw [i_post] at h
      exact h.trans ((BitVec.or_comm _ _).trans (congrArg (badge.bv ||| ·) hb0))
    rw [e] at hR'
    exact ⟨_, sendSignal_active_eq hk hact badge.bv, hR', w1 _ _⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 1000000 in
/-- **What a write of a notification object keeps**, before the P1 facts at the end state. -/
theorem JStage3A.ntfnObj_factsA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : ∀ q, x.ntfnObj ≠ .waitingNtfn q) {x' : Notification} (hsub : x'.ntfnObj.ntfnQueue = [])
    (hbt : x'.ntfnBoundTcb = x.ntfnBoundTcb) (hsc : x'.ntfnSc = x.ntfnSc)
    (w : WritesIn st s s' (NObjW p))
    (R' : NtfnStateRel N Z.T (L.mem s') (updK σ (specPtr p) (.notification x'))) :
    (∃ Q Rl, SchedSRA st { Z with Q := Q, R := Rl } m κ s' (updK σ (specPtr p) (.notification x'))) ∧
    SpecSchedA σ (updK σ (specPtr p) (.notification x')) ∧ SSzA σ (updK σ (specPtr p) (.notification x')) ∧
    QKeepA σ (updK σ (specPtr p) (.notification x')) ∧
    EpStateRel Z.T E Rp Bf (L.mem s') (updK σ (specPtr p) (.notification x')) ∧
    ReplyStackRelA (L.mem s') Rp Z.C (updK σ (specPtr p) (.notification x')) (scNameA m) stack ∧
    IpcKeepA σ (updK σ (specPtr p) (.notification x')) ∧
    (∀ t ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → L.mem s' (wa t O) = L.mem s (wa t O)) ∧
    SInvXA (updK σ (specPtr p) (.notification x')) m n ∧ SIdleA (updK σ (specPtr p) (.notification x')) m n ∧
    BlkQueuedA Z.T E N (L.mem s') (updK σ (specPtr p) (.notification x')) ∧
    SchedValidA (updK σ (specPtr p) (.notification x')) := by
  set o : KernelObject := .notification x' with ho
  set σ' := updK σ (specPtr p) o with hσ'
  have P := J.iplaced
  have pH : H p = some .ntfn := J.utIpc.ntfn p hp
  have same : ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q := fun q e => by
    rw [hσ', updK_kheap, Function.update_of_ne e]
  have atp : σ'.kheap (specPtr p) = some o := by rw [hσ', updK_kheap, Function.update_self]
  have keepK : ∀ q ob, σ.kheap q = some ob → (∀ y, ob ≠ .notification y) → σ'.kheap q = some ob :=
    fun q ob h ne => by
      rw [same q fun e => by rw [e, hk] at h; exact ne x (Option.some.inj h).symm]
      exact h
  have backK : ∀ q ob, σ'.kheap q = some ob → (∀ y, ob ≠ .notification y) → σ.kheap q = some ob :=
    fun q ob h ne => by
      by_cases e : q = specPtr p
      · rw [e, atp] at h
        exact absurd (Option.some.inj h).symm (ne _)
      · rwa [same q e] at h
  have inP : ∀ b : U64, NObjW p b → p.val ≤ b.val ∧ b.val < p.val + 64 := fun b h => ⟨h.1, by unfold NObjW at h; omega⟩
  have HS : SpecSchedA σ σ' :=
    { kh := fun q => by
        by_cases e : q = specPtr p
        · exact Or.inr (Or.inr ⟨_, _, e ▸ hk, e ▸ atp, Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)⟩)
        · exact Or.inl (same q e)
      irqS := rfl
      irqN := rfl
      asid := rfl
      vcur := rfl
      cdt := rfl
      orig := rfl }
  have SSz : SSzA σ σ' := fun q y k h => ⟨y, backK q _ h (fun _ e => by cases e)⟩
  have step : NtfnStep σ σ' := NtfnStep.ntfn hk hbt hsc
  have noE : NoBlockE σ σ' := fun q y z hy hz => by
    have e := backK q _ hz (fun _ e => by cases e)
    rw [hy] at e
    cases e
    exact Or.inl ⟨rfl, id⟩
  have ops := (ipcSchedOpsA (st := st) (ar := ar) (κ := κ) P J.ipcPlace hc hmb hmax htu).1
  have wW : WritesIn st s s' (NWrite N Z.T) := w.mono fun b h => Or.inl ⟨p, hp, h⟩
  obtain ⟨Q, Rl, sr⟩ := ops.stable s s' σ σ' ⟨Z.Q, Z.R, J.sr⟩ wW step noE
  -- words off the notification object
  have off : ∀ b : U64, Aligned b → ¬ (p.val ≤ b.val ∧ b.val < p.val + 64) → L.mem s' b = L.mem s b :=
    fun b hb h => w.mem_eq hb fun c => h (inP b c)
  have tcbW : ∀ t ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → L.mem s' (wa t O) = L.mem s (wa t O) :=
    fun t ht O h1 h2 => by
      have hta := J.sr.core.tcbs t ht
      have hfit := hta.fits
      have hv : (wa t O).val = t.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have := P.n.disj p hp t ht
      exact off _ (field_aligned hta h1 h2) (by omega)
  have fe : FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb fun h => ?_
    rcases hf with ⟨e, he, h1⟩ | ⟨r, hr, h1⟩ | ⟨t, ht, h1⟩ | h1
    · have := P.ne p hp e he; omega
    · have := P.nr p hp r hr; omega
    · have := P.n.disj p hp t ht
      have hfit := (J.sr.core.tcbs t ht).fits
      have : t.val ≤ b.val ∧ b.val < t.val + 4096 := by
        rcases h1 with h1 | h1
        · unfold Endp.TF TOffN at h1
          omega
        · unfold TL at h1
          omega
      omega
    · have := P.nb p hp b h1; omega
  have kv : Endp.KView σ σ' := by
    refine ⟨fun q y h => keepK q _ h (fun _ e => by cases e), fun q y h => ⟨y, keepK q _ h (fun _ e => by cases e), rfl⟩,
      fun q y h => ⟨y, keepK q _ h (fun _ e => by cases e), rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame P.e fe kv
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ y k h => ⟨y, k, keepK _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backK _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := P.e.rep r hr
    have dis := P.nr p hp r hr
    have key : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact off _ (by unfold Aligned; rw [hv]; omega) (by omega)
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have K : IpcKeepA σ σ' := IpcKeepA.of_objs (fun q y h => keepK q _ h (fun _ e => by cases e))
    (fun q y k h => keepK q _ h (fun _ e => by cases e)) (fun q y k h => backK q _ h (fun _ e => by cases e))
  have sinv : SInvXA σ' m n := by
    have same' : SchedSameA σ σ' :=
      { kh := fun q ko hko => by
          have ne : ∀ y, ko ≠ .notification y := fun y e => by
            rcases hko with ⟨_, e'⟩ | ⟨_, _, e'⟩ <;> rw [e] at e' <;> cases e'
          exact ⟨fun h => backK q ko h ne, fun h => keepK q ko h ne⟩
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        time := rfl
        cons := rfl }
    refine J.sinv.of_spec same' rfl ?_
    have I := J.sinv.irqN
    have capK : ∀ q ob b a', σ'.kheap q = some ob → capOf ob b = some a' →
        σ.kheap q = some ob := fun q ob b a' h hc' => by
      refine backK q ob h fun y e => ?_
      subst e
      cases hc'
    refine ⟨?_, fun irq hi ob b a' h hc' => ?_, fun q ob b a' h hc' => ?_⟩
    · have ct : ∀ k q, capTableAt k q σ' ↔ capTableAt k q σ := fun k q => by
        unfold capTableAt
        by_cases e : q = specPtr p
        · rw [e, atp, hk]
          constructor <;> rintro ⟨cs, h, -⟩ <;> simp [ho] at h
        · rw [same q e]
      obtain ⟨⟨inj, tab⟩, dom⟩ := I.node
      exact ⟨⟨inj, fun irq h => (ct _ _).2 (tab irq h)⟩, fun irq h k c => dom irq h k ((ct _ _).1 c)⟩
    · exact I.slot irq hi ob b a' (capK _ _ _ _ h hc') hc'
    · exact I.ref q ob b a' (capK _ _ _ _ h hc') hc'
  have idleVt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
    intro c hc
    obtain ⟨y, hy, -⟩ := J.sidle.f3 c hc
    exact idleVtSameA (by rw [hy]; exact keepK _ _ hy (fun _ e => by cases e)) (J.sidle.idleSlot c hc)
      (J.sidle.idleBound c hc)
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hc' => by
        obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
        exact ⟨y, keepK _ _ hy (fun _ e => by cases e), hs⟩
      f4 := fun y k h => J.sidle.f4 y k (backK _ _ h (fun _ e => by cases e))
      f5 := fun q y k h => J.sidle.f5 q y k (backK _ _ h (fun _ e => by cases e))
      f6 := J.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr p
        · rw [e, atp, hk]
        · rw [same _ e]
      f7 := fun y k h => J.sidle.f7 y k (backK _ _ h (fun _ e => by cases e))
      idleSlot := fun c hc => (idleVt c hc).1
      idleBound := fun c hc => (idleVt c hc).2 }
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    have tb : ∀ t ∈ Z.T, L.mem s' (tBlockA t) = L.mem s (tBlockA t) := fun t ht => by
      rw [show tBlockA t = wa t 3336#u64 from rfl]
      exact tcbW t ht _ (by simp) (by simp)
    refine ⟨fun t ht y h e hb => ?_, fun t ht y h q hb => ?_⟩
    · obtain ⟨c, z, hz, hm⟩ := J.blkQ.ep t ht y (backK _ _ h (fun _ e => by cases e)) e hb
      exact ⟨by rw [tb t ht]; exact c, z, keepK _ _ hz (fun _ e => by cases e), hm⟩
    · obtain ⟨c, z, l, hz, hl, hm⟩ := J.blkQ.ntfn t ht y (backK _ _ h (fun _ e => by cases e)) q hb
      have ne : q ≠ specPtr p := fun e => by
        rw [e, hk] at hz
        cases hz
        exact hq l hl
      exact ⟨by rw [tb t ht]; exact c, z, l, by rw [same q ne]; exact hz, hl, hm⟩
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q y k h => keepK q _ h (fun _ e => by cases e))
    (fun t y h => ⟨y, keepK t _ h (fun _ e => by cases e), rfl⟩)
    (fun t y h => ⟨y, backK t _ h (fun _ e => by cases e), rfl, rfl⟩)
  exact ⟨⟨Q, Rl, sr⟩, HS, SSz, QKeepA.upd hk (QObjA.ofNtfn (hsub ▸ List.nil_sublist _)), ep, reply, K, tcbW, sinv,
    sidle, blkQ, sv⟩

set_option maxHeartbeats 1000000 in
/-- `of_ntfnQuietA` for any new notification object with an empty queue. -/
theorem JStage3A.of_ntfnObjA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : ∀ q, x.ntfnObj ≠ .waitingNtfn q) {x' : Notification} (hsub : x'.ntfnObj.ntfnQueue = [])
    (hbt : x'.ntfnBoundTcb = x.ntfnBoundTcb) (hsc : x'.ntfnSc = x.ntfnSc)
    (w : WritesIn st s s' (NObjW p))
    (R' : NtfnStateRel N Z.T (L.mem s') (updK σ (specPtr p) (.notification x')))
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (rv : RunVcpuInv st Z.T s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' (updK σ (specPtr p) (.notification x')) m) :
    ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a (updK σ (specPtr p) (.notification x')) m := by
  obtain ⟨⟨Q, Rl, sr⟩, HS, SSz, Qk, ep, reply, K, tcbW, sinv, sidle, blkQ, sv⟩ :=
    J.ntfnObj_factsA hc hmb hmax htu hp hk hq hsub hbt hsc w R'
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    w.mono fun b h => Or.inr (Or.inl ⟨p, hp, h.1, by unfold NObjW at h; omega⟩)
  refine ⟨Q, Rl, ?_⟩
  exact J.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qk rfl (fun _ _ => rfl)
    bxi sysl symL userOK j7 sr ep R' reply K
    (fun t ht O h h8 => tcbW t ht O (by omega) h8)
    sinv sidle rv blkQ sv

set_option maxHeartbeats 1000000 in
/-- **The record across a quiet signal** (module docstring). -/
theorem JStage3A.of_ntfnQuietA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : ∀ q, x.ntfnObj ≠ .waitingNtfn q) (b : Badge)
    (w : WritesIn st s s' (NObjW p))
    (R' : NtfnStateRel N Z.T (L.mem s') (updK σ (specPtr p) (.notification (quietNtfnA x b))))
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (rv : RunVcpuInv st Z.T s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' (updK σ (specPtr p) (.notification (quietNtfnA x b))) m) :
    ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a (updK σ (specPtr p) (.notification (quietNtfnA x b))) m :=
  JStage3A.of_ntfnObjA J hc hmb hmax htu hp hk hq (x' := quietNtfnA x b) rfl rfl rfl w R' bxi rv sysl symL userOK j7

set_option maxHeartbeats 2000000 in
/-- **Notification send, quiet arms, at a syscall entry** (module docstring). -/
theorem JSyscallA.signalQuietA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : QuietSigA σ x) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendSignal (Z := Unit) (specPtr p) badge.bv σ1 = ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      (Sched.BodyOKA σ2 m ∧ σ2.curThread = σ.curThread) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  have hq1 : QuietSigA σ1 x := by
    rcases hq with ⟨hi, hb⟩ | h
    · refine Or.inl ⟨hi, fun t ht => ?_⟩
      obtain ⟨y, hy, h1, h2⟩ := hb t ht
      by_cases e : t = σ.curThread
      · exact ⟨{ xc with tcbState := .restart }, by rw [hσ1, e]; simp [stUpdA, setObjA], rfl, by simp⟩
      · exact ⟨y, by rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne e]; exact hy, h1, h2⟩
    · exact Or.inr h
  have hnw : ∀ q, x.ntfnObj ≠ .waitingNtfn q := fun q e => by
    rcases hq with ⟨hi, -⟩ | ⟨b0, hb⟩
    · rw [hi] at e; cases e
    · rw [hb] at e; cases e
  have body := send_signal_quietA (st := st) (ar := ar) J1.iplaced.n s1 a σ1 J1.ntfn hp hk1 hq1 badge
  obtain ⟨⟨s2, a2⟩, eb, ha2, b, hspec, R2, w⟩ := exists_of_specA body
  simp only at ha2 eb R2 w
  subst ha2
  have hdec : syscall.decode_invocation st ar s a2 lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (.Ok (), s2, a2) := by
    rw [hcap, decodeNotification_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, hst]
    rw [show notification.send_signal st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a2 p badge = ok (s2, a2)
      from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updK σ1 (specPtr p) (.notification (quietNtfnA x b))) m
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := F
  have pH : H p = some .ntfn := J1.utIpc.ntfn p hp
  have pNt : p ∈ H.ntfns := pH
  have rv1 : RunVcpuInv st H.tcbs s1 := J1.tcbs ▸ J1.runVcpu
  have blk := Fl4ProofsA64.P1.notification.send_signal.tinv0 (ar := ar) hA s1 a2 p badge (BXI.blk J1.sys.ent.bxi) pNt
    pH rv1
  have rvi := Fl4ProofsA64.P1.notification.send_signal.rvi (ar := ar) hA s1 a2 p badge (BXI.blk J1.sys.ent.bxi) pNt
    pH rv1
  rw [eb] at blk rvi
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
    simpa using (WP.spec_ok _).1 blk
  have rvi' : RunVcpuInv st H.tcbs s2 := by simpa using (WP.spec_ok _).1 rvi
  have bx := BlkOK.bxi blk'
  have rv2 : RunVcpuInv st Z.T s2 := J1.tcbs ▸ rvi'
  obtain ⟨Q, Rl, J2⟩ := J1.of_ntfnQuietA hc hmb hmax htu hp hk1 hnw b w R2 bx rv2 sysl symL userOK j7
  refine ⟨xc, σ1, _, s2, hkc, rfl, hsp, hspec, hdec, ?_, Q, Rl, J2⟩
  exact ⟨Sched.BodyOKA.ofKeep J hkc (Sched.BodyKeepA.ofOther _ (specPtr p) (fun _ _ e => by cases e) (fun _ e => by cases e)), rfl⟩

end

end

end Fl4ProofsA64.P3
