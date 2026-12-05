/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **TCB SetPriority of a thread blocked on a notification, at the record.**

* **`reorderNtfn_eqA`**: the spec's `reorder_ntfn` of a waiting notification.
* **`SpecIrqA.updNtfnA`**: `SpecIrqA` across a notification update.
* **`JStage3A.prioNtfn_stepA`**: FL4's `PRIO` word write and `reorder_ntfn` refine the spec and keep the record
  (`ObjIpcA` has no notification case, so `SInvXA.of_fr` and `SIdleA` directly).
* **`JSyscallA.setPrioNtfnA`**: the decode arm at a syscall entry.

Named premises: as `JSyscallA.setPrioEpA`. The `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioEpArmA
import Fl4ProofsA64.P3.Stage3KEntryChargeA
import Fl4ProofsA64.P3.Stage3NtfnFootA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem reorderNtfn_eqA {σ : State Unit} {p t : ObjRef} {x : Notification} {xt : Tcb} {q : List ObjRef}
    (hk : σ.kheap p = some (.notification x)) (hob : x.ntfnObj = .waitingNtfn q) (hne : q ≠ [])
    (hkt : σ.kheap t = some (.tcb xt)) (g : ObjRef → Priority)
    (hq : ∀ y ∈ removeAll t q, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = g y) :
    reorderNtfn (Z := Unit) p t σ = ({((), updK σ p (.notification
      { x with ntfnObj := .waitingNtfn (specIns (removeAll t q) g xt.tcbPriority t) }))}, False) := by
  have hw : x.ntfnObj.isWaitingNtfn = true := by rw [hob]; rfl
  have hqo : ntfnQueueOf x = q := by unfold ntfnQueueOf; rw [hob]; rfl
  unfold reorderNtfn
  rw [nd_bind_one (getNotification_eq hk), nd_bind_one (assert_trueA hw σ), nd_pure_bind', hqo,
    nd_bind_one (assert_trueA hne σ), nd_pure_bind', nd_bind_one (tcbAppend_eq hkt _ g hq)]
  exact setNotification_eq _ hk

theorem SpecIrqA.updNtfnA {σ : State Unit} {p : ObjRef} {x y : Notification} (h : SpecIrqA σ)
    (hk : σ.kheap p = some (.notification x)) : SpecIrqA (updK σ p (.notification y)) := by
  have hct : ∀ c q, capTableAt c q (updK σ p (.notification y)) ↔ capTableAt c q σ := fun c q => by
    unfold capTableAt
    by_cases e : q = p
    · subst e; simp [updK, hk]
    · simp [updK, Function.update_of_ne e]
  obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := h
  refine ⟨⟨⟨hinj, fun irq hi => (hct _ _).2 (hcn irq hi)⟩, fun irq hi c hc => hdom irq hi c ((hct _ _).1 hc)⟩,
    fun irq hi o b c e hc' => ?_, fun q o b c e hc' => ?_⟩
  · by_cases ep : σ.interruptIrqNode irq = p
    · obtain ⟨cs, hcs, -⟩ := hcn irq hi
      rw [ep, hk] at hcs; cases hcs
    · exact hsl irq hi o b c (by simpa [updK, Function.update_of_ne ep] using e) hc'
  · by_cases ep : q = p
    · subst ep
      simp [updK] at e; subst e
      simp [capOf] at hc'
    · exact href q o b c (by simpa [updK, Function.update_of_ne ep] using e) hc'

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop}

/-- A related notification queue with a sorted spec queue is sorted over memory. -/
theorem prioSorted_ntfnA {m : U64 → U64} {σ : State Unit} (hR : NtfnStateRel N T m σ) {zs : List U64}
    (hm : ∀ u ∈ zs, u ∈ T) (hs : PrioSortedA σ (zs.map specPtr)) : P1.PrioSorted (fun u => m (prioA u)) zs := by
  unfold PrioSortedA at hs
  rw [List.pairwise_map] at hs
  refine hs.imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨xa, hka, ra⟩ := hR.tcb a (hm a ha)
  obtain ⟨xb, hkb, rb⟩ := hR.tcb b (hm b hb)
  have h := hab xa xb hka hkb
  rw [← ra.prio, ← rb.prio] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **`reorder_ntfn` refines `reorder_ntfn`** for a waiter, the rest of the queue sorted by priority. -/
theorem ntfn_reorder_relA (hH : Notif.SchedHypsA st N T SR) (hP : NPlaced T N) (s : S) (σ : State Unit)
    (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {xt : Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {e : U64} (he : e ∈ N) {x : Notification} {q0 : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.notification x)) (hob : x.ntfnObj = .waitingNtfn q0)
    (htq : specPtr t ∈ q0)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs →
      P1.PrioSorted (fun u => L.mem s (prioA u)) (xs.erase t)) :
    notification.reorder_ntfn st s e t ⦃ s' =>
      ∃ σ' q1 W,
        σ' = updK σ (specPtr e) (.notification { x with ntfnObj := .waitingNtfn q1 }) ∧
        reorderNtfn (Z := Unit) (specPtr e) (specPtr t) σ = ({((), σ')}, False) ∧
        q1 = specIns (removeAll (specPtr t) q0) (prioOf σ) xt.tcbPriority (specPtr t) ∧
        (∀ u, u ∈ q1 ↔ u ∈ q0) ∧ SR s' σ' ∧ NtfnStateRel N T (L.mem s') σ' ∧ QKeeps st N T e W s s' ∧
        (∀ w ∈ W, w ∈ T ∧ specPtr w ∈ q0 ∧ L.mem s (tBlockA w) = e) ⦄ := by
  have hx := hR.at_ntfn he hk
  have hxo := hx.obj
  rw [hob] at hxo
  obtain ⟨hst, zs, -, hzs, hQ, hB⟩ := hxo
  have htzs : t ∈ zs := by
    rw [hzs] at htq; obtain ⟨u, hu, eu⟩ := List.mem_map.1 htq; rw [← specPtr_inj eu]; exact hu
  have hsorted := hsort zs hQ
  refine WP.spec_mono (Notif.ntfn_reorder_fullA (st := st) hP s he t zs hQ htzs) ?_
  rintro s' ⟨hA1, hA2, K⟩
  have hnd := hQ.nodup
  have hrm : removeAll (specPtr t) q0 = (zs.erase t).map specPtr := by
    rw [hzs]; exact removeAll_map hnd t
  have hq : ∀ u ∈ removeAll (specPtr t) q0, ∃ z, σ.kheap u = some (.tcb z) ∧ z.tcbPriority = prioOf σ u := by
    intro u hu
    rw [hrm] at hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨z, hz, -⟩ := hR.tcb w (hQ.mem w (List.mem_of_mem_erase hw))
    exact ⟨z, hz, by simp [prioOf, hz]⟩
  have hxt := hR.at_tcb ht hkt
  obtain ⟨ys, hys⟩ : ∃ ys, ys = insPrio (fun u => L.mem s (prioA u)) (L.mem s (prioA t)) t (zs.erase t) :=
    ⟨_, rfl⟩
  rw [← hys] at hA1
  have hlist : specIns (removeAll (specPtr t) q0) (prioOf σ) xt.tcbPriority (specPtr t) = ys.map specPtr := by
    rw [hrm, hys]
    exact specIns_map hsorted hxt.prio fun u hu => by
      obtain ⟨z, hz, hzr⟩ := hR.tcb u (hQ.mem u (List.mem_of_mem_erase hu))
      exact ⟨z, hz, hzr.prio⟩
  have fwd : ∀ w ∈ ys, w ∈ zs := fun w hw => by
    rcases mem_insPrio_sorted hsorted (hys ▸ hw) with rfl | hw'
    · exact htzs
    · exact List.mem_of_mem_erase hw'
  have bwd : ∀ w ∈ zs, w ∈ ys := fun w hw => by
    rw [hys, insPrio_eq_sorted _ _ t _ hsorted, List.mem_append, List.mem_cons]
    by_cases c : w = t
    · exact Or.inr (Or.inl c)
    · have h' := (List.mem_erase_of_ne c).2 hw
      rw [← List.takeWhile_append_dropWhile (l := zs.erase t)
        (p := fun u => !decide (L.mem s (prioA t) > L.mem s (prioA u))), List.mem_append] at h'
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  have ystne : ys ≠ [] := List.ne_nil_of_mem (bwd t htzs)
  have hmemn : ∀ u, u ∈ ys.map specPtr ↔ u ∈ q0 := fun u => by
    rw [hzs, List.mem_map, List.mem_map]
    exact ⟨fun ⟨w, hw, c⟩ => ⟨w, fwd w hw, c⟩, fun ⟨w, hw, c⟩ => ⟨w, bwd w hw, c⟩⟩
  have hspec := reorderNtfn_eqA (t := specPtr t) hk hob (show q0 ≠ [] from List.ne_nil_of_mem htq) hkt
    (prioOf σ) hq
  rw [hlist] at hspec
  obtain ⟨σ', eσ'⟩ : ∃ σ', σ' = updK σ (specPtr e) (.notification
      { x with ntfnObj := .waitingNtfn (ys.map specPtr) }) := ⟨_, rfl⟩
  rw [← eσ'] at hspec
  have sr' : SR s' σ' := by
    rw [eσ']
    refine hH.stable _ _ _ _ hSR K.foot ⟨rfl, rfl, fun q => ?_⟩
      (Endp.NoBlockE.updO _ _ fun _ h => by cases h)
    by_cases c : q = specPtr e
    · subst c
      exact Or.inr (Or.inl ⟨x, { x with ntfnObj := .waitingNtfn (ys.map specPtr) }, hk,
        by rw [updK_kheap, Function.update_self], rfl, rfl⟩)
    · exact Or.inl (by rw [updK_kheap, Function.update_of_ne c])
  have ntfn' : NtfnStateRel N T (L.mem s') σ' := by
    rw [eσ']
    refine hR.upd_ntfn he _ (fun n' hn' c => K.ntfn n' hn' c) K.tcb (fun u hu hm => ?_) ?_
    · exact K.links u hu fun c => hm (hB u c).2
    · refine ⟨⟨by rw [hA2]; exact hst, ys, ystne, rfl, hA1, fun u hu => ?_⟩, ?_, ?_, ?_⟩
      · have huz := fwd u hu
        have huT := hQ.mem u huz
        exact ⟨by rw [(K.tcb u huT).st]; exact (hB u huz).1, by rw [(K.tcb u huT).blk]; exact (hB u huz).2⟩
      · rw [K.bound]; exact hx.bound
      · rw [K.bound]; exact hx.bound_mem
      · rw [K.sc]; exact hx.sc
  refine ⟨σ', ys.map specPtr, zs, eσ', hspec, hlist.symm, hmemn, sr', ntfn', K, fun w hw =>
    ⟨hQ.mem w hw, by rw [hzs]; exact List.mem_map_of_mem hw, (hB w hw).2⟩⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **SetPriority of a notification-blocked thread at the record** (module docstring). -/
theorem JStage3A.prioNtfn_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {t v : U64} (ht : t ∈ Z.T) (hv : v.val < 256) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    {p : ObjRef} (hb : y.tcbState = .blockedOnNotification p) :
    ∃ s3 σ3, sched.set_priority st s t v = ok s3 ∧
      setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 v.val) σ = ({((), σ3)}, False) ∧ Sched.BodyKeepA σ σ3 ∧
      (BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 →
        SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s3 a σ3 m) := by
  have hP := J.iplaced
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have aP : Aligned (prioA t) := (a_prio hta).1
  have vP := val_prio hta
  obtain ⟨hE, x, q0, hk, hob, htq0⟩ := J.blkQ.ntfn t ht y hy p hb
  obtain ⟨z0, hz0, r0⟩ := J.ntfn.tcb t ht
  rw [hy] at hz0; cases hz0
  set e := L.mem s (Notif.tBlockA t) with hedef
  have hpe : specPtr e = p := r0.blk p hb
  subst hpe
  have htp : specPtr t ≠ specPtr e := fun h => by rw [h, hk] at hy; cases hy
  have htq : specPtr t ∈ x.ntfnObj.ntfnQueue := by rw [hob]; exact htq0
  set s2 := L.wr s (prioA t) v with hs2
  set y' : Tcb := { y with tcbPriority := BitVec.ofNat 8 v.val } with hy'
  set σ2 := prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) with hσ2
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 3448 → L.mem s2 b = L.mem s b := fun b hb h =>
    mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  have key2 : ∀ q, σ2.kheap q = if q = specPtr t then some (.tcb y') else σ.kheap q := by
    intro q
    simp only [hσ2, prioStateA, updKSc_kheap, Function.update_apply]
    rfl
  have hk2 : σ2.kheap (specPtr e) = some (.notification x) := by rw [key2, if_neg htp.symm]; exact hk
  have hy2 : σ2.kheap (specPtr t) = some (.tcb y') := by rw [key2, if_pos rfl]
  -- the relations after the priority write
  have ep2 : EpStateRel Z.T E Rp Bf (L.mem s2) σ2 := EpStateRel.prioWrA J.ep hP.e ht hy hv
  have ntfn2 : NtfnStateRel N Z.T (L.mem s2) σ2 := NtfnStateRel.prioWrA J.ntfn hP.n hP.e ht hy hv
  have sr2 : IpcSchedRelA st Z m κ s2 σ2 := ⟨Z.Q, Z.R, J.sr.prioWrA ht hy hq0 hv⟩
  have hH : Notif.SchedHypsA st N Z.T (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hc hmb hmax htu).1
  have hx1 := J.ntfn.at_ntfn hE hk
  have hx1o := hx1.obj
  rw [hob] at hx1o
  obtain ⟨-, zs, -, hzs, hQ1, hB1⟩ := hx1o
  have hs : P1.PrioSorted (fun u => L.mem s (prioA u)) zs := by
    have h := J.ipcSorted.2 (specPtr e) ⟨e, hE, rfl⟩ x hk
    rw [hob] at h
    change PrioSortedA σ q0 at h
    rw [hzs] at h
    exact prioSorted_ntfnA J.ntfn hQ1.mem h
  have hsort : ∀ xs, QueueRel (L.mem s2) Z.T .Ep (qOf (L.mem s2) e) xs →
      P1.PrioSorted (fun u => L.mem s2 (prioA u)) (xs.erase t) := by
    intro xs hxs
    have hx2o := (ntfn2.at_ntfn hE hk2).obj
    rw [hob] at hx2o
    obtain ⟨-, ys0, -, hys0, hQ2, -⟩ := hx2o
    have e1 : xs = ys0 := hxs.unique hP.e.tcb hQ2
    have e2 : ys0 = zs := List.map_injective_iff.2 (fun a b h => specPtr_inj h) (hys0.symm.trans hzs)
    rw [e1, e2]
    have hs' : P1.PrioSorted (fun u => L.mem s (prioA u)) (zs.erase t) :=
      List.Pairwise.sublist List.erase_sublist hs
    have same : ∀ u ∈ zs.erase t, L.mem s2 (prioA u) = L.mem s (prioA u) := fun u hu => by
      have hne : u ≠ t := fun h => hQ1.nodup.not_mem_erase (h ▸ hu)
      have huT := hQ1.mem u (List.mem_of_mem_erase hu)
      have hua := hP.e.tcb u huT
      refine off _ (a_prio hua).1 ?_
      rw [val_prio hua]
      have := tcb_disj hP.e ht huT hne
      omega
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) hs'
    dsimp only
    rw [same a ha, same b hb]
    exact h
  obtain ⟨s3, h3, σ3, q1, W, eσ3, hspec, eq1, hmemn, sr3, ntfn, K3, hW⟩ := exists_of_specA
    (ntfn_reorder_relA (st := st) hH hP.n s2 σ2 ntfn2 sr2 ht hy2 hE hk2 hob htq0 hsort)
  obtain ⟨yn, hyn⟩ : ∃ yn : Notification, yn = { x with ntfnObj := .waitingNtfn q1 } := ⟨_, rfl⟩
  rw [← hyn] at eσ3
  have key3 : ∀ q, σ3.kheap q = if q = specPtr e then some (.notification yn)
      else if q = specPtr t then some (.tcb y') else σ.kheap q := by
    intro q
    rw [eσ3, ← key2]
    simp only [updK, Function.update_apply]
  have hy3 : σ3.kheap (specPtr t) = some (.tcb y') := by rw [key3, if_neg htp, if_pos rfl]
  have hK : Sched.BodyKeepA σ σ3 := by
    refine Sched.BodyKeepA.ofKh (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl)
      (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (fun q => ?_)
    by_cases c1 : q = specPtr e
    · refine Or.inr (Or.inr fun o ho => ?_)
      rw [key3, if_pos c1] at ho
      cases ho
      exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    · by_cases c2 : q = specPtr t
      · subst c2
        exact Or.inr (Or.inl ⟨y, y', hy, hy3, rfl⟩)
      · exact Or.inl (by rw [key3, if_neg c1, if_neg c2])
  -- the concrete program
  have hsp : sched.set_priority st s t v = ok s3 := by
    have hw : L.mem s (stA t) = sched.TS_BLOCKED_ON_NTFN := by
      have c := r0.st
      rw [hb] at c
      exact UScalar.eq_of_val_eq (by simpa [Notif.tsCode, sched.TS_BLOCKED_ON_NTFN] using c)
    have hsetp : obj.Tcb.set_prio st t s v = ok s2 := eq_of_spec_fd (obj.Tcb.set_prio.spec s t v)
    have hblk : obj.Tcb.block_obj st t s2 = ok e := by
      have h1 : L.mem s2 (wa t 3336#u64) = L.mem s (wa t 3336#u64) := by
        have hv' := Notif.tfield_val (K := 3336#u64) hta (by simp)
        exact off _ (field_aligned hta (by simp) (by simp)) (by rw [hv']; simp)
      exact (eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.block_obj.spec s2 t)).trans (congrArg ok h1)
    rw [sched.set_priority, eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec s t), bind_ok,
      show L.mem s (stA t) = _ from hw]
    simp (config := {decide := true}) only [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM,
      sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_NTFN, ite_false, ite_true,
      hsetp, hblk, bind_ok, h3]
  have hSpecP : setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 v.val) σ = ({((), σ3)}, False) := by
    have hSet0 : threadSetPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 v.val) σ = ({((), σ2)}, False) :=
      threadSet_eqSc (fun z => {z with tcbPriority := BitVec.ofNat 8 v.val}) hy
    have hnr : ¬ runnable y.tcbState = true := by rw [hb]; simp [runnable]
    have hep : epBlocked y.tcbState = none := by rw [hb]; rfl
    have hnb : ntfnBlocked y.tcbState = some (specPtr e) := by rw [hb]; rfl
    unfold setPriority
    rw [nd_bind_oneSc (Notif.getThreadState_eq hy), if_neg hnr, nd_bind_oneSc hSet0, hep, hnb]
    simp only [Fl4Spec.NonDet.maybeM]
    exact (nd_bind_oneSc (m := Fl4Spec.NonDet.pure ()) (a := ()) rfl _).trans hspec
  refine ⟨s3, σ3, hsp, hSpecP, hK, fun bxi sysl symL userOK j7 => ?_⟩
  -- memory frames from `s`
  have hQW : ∀ w ∈ W, w ∈ Z.T := fun w hw => (hW w hw).1
  have nal : ∀ K : U64, K.val < 40 → K.val % 8 = 0 → Aligned (wa e K) ∧ (wa e K).val = e.val + K.val :=
    fun K h1 h2 => ⟨(nword hP.n hE h1 h2).1, nfield_val (K := K) (hP.n.ntfn e hE) (by omega)⟩
  have f23 : ∀ b : U64, Aligned b → (b.val < e.val ∨ e.val + 40 ≤ b.val) →
      (∀ w ∈ W, b.val ≠ w.val + 3496 ∧ b.val ≠ w.val + 3504) → L.mem s3 b = L.mem s2 b :=
    fun b hb h1 h2 => by
      refine K3.agree b hb (fun w hw => ?_) (fun c => ?_) (fun c => ?_)
      · have hwa := hP.e.tcb w (hQW w hw)
        refine ⟨fun c => (h2 w hw).1 ?_, fun c => (h2 w hw).2 ?_⟩
        · rw [c]; exact Endp.val_next hwa
        · rw [c]; exact Endp.val_prev hwa
      · have := (nal 0#u64 (by simp) (by simp)).2
        rw [Notif.epHeadA_eq] at c
        have hc := congrArg (fun x : U64 => x.val) c
        have h0 : (0#u64 : U64).val = 0 := rfl
        omega
      · have := (nal 8#u64 (by simp) (by simp)).2
        rw [Notif.epTSA_eq] at c
        have hc := congrArg (fun x : U64 => x.val) c
        have h0 : (8#u64 : U64).val = 8 := rfl
        omega
  have tcbOut : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (wa u K).val < e.val ∨ e.val + 40 ≤ (wa u K).val := fun u hu K h1 h2 => by
    have hua := hP.e.tcb u hu
    have := hP.n.disj e hE u hu
    rw [Notif.tfield_val hua h1]
    omega
  have tf : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      L.mem s3 (wa u K) = L.mem s2 (wa u K) := fun u hu K h1 h2 h4 h5 => by
    have hua := hP.e.tcb u hu
    refine f23 _ (field_aligned hua h1 h2) (tcbOut u hu K h1 h2) fun w hw => ?_
    rw [Notif.tfield_val hua h1]
    by_cases ew : w = u
    · subst ew; omega
    · have := tcb_disj hP.e (hQW w hw) hu (Ne.symm ew)
      omega
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3448 → K.val ≠ 3496 → K.val ≠ 3504 →
      L.mem s3 (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 h4 h5 => by
    have hua := hP.e.tcb u hu
    rw [tf u hu K h1 h2 h4 h5]
    refine off _ (field_aligned hua h1 h2) ?_
    rw [Notif.tfield_val hua h1]
    by_cases eu : u = t
    · subst eu; omega
    · have := tcb_disj hP.e ht hu eu
      omega
  -- the write set
  have w1 : WritesIn st s s2 (fun b => b = prioA t) := writesIn_wr aP
  have wN : WritesIn st s s3 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    (w1.trans K3.foot).mono fun b hb => hb.elim
      (fun hb => Or.inl (Or.inl (Or.inr (Endp.tcbStepWA_of_off hP.e.tcb ht 3448 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by rw [hb]; exact vP)))))
      (fun hb => Or.inl (nwrite_stepNA J.sr.core.tcbs hb))
  -- the spec frame
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) → σ3.kheap q = some o :=
    fun q o h n1 n2 => by
      rw [key3, if_neg (fun c => by rw [c, hk] at h; exact n2 x (Option.some.inj h).symm),
        if_neg (fun c => by rw [c, hy] at h; exact n1 y (Option.some.inj h).symm)]
      exact h
  have backO : ∀ q o, σ3.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) → σ.kheap q = some o :=
    fun q o h n1 n2 => by
      rw [key3] at h
      split at h
      · exact absurd (Option.some.inj h).symm (n2 _)
      · split at h
        · exact absurd (Option.some.inj h).symm (n1 _)
        · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ3.kheap q = some (.tcb w) ∧
      w = { z with tcbPriority := w.tcbPriority } := by
    intro q z h
    have ne : q ≠ specPtr e := fun c => by rw [c, hk] at h; cases h
    by_cases c : q = specPtr t
    · rw [c, hy] at h; cases h
      exact ⟨y', c ▸ hy3, rfl⟩
    · exact ⟨z, by rw [key3, if_neg ne, if_neg c]; exact h, rfl⟩
  have bwdT : ∀ q w, σ3.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbPriority := w.tcbPriority } := by
    intro q w h
    rw [key3] at h
    split at h
    · cases h
    · split at h
      · rename_i c
        cases h
        exact ⟨y, c ▸ hy, rfl⟩
      · exact ⟨w, h, rfl⟩
  have hE3 : σ3.kheap (specPtr e) = some (.notification yn) := by rw [key3, if_pos rfl]
  have HS : SpecSchedA σ σ3 :=
    { kh := fun q => by
        by_cases c : q = specPtr e
        · subst c
          exact Or.inr (Or.inr ⟨_, _, hk, hE3, Or.inr (Or.inl ⟨x, yn, rfl, rfl⟩)⟩)
        · by_cases d : q = specPtr t
          · subst d
            exact Or.inr (Or.inl ⟨y, y', hy, hy3, rfl, rfl, rfl⟩)
          · exact Or.inl (by rw [key3, if_neg c, if_neg d])
      irqS := by rw [eσ3]; rfl
      irqN := by rw [eσ3]; rfl
      asid := by rw [eσ3]; rfl
      vcur := by rw [eσ3]; rfl
      cdt := by rw [eσ3]; rfl
      orig := by rw [eσ3]; rfl }
  have SSz : SSzA σ σ3 := fun q z k h => ⟨z, backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c)⟩
  -- the queue invariant
  have pr32 : prioOf σ3 = prioOf σ2 := by
    funext q
    unfold prioOf
    by_cases c : q = specPtr e
    · rw [c, hE3, hk2]
    · rw [key3, if_neg c, key2]
  have hqE := not_queued_codeA J.ep ht hy (by rw [hb]; simp [Notif.tsCode])
  have Qk : QBlkA (specPtr '' E) (specPtr '' N) σ σ3 := by
    refine ⟨J.ipcSorted.of_reorder (t := specPtr t) (yt := y') hy3
      (fun q z c h => ?_) (fun q w c h => ?_) (fun q hq x' h => ?_) (fun q hq x' h => ?_),
      fun hA q z k h ne => hA q z k (backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c)) ne,
      fun q z h => ⟨z, backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), id⟩,
      by rw [eσ3]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    · have ne : q ≠ specPtr e := fun d => by rw [d, hk] at h; cases h
      exact ⟨z, by rw [key3, if_neg ne, if_neg c]; exact h, rfl⟩
    · have ne : q ≠ specPtr e := fun d => by rw [d, hE3] at h; cases h
      rw [key3, if_neg ne, if_neg c] at h
      exact ⟨w, h, rfl⟩
    · obtain ⟨e', he', rfl⟩ := hq
      have h0 := backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c)
      exact ⟨x', h0, Or.inl ⟨List.Sublist.refl _, hqE e' he' x' h0⟩⟩
    · obtain ⟨n', hn', rfl⟩ := hq
      by_cases c : specPtr n' = specPtr e
      · rw [c, hE3] at h; cases h
        have eqq : x.ntfnObj.ntfnQueue = q0 := by rw [hob]; rfl
        refine ⟨x, c ▸ hk, Or.inr ⟨?_, fun u hu => ?_⟩⟩
        · have pr32 : prioOf σ3 = prioOf σ2 := by
            funext q
            unfold prioOf
            by_cases c : q = specPtr e
            · rw [c, hE3, hk2]
            · rw [key3, if_neg c, key2]
          rw [eqq, pr32, hyn]
          exact eq1
        · rw [eqq, hzs] at hu
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
          obtain ⟨z, hz, -⟩ := J.ntfn.tcb w (hQ1.mem w hw)
          exact ⟨z, hz⟩
      · have h0 : σ.kheap (specPtr n') = some (.notification x') := by
          rw [key3, if_neg c] at h
          split at h
          · cases h
          · exact h
        refine ⟨x', h0, Or.inl ⟨List.Sublist.refl _, fun hmem => ?_⟩⟩
        have h6 := (J.ntfn.at_ntfn hn' h0).obj.blocked hmem
        exact c (by rw [← h6.2.2])
  -- the relations
  have ep3 : EpStateRel Z.T E Rp Bf (L.mem s3) σ3 := by
    refine ep2.frameX hP.e (fun b hb hk' => ?_) ?_
    · obtain ⟨hf, hnl⟩ := hk'
      refine f23 b hb ?_ fun w hw => ?_
      · rcases hf with ⟨e', he', h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, h⟩ | h
        · have := hP.ne e hE e' he'
          omega
        · have := hP.nr e hE r hr
          have := hP.e.rep r hr
          omega
        · have := hP.n.disj e hE u hu
          have : u.val ≤ b.val ∧ b.val < u.val + 4096 := by
            rcases h with h | h
            · have r := h.range; omega
            · unfold TL at h; omega
          omega
        · have := hP.nb e hE b h
          omega
      · have hwn : L.mem s2 (tBlockA w) ∉ E := fun c => by
          rw [show L.mem s2 (tBlockA w) = e from (hW w hw).2.2] at c
          have := hP.ne e hE e c
          omega
        refine ⟨fun c => hnl ⟨w, hQW w hw, hwn, Or.inl c⟩, fun c => hnl ⟨w, hQW w hw, hwn, Or.inr c⟩⟩
    · refine ⟨fun q z h => ?_, fun q z h => ?_, fun q z h => ?_, by rw [eσ3]; rfl⟩
      · have ne : q ≠ specPtr e := fun c => by rw [c, hk2] at h; cases h
        rw [eσ3]; simp only [updK, Function.update_of_ne ne]; exact h
      · have ne : q ≠ specPtr e := fun c => by rw [c, hk2] at h; cases h
        exact ⟨z, by rw [eσ3]; simp only [updK, Function.update_of_ne ne]; exact h, rfl⟩
      · have ne : q ≠ specPtr e := fun c => by rw [c, hk2] at h; cases h
        exact ⟨z, by rw [eσ3]; simp only [updK, Function.update_of_ne ne]; exact h, rfl, rfl, rfl, rfl, rfl⟩
  have reply : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_)
      (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s3 (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv' : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa r O) := by unfold Aligned; rw [hv']; omega
      rw [f23 _ hal (by have := hP.nr e hE r hr; omega) fun w hw => ?_]
      · refine off _ hal ?_
        have := hP.e.rt r hr t ht
        omega
      · have := hP.e.rt r hr w (hQW w hw)
        omega
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have K : IpcKeepA σ σ3 :=
    ⟨fun q z h => by
      obtain ⟨w, hw, ez⟩ := fwdT q z h
      exact ⟨w, hw, by rw [ez], by rw [ez], by rw [ez], by rw [ez], by rw [ez], by rw [ez]⟩,
     fun q z k h => ⟨z, k, keepO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), rfl⟩,
     fun q z k h => ⟨z, k, backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), rfl⟩⟩
  have sinv : SInvXA σ3 m n := by
    refine J.sinv.of_fr
      { tcb := fun q z h => by
          obtain ⟨w, hw, ez⟩ := fwdT q z h
          exact ⟨w, hw, by rw [ez], by rw [ez], by rw [ez]⟩
        tcb' := fun q w h => by
          obtain ⟨z, hz, ez⟩ := bwdT q w h
          exact ⟨z, hz, by rw [ez], by rw [ez], by rw [ez]⟩
        sc := fun q z k => ⟨fun h => backO q _ h (fun _ c => by cases c) (fun _ c => by cases c),
          fun h => keepO q _ h (fun _ c => by cases c) (fun _ c => by cases c)⟩
        cur := by rw [eσ3]; rfl
        idle := by rw [eσ3]; rfl
        csc := by rw [eσ3]; rfl
        rq := by rw [eσ3]; rfl
        rls := by rw [eσ3]; rfl
        act := by rw [eσ3]; rfl
        time := by rw [eσ3]; rfl
        cons := by rw [eσ3]; rfl } ?_
    rw [eσ3]
    exact SpecIrqA.updNtfnA (J.sinv.irqN.updTcbA hy (x' := y') rfl) hk2
  have sidle : SIdleA σ3 m n :=
    { f3 := fun c hc => by
        obtain ⟨z, hz, hs⟩ := J.sidle.f3 c hc
        obtain ⟨w, hw, ez⟩ := fwdT _ z hz
        exact ⟨w, hw, by rw [ez]; exact hs⟩
      f4 := fun z k h => J.sidle.f4 z k (backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c))
      f5 := fun q z k h hs => J.sidle.f5 q z k (backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c))
        (by rw [eσ3] at hs; exact hs)
      f6 := J.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases c : sl.1 = specPtr e
        · rw [key3, if_pos c, c, hk]
        · by_cases d : sl.1 = specPtr t
          · rw [key3, if_neg c, if_pos d, d, hy]
            rfl
          · rw [key3, if_neg c, if_neg d]
      f7 := fun y k h => by
        have h7 := J.sidle.f7 y k (backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c))
        have hT : σ3.curTime = σ.curTime := by rw [eσ3]; rfl
        rw [hT]; exact h7
      idleSlot := fun c hc => by
        have h0 := J.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e1 : m.idleThreadOf c = specPtr e
        · rw [key3, if_pos e1] <;> (rw [e1, hk] at h0; exact h0)
        · by_cases e2 : m.idleThreadOf c = specPtr t
          · rw [key3, if_neg e1, if_pos e2]; rw [e2, hy] at h0; exact h0
          · rw [key3, if_neg e1, if_neg e2]; exact h0
      idleBound := fun c hc => by
        have h0 := J.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e1 : m.idleThreadOf c = specPtr e
        · rw [key3, if_pos e1] <;> (rw [e1, hk] at h0; exact h0)
        · by_cases e2 : m.idleThreadOf c = specPtr t
          · rw [key3, if_neg e1, if_pos e2]; rw [e2, hy] at h0; exact h0
          · rw [key3, if_neg e1, if_neg e2]; exact h0 }
  have rv : RunVcpuInv st Z.T s3 := fun u hu h0 => by
    have e1 : L.mem s3 (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tw u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
    have e2 : L.mem s3 (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s3) σ3 := by
    have bm : ∀ u ∈ Z.T, L.mem s3 (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) := fun u hu => by
      rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
    refine ⟨fun u hu w hw q hq => ?_, fun u hu w hw q hq => ?_⟩
    · obtain ⟨z, hz, ez⟩ := bwdT _ w hw
      obtain ⟨hE', x0, hx0, hm⟩ := J.blkQ.ep u hu z hz q (by rw [ez] at hq; exact hq)
      exact ⟨by rw [bm u hu]; exact hE', x0,
        keepO _ _ hx0 (fun _ c => by cases c) (fun _ c => by cases c), hm⟩
    · obtain ⟨z, hz, ez⟩ := bwdT _ w hw
      obtain ⟨hN', z', q1, hq1, ho, hm⟩ := J.blkQ.ntfn u hu z hz q (by rw [ez] at hq; exact hq)
      refine ⟨by rw [bm u hu]; exact hN', ?_⟩
      by_cases c : q = specPtr e
      · rw [c, hk] at hq1; cases hq1
        rw [hob] at ho; cases ho
        exact ⟨yn, q1, c ▸ hE3, by rw [hyn], (hmemn _).2 hm⟩
      · exact ⟨z', q1, by rw [key3, if_neg c, if_neg (fun d => by rw [d, hy] at hq1; cases hq1)]; exact hq1,
          ho, hm⟩
  have sv : SchedValidA σ3 := J.schedValid.congr (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl)
    (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl)
    (fun q z k h => keepO q _ h (fun _ c => by cases c) (fun _ c => by cases c))
    (fun u z h => by
      obtain ⟨w, hw, ez⟩ := fwdT u z h
      exact ⟨w, hw, by rw [ez]⟩)
    (fun u w h => by
      obtain ⟨z, hz, ez⟩ := bwdT u w h
      exact ⟨z, hz, by rw [ez], by rw [ez]⟩)
  have tw' : ∀ u ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s3 (wa u O) = L.mem s (wa u O) := fun u hu O h1 h2 =>
    tw u hu O (by omega) h2 (by omega) (by omega) (by omega)
  obtain ⟨Q, Rl, sr3'⟩ := sr3
  exact ⟨Q, Rl, J.of_ipcStepUSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qk
    (fun _ _ => by rw [eσ3]; rfl) (fun _ _ => rfl) bxi sysl symL userOK j7 sr3' ep3 ntfn reply J.deadExt.reply
    K tw' sinv sidle rv blkQ sv⟩

set_option maxHeartbeats 4000000 in
/-- **TCB SetPriority of a notification-blocked thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setPrioNtfnA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (htc : specPtr t ≠ σ.curThread)
    {p0 : ObjRef} (hb : y.tcbState = .blockedOnNotification p0) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ κs : CslotPtr, (.ok [], σ2) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
        (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth) := by
    unfold tcb.thread_arg
    rw [capA_eq, bind_ok, hac]
  have hy1 : σ1.kheap (specPtr t) = some (.tcb y) := by
    rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne htc]; exact hy
  have hSt : StEqA Z.T (L.mem s1) σ1 := fun u hu z hz => (J1.ep.at_tcb hu hz).st
  have hWidth : p.val < 256 := by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  have hnr : ¬ runnable y.tcbState = true := by rw [hb]; simp [runnable]
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff t ht)
    have y := hCs _ J1.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnq : ∀ d q, specPtr t ∉ σ1.readyQueues d q := fun d q hm => by
    obtain ⟨z, hz, hr⟩ := J1.sr.run.1 d q _ hm
    rw [hy1] at hz; cases hz
    exact hnr hr
  have hq0 : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := J1.sr.toSchedSRN.qBit0 ht hon1 hnq
  have hcurNe : t ≠ L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) := fun e => htc (by
    rw [show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s1 from rfl] at e
    rw [e, ← J1.sr.sch.curThread]
    rfl)
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J1.sr.sch.core]; exact hCs _ J1.sr.sch.cpuCs
  have hns1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => J.noSwitch u
  obtain ⟨s3, σ3, hsp1, hSpec, hK, hJ⟩ := J1.prioNtfn_stepA (st := st) (ar := ar) hc hmb hmax htu hns1 ht hWidth hy1 hq0 hb
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s3, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbSetPriority_postA hstall he hp ha hle hr,
      hsp1, bind_ok]
  have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
  have blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 := by
    have h := sched.set_priority.blk (st := st) s1 t p (BXI.blk J1.sys.ent.bxi) htH hWidth
      (fun e => absurd e hcurNe) (fun e => absurd e hcurNe) (fun e => absurd e hcurNe)
    rw [hsp1, WP.spec_ok] at h
    exact h.1
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    σ3 m
  obtain ⟨Q, Rl, J2⟩ := hJ (BlkOK.bxi blk) sysl symL userOK j7
  refine ⟨xc, σ1, σ3, s3, hkc, rfl, hsp, fun κs => ?_, hdec, Q, Rl, J2, Sched.BodyEndA.ofKeep J hkc hK⟩
  rw [tcbPriority_specOfA hSpec]
  rfl

end

end

end Fl4ProofsA64.P3
