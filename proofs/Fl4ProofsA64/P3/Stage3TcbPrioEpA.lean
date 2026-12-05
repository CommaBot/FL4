/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **TCB SetPriority of a thread blocked on an endpoint, at the record.**

* **`JStage3A.prioEp_stepA`**: FL4's `PRIO` word write and `reorder_ep` refine `thread_set_priority` and
  `reorder_ep`, and keep the record given P1's facts at the new state (`of_ipcStepUSA`; the queue invariant by
  `IpcSortedA.of_reorder`).

Named premises as the blocking-send arm ([P] `hmb`, `hmax`, `htu`); [S] `hns` (no pending switch). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioPlainA
import Fl4ProofsA64.P3.Stage3SendBlkA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **SetPriority of an endpoint-blocked thread at the record** (module docstring). -/
theorem JStage3A.prioEp_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {t v : U64} (ht : t ∈ Z.T) (hv : v.val < 256) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    {p : ObjRef} (hb : epBlocked y.tcbState = some p) :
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
  have hbst : (∃ e r d, y.tcbState = .blockedOnReceive e r d) ∨ ∃ e d, y.tcbState = .blockedOnSend e d := by
    revert hb
    cases y.tcbState <;> simp [epBlocked]
  obtain ⟨hE, x, hk, htq⟩ := J.blkQ.ep t ht y hy p hb
  obtain ⟨z0, hz0, r0⟩ := J.ep.tcb t ht
  rw [hy] at hz0; cases hz0
  set e := L.mem s (Notif.tBlockA t) with hedef
  have hpe : specPtr e = p := r0.blk p hb
  subst hpe
  have htp : specPtr t ≠ specPtr e := fun h => by rw [h, hk] at hy; cases hy
  set s2 := L.wr s (prioA t) v with hs2
  set y' : Tcb := { y with tcbPriority := BitVec.ofNat 8 v.val } with hy'
  set σ2 := prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) with hσ2
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 3448 → L.mem s2 b = L.mem s b := fun b hb h =>
    mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  have key2 : ∀ q, σ2.kheap q = if q = specPtr t then some (.tcb y') else σ.kheap q := by
    intro q
    simp only [hσ2, prioStateA, updKSc_kheap, Function.update_apply]
    rfl
  have hk2 : σ2.kheap (specPtr e) = some (.endpoint x) := by rw [key2, if_neg htp.symm]; exact hk
  have hy2 : σ2.kheap (specPtr t) = some (.tcb y') := by rw [key2, if_pos rfl]
  -- the relations after the priority write
  have ep2 : EpStateRel Z.T E Rp Bf (L.mem s2) σ2 := EpStateRel.prioWrA J.ep hP.e ht hy hv
  have ntfn2 : NtfnStateRel N Z.T (L.mem s2) σ2 := NtfnStateRel.prioWrA J.ntfn hP.n hP.e ht hy hv
  have sr2 : IpcSchedRelA st Z m κ s2 σ2 := ⟨Z.Q, Z.R, J.sr.prioWrA ht hy hq0 hv⟩
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hc hmb hmax htu).2.2.1
  have hx1 := J.ep.at_ep hE hk
  obtain ⟨zs, hQ1, hzs, hB1⟩ := hx1.queue
  have htzs : t ∈ zs := by
    rw [hzs] at htq; obtain ⟨u, hu, eu⟩ := List.mem_map.1 htq; rw [← specPtr_inj eu]; exact hu
  have hsort : ∀ xs, QueueRel (L.mem s2) Z.T .Ep (qOf (L.mem s2) e) xs →
      P1.PrioSorted (fun u => L.mem s2 (prioA u)) (xs.erase t) := by
    intro xs hxs
    obtain ⟨ys, g1, g2, -⟩ := (ep2.at_ep hE hk2).queue
    have e1 : xs = ys := hxs.unique hP.e.tcb g1
    have e2 : ys = zs := List.map_injective_iff.2 (fun a b h => specPtr_inj h) (g2.symm.trans hzs)
    rw [e1, e2]
    have hs := prioSorted_of_specA hP.e.tcb J.ep hx1 (J.ipcSorted.1 (specPtr e) ⟨e, hE, rfl⟩ x hk) zs hQ1
    have hs' : P1.PrioSorted (fun u => L.mem s (prioA u)) (zs.erase t) := List.Pairwise.sublist List.erase_sublist hs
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
  obtain ⟨s3, h3, σ3, hspec, ep3, sr3, w23, ⟨yn, eσ3, hmemn⟩, eform, W, hW, hfr⟩ := exists_of_specA
    (ep_reorder_relA (st := st) hO.to0 hP.e s2 σ2 ep2 sr2 ht hy2 hE hk2 htq hsort)
  have eyn : yn = updateEpQueue x
      (specIns (removeAll (specPtr t) x.epQueue) (prioOf σ2) y'.tcbPriority (specPtr t)) true := by
    have h := congrArg (fun σ : State Unit => σ.kheap (specPtr e)) (eσ3.symm.trans eform)
    simpa [updK] using h
  have key3 : ∀ q, σ3.kheap q = if q = specPtr e then some (.endpoint yn)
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
    have hw : L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV ∨ L.mem s (stA t) = sched.TS_BLOCKED_ON_SEND := by
      have c := r0.st
      rcases hbst with ⟨e', r, d, h⟩ | ⟨e', d, h⟩
      · rw [h] at c
        exact Or.inl (UScalar.eq_of_val_eq (by simpa [Notif.tsCode, sched.TS_BLOCKED_ON_RECV] using c))
      · rw [h] at c
        exact Or.inr (UScalar.eq_of_val_eq (by simpa [Notif.tsCode, sched.TS_BLOCKED_ON_SEND] using c))
    have hsetp : obj.Tcb.set_prio st t s v = ok s2 := eq_of_spec_fd (obj.Tcb.set_prio.spec s t v)
    have hblk : obj.Tcb.block_obj st t s2 = ok e := by
      have h1 : L.mem s2 (wa t 3336#u64) = L.mem s (wa t 3336#u64) := by
        have hv' := Notif.tfield_val (K := 3336#u64) hta (by simp)
        exact off _ (field_aligned hta (by simp) (by simp)) (by rw [hv']; simp)
      exact (eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.block_obj.spec s2 t)).trans (congrArg ok h1)
    rw [sched.set_priority, eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec s t), bind_ok]
    rcases hw with h | h <;> rw [show L.mem s (stA t) = _ from h] <;>
      simp (config := {decide := true}) only [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM,
        sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_NTFN, ite_false, ite_true,
        hsetp, hblk, bind_ok, h3]
  have hSpecP : setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 v.val) σ = ({((), σ3)}, False) := by
    have hSet0 : threadSetPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 v.val) σ = ({((), σ2)}, False) :=
      threadSet_eqSc (fun z => {z with tcbPriority := BitVec.ofNat 8 v.val}) hy
    have hnr : ¬ runnable y.tcbState = true := by
      rcases hbst with ⟨e', r, d, h⟩ | ⟨e', d, h⟩ <;> rw [h] <;> simp [runnable]
    have hnb : ntfnBlocked y.tcbState = none := by
      rcases hbst with ⟨e', r, d, h⟩ | ⟨e', d, h⟩ <;> rw [h] <;> rfl
    unfold setPriority
    rw [nd_bind_oneSc (Notif.getThreadState_eq hy), if_neg hnr, nd_bind_oneSc hSet0, hb, hnb]
    simp only [Fl4Spec.NonDet.maybeM]
    rw [nd_bind_oneSc hspec]
    rfl
  refine ⟨s3, σ3, hsp, hSpecP, hK, fun bxi sysl symL userOK j7 => ?_⟩
  -- memory frames from `s`
  have f23 : ∀ b : U64, Aligned b → ¬ EW e b → (∀ w ∈ W, ¬ TL w b) → L.mem s3 b = L.mem s2 b :=
    fun b hb h1 h2 => hfr b hb ⟨h1, fun ⟨w, hw, hl⟩ => h2 w hw hl⟩
  have eNot : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ EW e (wa u K) := fun u hu K h1 h2 h => by
    have hua := hP.e.tcb u hu
    have := hP.e.et e hE u hu
    unfold EW at h
    rw [Notif.tfield_val hua h1] at h
    omega
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3448 → K.val ≠ 3496 → K.val ≠ 3504 →
      L.mem s3 (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 h4 h5 => by
    have hua := hP.e.tcb u hu
    have hal := field_aligned hua h1 h2
    have hv' := Notif.tfield_val hua h1
    rw [f23 _ hal (eNot u hu K h1 h2) fun w hw hl => ?_]
    · refine off _ hal ?_
      rw [hv']
      by_cases eu : u = t
      · subst eu; omega
      · have := tcb_disj hP.e ht hu eu
        omega
    · unfold TL at hl
      rw [hv'] at hl
      by_cases ew : w = u
      · subst ew; omega
      · have := tcb_disj hP.e (hW w hw).1 hu (Ne.symm ew)
        omega
  have links : ∀ u ∈ Z.T, u ∉ W → ∀ K : U64, K.val = 3496 ∨ K.val = 3504 → L.mem s3 (wa u K) = L.mem s (wa u K) :=
    fun u hu huW K hK => by
      have hua := hP.e.tcb u hu
      have h1 : K.val < 4096 := by omega
      have h2 : K.val % 8 = 0 := by omega
      have hal := field_aligned hua h1 h2
      have hv' := Notif.tfield_val hua h1
      rw [f23 _ hal (eNot u hu K h1 h2) fun w hw hl => ?_]
      · refine off _ hal ?_
        rw [hv']
        by_cases eu : u = t
        · subst eu; omega
        · have := tcb_disj hP.e ht hu eu
          omega
      · unfold TL at hl
        rw [hv'] at hl
        by_cases ew : w = u
        · exact huW (ew ▸ hw)
        · have := tcb_disj hP.e (hW w hw).1 hu (Ne.symm ew)
          omega
  -- the write set
  have w1 : WritesIn st s s2 (fun b => b = prioA t) := writesIn_wr aP
  have wN : WritesIn st s s3 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    (w1.trans w23).mono fun b hb => hb.elim
      (fun hb => Or.inl (Or.inl (Or.inr (Endp.tcbStepWA_of_off hP.e.tcb ht 3448 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by rw [hb]; exact vP)))))
      (ewrite_stepNA_buf J.sr.core.tcbs)
  -- the spec frame
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .endpoint z) → σ3.kheap q = some o :=
    fun q o h n1 n2 => by
      rw [key3, if_neg (fun c => by rw [c, hk] at h; exact n2 x (Option.some.inj h).symm),
        if_neg (fun c => by rw [c, hy] at h; exact n1 y (Option.some.inj h).symm)]
      exact h
  have backO : ∀ q o, σ3.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .endpoint z) → σ.kheap q = some o :=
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
  have hE3 : σ3.kheap (specPtr e) = some (.endpoint yn) := by rw [key3, if_pos rfl]
  have epF : ∀ q (z : Endpoint), σ.kheap q = some (.endpoint z) → ∃ z', σ3.kheap q = some (.endpoint z') ∧
      ∀ u, u ∈ z.epQueue → u ∈ z'.epQueue := by
    intro q z h
    by_cases c : q = specPtr e
    · rw [c, hk] at h; cases h
      exact ⟨yn, c ▸ hE3, fun u hu => (hmemn u).2 hu⟩
    · exact ⟨z, by rw [key3, if_neg c, if_neg (fun d => by rw [d, hy] at h; cases h)]; exact h, fun _ h => h⟩
  have HS : SpecSchedA σ σ3 :=
    { kh := fun q => by
        by_cases c : q = specPtr e
        · subst c
          exact Or.inr (Or.inr ⟨_, _, hk, hE3, Or.inr (Or.inr (Or.inl ⟨x, yn, rfl, rfl⟩))⟩)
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
  have hqN := Notif.not_member J.ntfn ht hy (fun q h => by
    rw [h] at hb; simp [epBlocked] at hb)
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
      by_cases c : specPtr e' = specPtr e
      · rw [c, hE3] at h; cases h
        refine ⟨x, c ▸ hk, Or.inr ⟨?_, fun u hu => ?_⟩⟩
        · rw [eyn, pr32]
          cases x with
          | idleEP => simp [Endpoint.epQueue] at htq
          | sendEP q => rfl
          | recvEP q => rfl
        · rw [hzs] at hu
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
          obtain ⟨z, hz, -⟩ := J.ep.tcb w (hQ1.mem w hw)
          exact ⟨z, hz⟩
      · have h0 : σ.kheap (specPtr e') = some (.endpoint x') := by
          rw [key3, if_neg c] at h
          split at h
          · cases h
          · exact h
        refine ⟨x', h0, Or.inl ⟨List.Sublist.refl _, fun hmem => ?_⟩⟩
        obtain ⟨xs, hQ, hxs, hB⟩ := (J.ep.at_ep he' h0).queue
        rw [hxs] at hmem
        obtain ⟨w, hw, ew⟩ := List.mem_map.1 hmem
        have : w = t := specPtr_inj ew
        subst this
        exact c (by rw [← (hB w hw).1])
    · obtain ⟨q0, hq0', rfl⟩ := hq
      have h0 := backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c)
      exact ⟨x', h0, Or.inl ⟨List.Sublist.refl _, hqN q0 hq0' x' h0⟩⟩
  -- the relations
  have ntfn : NtfnStateRel N Z.T (L.mem s3) σ3 := by
    have nw : ∀ n' ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 →
        L.mem s3 (wa n' K) = L.mem s2 (wa n' K) := fun n' hn K h1 h2 => by
      have hal := (nword hP.n hn h1 h2).1
      have hv' := nfield_val (K := K) (hP.n.ntfn n' hn) (by omega)
      refine f23 _ hal (fun h => ?_) fun w hw h => ?_
      · have := hP.ne n' hn e hE
        unfold EW at h
        rw [hv'] at h
        omega
      · have := hP.n.disj n' hn w (hW w hw).1
        unfold TL at h
        rw [hv'] at h
        omega
    have tf : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
        L.mem s3 (wa u K) = L.mem s2 (wa u K) := fun u hu K h1 h2 h4 h5 => by
      have hua := hP.e.tcb u hu
      refine f23 _ (field_aligned hua h1 h2) (eNot u hu K h1 h2) fun w hw hl => ?_
      unfold TL at hl
      rw [Notif.tfield_val hua h1] at hl
      by_cases ew : w = u
      · subst ew; omega
      · have := tcb_disj hP.e (hW w hw).1 hu (Ne.symm ew)
        omega
    refine ⟨fun n' hn => ?_, fun u hu => ?_⟩
    · obtain ⟨xn, hkn, hxn⟩ := ntfn2.ntfn n' hn
      have hkn3 : σ3.kheap (specPtr n') = some (.notification xn) := by
        rw [eσ3]
        have ne : specPtr n' ≠ specPtr e := fun c => by rw [c, hk2] at hkn; cases hkn
        simp only [updK, Function.update_of_ne ne]
        exact hkn
      refine ⟨xn, hkn3, hxn.frame ?_ fun u hu hm => ?_⟩
      · exact ⟨by rw [Notif.epHeadA_eq]; exact nw n' hn _ (by simp) (by simp),
          by rw [Notif.epTSA_eq]; exact nw n' hn _ (by simp) (by simp),
          by rw [Notif.nBadgeA_eq]; exact nw n' hn _ (by simp) (by simp),
          by rw [Notif.nBoundA_eq]; exact nw n' hn _ (by simp) (by simp),
          by rw [Notif.nScA_eq]; exact nw n' hn _ (by simp) (by simp)⟩
      · have huW : u ∉ W := fun c => by
          have h6 := (hxn.obj.blocked hm).2.1
          have h2 : (L.mem s2 (stA u)).val = (L.mem s (stA u)).val := by
            have hua := hP.e.tcb u hu
            rw [off _ (a_st hua).1 (by
              rw [val_st hua]
              by_cases eu : u = t
              · subst eu; omega
              · have := tcb_disj hP.e ht hu eu
                omega)]
          obtain ⟨-, hqw⟩ := hW u c
          rw [hzs] at hqw
          obtain ⟨w, hw, ew⟩ := List.mem_map.1 hqw
          have : w = u := specPtr_inj ew
          subst this
          have := (hB1 w hw).2
          omega
        refine ⟨by rw [Fl4ProofsA64.P1.stA_eq]; exact tf u hu _ (by simp) (by simp) (by simp) (by simp),
          by rw [Notif.tBlockA_eq]; exact tf u hu _ (by simp) (by simp) (by simp) (by simp), ?_⟩
        have lk : ∀ K : U64, K.val = 3496 ∨ K.val = 3504 → L.mem s3 (wa u K) = L.mem s2 (wa u K) := fun K hK => by
          have hua := hP.e.tcb u hu
          have h1 : K.val < 4096 := by omega
          have h2 : K.val % 8 = 0 := by omega
          refine f23 _ (field_aligned hua h1 h2) (eNot u hu K h1 h2) fun w hw hl => ?_
          unfold TL at hl
          rw [Notif.tfield_val hua h1] at hl
          by_cases ew : w = u
          · exact huW (ew ▸ hw)
          · have := tcb_disj hP.e (hW w hw).1 hu (Ne.symm ew)
            omega
        exact ⟨by rw [prevEp_eq]; exact lk _ (by simp), by rw [nextEp_eq]; exact lk _ (by simp)⟩
    · obtain ⟨xu, hku, hxu⟩ := ntfn2.tcb u hu
      have ne : specPtr u ≠ specPtr e := fun c => by rw [c, hk2] at hku; cases hku
      refine ⟨xu, by rw [eσ3]; simp only [updK, Function.update_of_ne ne]; exact hku, hxu.frame ?_⟩
      exact ⟨by rw [Fl4ProofsA64.P1.stA_eq]; exact tf u hu _ (by simp) (by simp) (by simp) (by simp),
        by rw [Notif.tBlockA_eq]; exact tf u hu _ (by simp) (by simp) (by simp) (by simp),
        by rw [Notif.badgeRegA_eq]; exact tf u hu _ (by simp) (by simp) (by simp) (by simp),
        by rw [Notif.prioA_eq']; exact tf u hu _ (by simp) (by simp) (by simp) (by simp)⟩
  have reply : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_)
      (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ c => by cases c) (fun _ c => by cases c), rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s3 (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv' : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa r O) := by unfold Aligned; rw [hv']; omega
      rw [f23 _ hal (fun h => ?_) fun w hw h => ?_]
      · refine off _ hal ?_
        have := hP.e.rt r hr t ht
        omega
      · have := hP.e.er e hE r hr
        unfold EW at h
        omega
      · have := hP.e.rt r hr w (hW w hw).1
        unfold TL at h
        omega
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have K : SIKA σ.idleThread (fun _ => False) (fun _ => False) false σ σ3 := by
    have K1 : SIKA σ.idleThread (fun _ => False) (fun _ => False) false σ σ2 :=
      SIKA.upd hy (ObjIpcA.tcb y y'
        { fault := rfl, frame := rfl, buf := rfl, mcp := rfl, yt := rfl, caps := rfl, st := Or.inl rfl,
          sc := Or.inl rfl, vcpu := rfl, flags := rfl })
        (fun hr => hr.updNs _ _ (fun _ _ h => by cases h))
    have K2 : SIKA σ.idleThread (fun _ => False) (fun _ => False) false σ2 σ3 := by
      rw [eσ3]
      exact SIKA.upd hk2 (ObjIpcA.ep x yn fun u hu _ => (hmemn u).2 hu)
        (fun hr => hr.updNs _ _ (fun _ _ h => by cases h))
    exact K1.trans K2
  have sinv : SInvXA σ3 m n :=
    K.sinv J.sinv (fun _ _ h => h) (fun h => h) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) hns
      (fun _ h => h.elim) (J.sidle.rdyA J.sinv) (fun _ h => h.elim)
  have sidle : SIdleA σ3 m n := K.sidle J.sidle (fun _ _ h => h) (J.sidle.rdyA J.sinv)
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
      obtain ⟨x1, hx1', hsub⟩ := epF q x0 hx0
      exact ⟨by rw [bm u hu]; exact hE', x1, hx1', hsub _ hm⟩
    · obtain ⟨z, hz, ez⟩ := bwdT _ w hw
      obtain ⟨hN', z', q0, hq0', ho, hm⟩ := J.blkQ.ntfn u hu z hz q (by rw [ez] at hq; exact hq)
      exact ⟨by rw [bm u hu]; exact hN', z', q0,
        keepO _ _ hq0' (fun _ c => by cases c) (fun _ c => by cases c), ho, hm⟩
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
    K.ipcKeep tw' sinv sidle rv blkQ sv⟩

end

end

end Fl4ProofsA64.P3
