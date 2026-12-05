/-
P3 (AArch64, delete hooks W4, SC finaliser): **the record across the final SC finaliser**: `JStage3TA` is rebuilt at
the end state of the five steps (`ScFinEndA`, `DelScChainA`). The finalised SC's reply stack becomes empty
(`ReplyStackRelA.unbindHead`), the active SC set may lose the SC (`BlkOK` from P1's `fin_sc.blk`), the unbound
notification loses its SC and a pending yielder is told the consumed time.

Premises: [P] `hA`, `hCs`, `hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.DelRec6A
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.DelScChainA
import Fl4ProofsA64.P3.DelRvVrA
import Fl4ProofsA64.P3.IpcCancelA
import Fl4ProofsA64.P3.EpCopyMrsA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.IpcScPopLinksA
import Fl4ProofsA64.P3.Stage3SchedWrSTA
import Fl4ProofsA64.P3.DelBlkKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- **The reply-stack relation after `sched_context_unbind_reply`**: the SC's whole stack is detached, only the
head's `next` word is cleared. -/
theorem ReplyStackRelA.unbindHeadA {R C : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {Lst : U64 → List U64}
    (h : ReplyStackRelA mem R C σ scRef Lst) (hR0 : ∀ d ∈ R, d ≠ 0#u64) (hEv : ∀ d ∈ R, d.val % 2 = 0)
    {sc hd : U64} (hsc : sc ∈ C) (hh : (Lst sc).head?.map specPtr = optRefS hd)
    (hmP : ∀ d ∈ R, mem' (rPrevA d) = mem (rPrevA d))
    (hmN : ∀ d ∈ R, ¬ (hd ≠ 0#u64 ∧ d = hd) → mem' (rNextA d) = mem (rNextA d))
    (hmH : hd ≠ 0#u64 → mem' (rNextA hd) = 0#u64)
    (hk' : ∃ y n, σ'.kheap (scRef sc) = some (.schedContext y n) ∧ y.scReplies = [])
    (hkq : ∀ q ∈ C, q ≠ sc → ∀ x n, σ.kheap (scRef q) = some (.schedContext x n) →
      ∃ y k, σ'.kheap (scRef q) = some (.schedContext y k) ∧ y.scReplies = x.scReplies)
    (hRep : ∀ d ∈ R, ∃ x, σ.kheap (specPtr d) = some (.reply x))
    (hre : ∀ d ∈ R, ∀ x, σ.kheap (specPtr d) = some (.reply x) → ∃ o,
      σ'.kheap (specPtr d) = some (.reply { x with replySc := o }) ∧
      (hd ≠ 0#u64 ∧ specPtr d = specPtr hd → o = none) ∧ (¬ (hd ≠ 0#u64 ∧ specPtr d = specPtr hd) → o = x.replySc)) :
    ReplyStackRelA mem' R C σ' scRef (Function.update Lst sc []) := by
  have hL'sc : Function.update Lst sc [] sc = [] := Function.update_self _ _ _
  have hL'q : ∀ q, q ≠ sc → Function.update Lst sc [] q = Lst q := fun q hq => Function.update_of_ne hq _ _
  obtain ⟨-, hLR, hLnd, hLw⟩ := h.stackRel sc hsc
  have hsub : ∀ q ∈ C, ∀ d ∈ Function.update Lst sc [] q, q ≠ sc ∧ d ∈ Lst q := by
    intro q _ d hd'
    by_cases e : q = sc
    · subst e; rw [hL'sc] at hd'; cases hd'
    · rw [hL'q q e] at hd'; exact ⟨e, hd'⟩
  have off : ∀ d, d ∈ Lst sc → ∀ q ∈ C, d ∉ Function.update Lst sc [] q := by
    intro d hm q hq h'
    obtain ⟨e, h2⟩ := hsub q hq d h'
    exact e (h.unique q hq sc hsc d h2 hm)
  -- the head word
  have head : hd ≠ 0#u64 → ∃ rest, Lst sc = hd :: rest := by
    intro h0
    rw [optRefS_ne h0] at hh
    cases hl : Lst sc with
    | nil => rw [hl] at hh; cases hh
    | cons a l =>
      rw [hl] at hh
      exact ⟨l, by rw [specPtr_inj (Option.some.inj hh)]⟩
  have empty : hd = 0#u64 → Lst sc = [] := by
    intro h0
    rw [h0, optRefS_zero] at hh
    cases hl : Lst sc with
    | nil => rfl
    | cons a l => rw [hl] at hh; cases hh
  have inL : ∀ d, hd ≠ 0#u64 ∧ d = hd → d ∈ Lst sc := by
    rintro d ⟨h0, rfl⟩
    obtain ⟨rest, e⟩ := head h0
    rw [e]; simp
  have nx : ∀ d ∈ R, d ∉ Lst sc → mem' (rNextA d) = mem (rNextA d) :=
    fun d hd' hn => hmN d hd' fun c => hn (inL d c)
  refine ⟨fun q hq => ?_, fun q hq q' hq' d h1 h2 => ?_, fun d hd' x' hx' p => ?_, fun d hd' hdd => ?_⟩
  · by_cases e : q = sc
    · subst e
      obtain ⟨y, n, hy, hl⟩ := hk'
      refine ⟨⟨y, n, hy, by rw [hL'sc]; exact hl⟩, by rw [hL'sc]; simp, by rw [hL'sc]; exact List.nodup_nil, ?_⟩
      rw [hL'sc]
      intro i hi
      cases hi
    · rw [hL'q q e]
      obtain ⟨⟨x, n, hx, hl⟩, hqR, hqnd, hqw⟩ := h.stackRel q hq
      obtain ⟨y, k, hy, ey⟩ := hkq q hq e x n hx
      refine ⟨⟨y, k, hy, ey.trans hl⟩, hqR, hqnd, fun i hi => ?_⟩
      have hm := List.getElem_mem hi
      have hn : (Lst q)[i] ∉ Lst sc := fun h' => e (h.unique q hq sc hsc _ hm h')
      rw [hmP _ (hqR _ hm), nx _ (hqR _ hm) hn]
      exact hqw i hi
  · exact h.unique q hq q' hq' d (hsub q hq d h1).2 (hsub q' hq' d h2).2
  · obtain ⟨x, hx⟩ := hRep d hd'
    obtain ⟨o, ho, o1, o2⟩ := hre d hd' x hx
    rw [ho] at hx'
    cases hx'
    have old := h.owner d hd' x hx p
    by_cases c : hd ≠ 0#u64 ∧ specPtr d = specPtr hd
    · have ed : d = hd := specPtr_inj c.2
      refine ⟨fun hp => (by rw [o1 c] at hp; cases hp), fun ⟨q, hq, _, hhd⟩ => ?_⟩
      exact absurd (List.mem_of_mem_head? hhd) (off d (inL d ⟨c.1, ed⟩) q hq)
    · change o = some p ↔ _
      rw [o2 c, old]
      constructor
      · rintro ⟨q, hq, hqp, hhd⟩
        by_cases e : q = sc
        · subst e
          rw [hhd] at hh
          have h0 : hd ≠ 0#u64 := fun z => by rw [z, optRefS_zero] at hh; cases hh
          rw [optRefS_ne h0] at hh
          exact absurd ⟨h0, Option.some.inj hh⟩ c
        · exact ⟨q, hq, hqp, by rw [hL'q q e]; exact hhd⟩
      · rintro ⟨q, hq, hqp, hhd⟩
        by_cases e : q = sc
        · subst e; rw [hL'sc] at hhd; cases hhd
        · exact ⟨q, hq, hqp, by rw [hL'q q e] at hhd; exact hhd⟩
  · by_cases hm : d ∈ Lst sc
    · have h0 : hd ≠ 0#u64 := fun z => by rw [empty z] at hm; cases hm
      obtain ⟨rest, hL⟩ := head h0
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
      subst he
      obtain ⟨gp, gn⟩ := hLw j hj
      have mR : ∀ i (hi : i < (Lst sc).length), (Lst sc)[i] ∈ R := fun i hi => hLR _ (List.getElem_mem hi)
      have ne : ∀ i (hi : i < (Lst sc).length), 0 < i → (Lst sc)[i] ≠ hd := by
        intro i hi hpos e
        have e0 : (Lst sc)[0]'(by omega) = hd := by simp [hL]
        have := (List.Nodup.getElem_inj_iff hLnd (hi := hi) (hj := by omega)).1 (e.trans e0.symm)
        omega
      have keepN : ∀ i (hi : i < (Lst sc).length), 0 < i → mem' (rNextA (Lst sc)[i]) = mem (rNextA (Lst sc)[i]) :=
        fun i hi hpos => hmN _ (mR i hi) fun c => ne i hi hpos c.2
      have nextW : mem' (rNextA (Lst sc)[j]) = (match j with | 0 => 0#u64 | i + 1 => (Lst sc).getD i 0#u64) := by
        cases j with
        | zero =>
          have e0 : (Lst sc)[0] = hd := by simp [hL]
          rw [e0]; exact hmH h0
        | succ i => rw [keepN _ hj (by omega)]; exact gn
      refine ⟨?_, fun hne => ?_, fun hne => ?_⟩
      · rw [nextW]
        cases j with
        | zero => exact headBitEvenA (r := 0#u64) (by simp)
        | succ i =>
          show headBit ((Lst sc).getD i 0#u64) = false
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact headBitEvenA (hEv _ (mR i (by omega)))
      · cases j with
        | zero => rw [nextW] at hne; exact absurd rfl hne
        | succ i =>
          have hi : i < (Lst sc).length := by omega
          have e1 : mem' (rNextA (Lst sc)[i + 1]) = (Lst sc)[i] := by
            rw [nextW]; exact List.getD_eq_getElem _ _ hi
          rw [e1]
          refine ⟨mR i hi, off _ (List.getElem_mem hi), ?_⟩
          rw [hmP _ (mR i hi), (hLw i hi).1]
          exact List.getD_eq_getElem _ _ hj
      · have gp' : mem' (rPrevA (Lst sc)[j]) = (Lst sc).getD (j + 1) 0#u64 := (hmP _ (mR j hj)).trans gp
        by_cases hj1 : j + 1 < (Lst sc).length
        · have e1 : mem' (rPrevA (Lst sc)[j]) = (Lst sc)[j + 1] := by rw [gp']; exact List.getD_eq_getElem _ _ hj1
          rw [e1]
          refine ⟨mR _ hj1, off _ (List.getElem_mem hj1), ?_⟩
          rw [keepN _ hj1 (by omega), (hLw (j + 1) hj1).2]
          exact List.getD_eq_getElem _ _ hj
        · rw [gp', List.getD_eq_default _ _ (by omega)] at hne
          exact absurd rfl hne
    · have old : ∀ q ∈ C, d ∉ Lst q := by
        intro q hq h'
        by_cases e : q = sc
        · exact hm (e ▸ h')
        · exact hdd q hq (by rw [hL'q q e]; exact h')
      obtain ⟨hbit, hn, hp⟩ := h.detached d hd' old
      have notIn : ∀ e, (∀ q ∈ C, e ∉ Lst q) → (∀ q ∈ C, e ∉ Function.update Lst sc [] q) ∧ e ∉ Lst sc :=
        fun e he => ⟨fun q hq h' => he q hq (hsub q hq e h').2, he sc hsc⟩
      rw [nx d hd' hm, hmP d hd']
      refine ⟨hbit, fun hne => ?_, fun hne => ?_⟩
      · obtain ⟨a, b, c⟩ := hn hne
        exact ⟨a, (notIn _ b).1, (hmP _ a).trans c⟩
      · obtain ⟨a, b, c⟩ := hp hne
        exact ⟨a, (notIn _ b).1, (nx _ a (notIn _ b).2).trans c⟩

/-- `NtfnObjRel` reads the queue, state and badge words, not `SC` or the bound TCB. -/
theorem ntfnObjRel_frame4A {m m' : U64 → U64} {T : Set U64} {n : U64} {o : Fl4SpecA64.Ntfn}
    (h : NtfnObjRel m T n o) (h1 : m' (epHeadA n) = m (epHeadA n)) (h2 : m' (epTSA n) = m (epTSA n))
    (h3 : m' (nBadgeA n) = m (nBadgeA n))
    (hy : ∀ y ∈ T, specPtr y ∈ o.ntfnQueue → Notif.MemberEq m m' y) : NtfnObjRel m' T n o := by
  have eS : stOf m' n = stOf m n := by simp only [stOf, h2]
  have eQ : qOf m' n = qOf m n := by simp only [qOf, h1, h2]
  cases o with
  | idleNtfn =>
    obtain ⟨a, b⟩ := h
    exact ⟨eS ▸ a, eQ ▸ queueRel_congr_links b (by simp)⟩
  | activeNtfn v =>
    obtain ⟨a, b, c⟩ := h
    exact ⟨eS ▸ a, eQ ▸ queueRel_congr_links b (by simp), h3 ▸ c⟩
  | waitingNtfn q =>
    obtain ⟨a, xs, hne, rfl, b, c⟩ := h
    have hy' : ∀ y ∈ xs, Notif.MemberEq m m' y := fun y hyx =>
      hy y (b.mem y hyx) (by simp only [Fl4SpecA64.Ntfn.ntfnQueue]; exact List.mem_map_of_mem hyx)
    refine ⟨eS ▸ a, xs, hne, rfl, eQ ▸ queueRel_congr_links b (fun y hyx => (hy' y hyx).2.2), fun y hyx => ?_⟩
    obtain ⟨e1, e2⟩ := c y hyx
    exact ⟨(hy' y hyx).1 ▸ e1, (hy' y hyx).2.1 ▸ e2⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`ScFinEndA` without the finalised SC's reply stack**: the end state of a chain of SC steps (`q` the unbound
notification, `h` the head reply detached, `yf` the yielder told the consumed time `d`), against the state before it.
`DelScRecA.scFin_recA` and the Thread finaliser's SC unbinding (`DelThrScA`) rebuild the record from it. -/
structure ScEndGA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (N Rp : Set U64) (m : Fl4SpecA64.McState)
    (s s' : S) (σ σ' : Fl4SpecA64.State Unit) (q h yf : U64) (d : Fl4SpecA64.Data) : Prop where
  wr : WritesIn st s s' (ScFinWA st Z m σ s q h yf)
  ntf : q ≠ 0#u64 → q ∈ N ∧ L.mem s' (nScSc q) = 0#u64
  rep : h ≠ 0#u64 → h ∈ Rp ∧ L.mem s' (rNextA h) = 0#u64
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
  mcp : McpRelA Z.T m (L.mem s') σ'
  yield : YieldRelA Z.T Z.C m (L.mem s') σ'

theorem ScFinEndA.toG {Z : XSetsA} {N Rp : Set U64} {m : Fl4SpecA64.McState} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} {p q h yf : U64} {d : Fl4SpecA64.Data}
    (E : ScFinEndA st Z N Rp m s s' σ σ' p q h yf d) : ScEndGA st Z N Rp m s s' σ σ' q h yf d :=
  ⟨E.wr, E.ntf, E.rep, E.yT, E.tcb, E.ep, E.nt, E.re, E.mcp, E.yield⟩

set_option maxHeartbeats 3200000 in
/-- **The record rebuilt at the end of a chain of SC steps** (`ScEndGA`): the caller supplies P1's `BlkOK`, the
scheduler relation, the loop invariant, no pending switch and the spec frame at the end state, the reply-stack relation
with a sub-stack, an SC object `P` at the start (the anchor of `BlkMonoA`), and `hQ7` (J7 does not read the ghost queues; `rfl` for
the concrete slots). -/
theorem JStage3TA.rec_scEndA {J7 : JSlotA S} [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {s' : S} {σ' : Fl4SpecA64.State Unit} {Q' : U64 → U64 → List U64} {R' : U64 → List U64} {Ac' : Set U64}
    {q h yf : U64} {d : Fl4SpecA64.Data}
    (bk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (H5 : SchedSRA st { Z with Q := Q', R := R' } m κ s' σ') (inv : LoopInvA σ' m n) (nsw : NoSwA σ')
    (F : SchedFrameA σ σ') (Qk : QKeepA σ σ') (END : ScEndGA st Z N Rp m s s' σ σ' q h yf d)
    {stack' : U64 → List U64} (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c)
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    {P : Fl4SpecA64.ObjRef} (hpk : ∃ xh kh, σ.kheap P = some (.schedContext xh kh))
    (hQ7 : ∀ Q Rl, J7 { Z with Q := Q, R := Rl } = J7 Z) :
    JStage3TA st AR { Z with Q := Q', R := R' } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st) J7 s' a σ' m ∧
      WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ OSKeep st OS s s' ∧
      (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3464 ∧ K.val ≠ 3472 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
          K.val ≠ 3592) → L.mem s' (wa u K) = L.mem s (wa u K)) := by
  have hP := J.iplaced
  have tH : ∀ t ∈ Z.T, TcbAddr t := fun t ht => J.sr.core.tcbs t ht
  have hRp : h ≠ 0#u64 → h ∈ Rp := fun c => (END.rep c).1
  have vnext : ∀ r ∈ Rp, (rNextA r).val = r.val + 16 := fun r hr => (replyNextPlaceA (Z := Z) hP.e hr).2
  have vq : q ≠ 0#u64 → (nScSc q).val = q.val + 32 := fun c => by
    have e : nScSc q = Notif.nScA q := rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val (hP.n.ntfn q (END.ntf c).1) (by simp)]; simp
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := by
    refine END.wr.mono fun c hc => ?_
    rcases hc with hc | ⟨c0, rfl⟩ | ⟨c0, rfl⟩ | ⟨c0, hc⟩
    · exact Or.inl (Or.inl hc)
    · exact Or.inr (Or.inl ⟨q, (END.ntf c0).1, by rw [vq c0]; omega, by rw [vq c0]; omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h, hRp c0, by rw [vnext _ (hRp c0)]; omega, by rw [vnext _ (hRp c0)]; omega⟩))
    · have hy := (END.yT c0).1
      have hfit := (tH yf hy).fits
      have hv : ∀ K : U64, K.val < 4096 → (wa yf K).val = yf.val + K.val := fun K hK => by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have key : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3664 → K.val ≠ 3672 → c = wa yf K →
          TcbStepWA Z.T c := by
        intro K k1 k2 k3 k4 e
        subst e
        refine ⟨yf, hy, by rw [hv K k2]; omega, by rw [hv K k2]; omega, fun x => ?_, fun x => ?_⟩
        · have := congrArg UScalar.val x
          rw [hv K k2, hv _ (by simp)] at this
          simp at this; omega
        · unfold runVcpuA at x
          have := congrArg UScalar.val x
          rw [hv K k2, hv _ (by simp)] at this
          simp at this; omega
      refine Or.inl (Or.inr ?_)
      rcases hc with (e | e | e) | e
      · exact key 256#u64 (by simp) (by simp) (by simp) (by simp) e
      · exact key 264#u64 (by simp) (by simp) (by simp) (by simp) e
      · exact key 272#u64 (by simp) (by simp) (by simp) (by simp) e
      · exact key 3472#u64 (by simp) (by simp) (by simp) (by simp) e
  have kb : L.ksb s' = L.ksb s := w.1
  -- the TCB words
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      (yf ≠ 0#u64 → u = yf → K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3472) →
      L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K k1 k2 k3 k4
    refine END.wr.mem_eq (field_aligned (tH u hu) k1 k2) ?_
    rintro (c | ⟨c0, c⟩ | ⟨c0, c⟩ | ⟨c0, c⟩)
    · exact J.tcbWord_offMA hu k1 k3 c
    · exact J.ipc_ne_tcbA hu k1 (Or.inl ⟨q, (END.ntf c0).1, by rw [vq c0]; omega, by rw [vq c0]; omega⟩) c
    · exact J.ipc_ne_tcbA hu k1 (Or.inr (Or.inr ⟨h, hRp c0, by rw [vnext _ (hRp c0)]; omega,
        by rw [vnext _ (hRp c0)]; omega⟩)) c
    · have hy := (END.yT c0).1
      have ne : ∀ K' : U64, K'.val < 4096 → (K'.val = 256 ∨ K'.val = 264 ∨ K'.val = 272 ∨ K'.val = 3472) →
          wa u K ≠ wa yf K' := by
        intro K' h4 h5
        refine field_ne (tH u hu) (tH yf hy) k1 h4 (fun e => ?_)
        have := k4 c0 e
        omega
      rcases c with (c | c | c) | c
      · exact ne 256#u64 (by simp) (by simp) c
      · exact ne 264#u64 (by simp) (by simp) c
      · exact ne 272#u64 (by simp) (by simp) c
      · exact ne 3472#u64 (by simp) (by simp) c
  have twS : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3464 ∧ K.val ≠ 3472 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
        K.val ≠ 3592) → L.mem s' (wa u K) = L.mem s (wa u K) :=
    fun u hu K k1 k2 k3 => tw u hu K k1 k2 ⟨by omega, by omega, by omega, by omega⟩
      (fun _ _ => ⟨by omega, by omega, by omega, by omega⟩)
  -- notification words but the unbound `SC` word
  have nw : ∀ r ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 → ¬ (q ≠ 0#u64 ∧ r = q ∧ K.val = 32) →
      L.mem s' (wa r K) = L.mem s (wa r K) := by
    intro r hr K k1 k2 k3
    have hna := hP.n.ntfn r hr
    have hv : (wa r K).val = r.val + K.val := Notif.nfield_val hna (by omega)
    have hw : IpcObjWA N E Rp (wa r K) := Or.inl ⟨r, hr, by omega, by omega⟩
    refine END.wr.mem_eq (Notif.nfield_aligned hna (by omega) k2) ?_
    rintro (c | ⟨c0, c⟩ | ⟨c0, c⟩ | ⟨c0, c⟩)
    · exact J.ipc_offMA hw c
    · have e := congrArg UScalar.val c
      rw [hv, vq c0] at e
      have a1 := hna.align
      have a2 := (hP.n.ntfn q (END.ntf c0).1).align
      exact k3 ⟨c0, UScalar.eq_of_val_eq (by omega), by omega⟩
    · have e := congrArg UScalar.val c
      rw [hv, vnext _ (hRp c0)] at e
      have := hP.nr r hr h (hRp c0)
      omega
    · have hy := (END.yT c0).1
      rcases c with (c | c | c) | c
      · exact J.ipc_ne_tcbA hy (K := 256#u64) (by simp) hw c.symm
      · exact J.ipc_ne_tcbA hy (K := 264#u64) (by simp) hw c.symm
      · exact J.ipc_ne_tcbA hy (K := 272#u64) (by simp) hw c.symm
      · exact J.ipc_ne_tcbA hy (K := 3472#u64) (by simp) hw c.symm
  -- the endpoint footprint but the yielder's three registers
  let Rg : U64 → Prop := fun c => yf ≠ 0#u64 ∧ ScConsumedRegsA yf c
  have ef : ∀ c, Aligned c → EFoot Z.T E Rp Bf c → ¬ Rg c → L.mem s' c = L.mem s c := by
    intro c al hf hr
    have offN : ∀ r ∈ N, ¬ (r.val ≤ c.val ∧ c.val < r.val + 64) := by
      intro r hr' hc
      rcases hf with ⟨e, he, x⟩ | ⟨rr, hrr, x⟩ | ⟨t, ht, x⟩ | x
      · have := hP.ne r hr' e he; omega
      · have := hP.nr r hr' rr hrr; omega
      · have := hP.n.disj r hr' t ht
        have : t.val ≤ c.val ∧ c.val < t.val + 4096 := by
          rcases x with x | x
          · exact ⟨x.1, by have := TF.range x; omega⟩
          · unfold TL at x; omega
        omega
      · have := hP.nb r hr' c x; omega
    refine END.wr.mem_eq al ?_
    rintro (x | ⟨c0, x⟩ | ⟨c0, x⟩ | ⟨c0, x⟩)
    · exact endpFootOffWrite J.sr.toSchedSRN J.ipcPlace hf x
    · exact offN q (END.ntf c0).1 (by rw [x, vq c0]; omega)
    · have v : c.val = h.val + 16 := by rw [x, vnext _ (hRp c0)]
      obtain ⟨h32, -, -⟩ := hP.e.rep h (hRp c0)
      rcases hf with ⟨e, he, y⟩ | ⟨rr, hrr, y⟩ | ⟨t, ht, y⟩ | y
      · have := hP.e.er e he h (hRp c0); omega
      · have := (hP.e.rep rr hrr).1; omega
      · have := hP.e.rt h (hRp c0) t ht
        have : t.val ≤ c.val ∧ c.val < t.val + 4096 := by
          rcases y with y | y
          · exact ⟨y.1, by have := TF.range y; omega⟩
          · unfold TL at y; omega
        omega
      · have := hP.e.br c y h (hRp c0); omega
    · rcases x with x | x
      · exact hr ⟨c0, x⟩
      · have hy := (END.yT c0).1
        have v : c.val = yf.val + 3472 := by
          have hfit := (tH yf hy).fits
          rw [x]
          show (wa yf 3472#u64).val = _
          rw [wa_valm]; simp; omega
        rcases hf with ⟨e, he, y⟩ | ⟨rr, hrr, y⟩ | ⟨t, ht, y⟩ | y
        · have := hP.e.et e he yf hy; omega
        · have := hP.e.rt rr hrr yf hy; omega
        · have r : t.val ≤ c.val ∧ c.val < t.val + 4096 := by
            rcases y with y | y
            · exact ⟨y.1, by have := TF.range y; omega⟩
            · unfold TL at y; omega
          by_cases e : t = yf
          · subst e
            rcases y with y | y
            · have := y.2
              rw [v, Nat.add_sub_cancel_left] at this
              unfold TOffN at this
              omega
            · unfold TL at y; omega
          · have := Endp.tcb_disj hP.e ht hy (Ne.symm e); omega
        · have := hP.e.bt c y yf hy; omega
  -- spec TCB keeps
  have TK : ∀ r x, σ.kheap r = some (.tcb x) → ∃ y, σ'.kheap r = some (.tcb y) ∧ y.tcbState = x.tcbState ∧
      y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer ∧ y.tcbFault = x.tcbFault ∧
      y.tcbPriority = x.tcbPriority ∧ y.tcbBoundNotification = x.tcbBoundNotification := by
    intro r x hx'
    obtain ⟨y, o, hy, c1, c2⟩ := END.tcb r x hx'
    refine ⟨y, hy, ?_⟩
    by_cases c : yf ≠ 0#u64 ∧ r = specPtr yf
    · rw [c1 c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [c2 c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have E' : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    have rk : ∀ r x, σ.kheap r = some (.reply x) → ∃ y, σ'.kheap r = some (.reply y) ∧ y.replyTcb = x.replyTcb := by
      intro r x hx'
      obtain ⟨o, ho, -⟩ := END.re r x hx'
      exact ⟨_, ho, rfl⟩
    by_cases c0 : yf = 0#u64
    · refine J.ep.frameX hP.e (fun c al hc => ef c al hc.1 fun x => x.1 c0)
        ⟨END.ep, rk, fun r x hx' => ?_, F.2.2⟩
      obtain ⟨y, o, hy, -, c2⟩ := END.tcb r x hx'
      refine ⟨y, hy, ?_⟩
      rw [c2 fun c => c.1 c0]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hy := (END.yT c0).1
    have hta := tH yf hy
    obtain ⟨x0, hx0, rel0⟩ := J.ep.tcb yf hy
    obtain ⟨y, o, hyk, c1, -⟩ := END.tcb _ _ hx0
    have ey := c1 ⟨c0, rfl⟩
    haveI : ∀ c, Decidable (ScConsumedRegsA yf c) := fun c => by unfold ScConsumedRegsA; infer_instance
    let y0 : Tcb := { y with tcbArch := x0.tcbArch }
    let σA : Fl4SpecA64.State Unit := updK σ' (specPtr yf) (.tcb y0)
    let mA : U64 → U64 := fun c => if ScConsumedRegsA yf c then L.mem s c else L.mem s' c
    have mAp : ∀ c, ScConsumedRegsA yf c → mA c = L.mem s c := fun c h => by simp [mA, h]
    have mAn : ∀ c, ¬ ScConsumedRegsA yf c → mA c = L.mem s' c := fun c h => by simp [mA, h]
    have far : ∀ r, r ≠ specPtr yf → σA.kheap r = σ'.kheap r := fun r hr => by
      change Function.update σ'.kheap (specPtr yf) _ r = _
      rw [Function.update_of_ne hr]
    have ne : ∀ r o', σ.kheap r = some o' → (∀ z, o' ≠ .tcb z) → r ≠ specPtr yf := fun r o' h' hn e => by
      rw [e, hx0] at h'; cases h'; exact hn _ rfl
    have R1 : EpStateRel Z.T E Rp Bf mA σA := by
      refine J.ep.frameX hP.e (fun c al hc => ?_) ⟨fun r x hx' => ?_, fun r x hx' => ?_, fun r x hx' => ?_, F.2.2⟩
      · by_cases cr : ScConsumedRegsA yf c
        · exact mAp c cr
        · exact (mAn c cr).trans (ef c al hc.1 fun x => cr x.2)
      · rw [far r (ne r _ hx' (fun _ e => by cases e))]; exact END.ep r x hx'
      · rw [far r (ne r _ hx' (fun _ e => by cases e))]; exact rk r x hx'
      · by_cases er : r = specPtr yf
        · subst er
          rw [hx0] at hx'
          cases hx'
          refine ⟨y0, Function.update_self _ _ _, ?_⟩
          simp only [y0, ey]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
        · obtain ⟨z, o', hz, -, c2⟩ := END.tcb r x hx'
          refine ⟨z, (far r er).trans hz, ?_⟩
          rw [c2 fun c => er c.2]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have rv : ∀ i : Fl4SpecA64.Register, (Endp.regA yf (regIdxA i)).val = yf.val + 256 + 8 * (regIdxA i).val :=
      fun i => regA_val hta (regIdxA_lt i)
    have kv : ∀ K : U64, K.val < 4096 → (wa yf K).val = yf.val + K.val := fun K hK => by
      have := hta.fits
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have inT : ∀ c, ScConsumedRegsA yf c → TF yf c := by
      intro c hc
      have key : ∀ K : U64, K.val = 256 ∨ K.val = 264 ∨ K.val = 272 → c = wa yf K → TF yf c := by
        intro K hK e
        have v := kv K (by omega)
        rw [e]
        refine ⟨by omega, ?_⟩
        rw [v, Nat.add_sub_cancel_left]
        unfold TOffN
        omega
      rcases hc with e | e | e
      · exact key _ (by simp) e
      · exact key _ (by simp) e
      · exact key _ (by simp) e
    have AG : Agree mA (L.mem s') (fun c => EFoot Z.T E Rp Bf c ∧ ¬ TF yf c) := fun c _ hc =>
      (mAn c fun cr => hc.2 (inT c cr)).symm
    have offR : ∀ K : U64, K.val < 4096 → 552 ≤ K.val → ¬ ScConsumedRegsA yf (wa yf K) := by
      intro K k1 k2 cr
      have no : ∀ K' : U64, K'.val < 552 → wa yf K ≠ wa yf K' := fun K' h' e => by
        have := congrArg UScalar.val e
        rw [kv K k1, kv K' (by omega)] at this
        omega
      rcases cr with e | e | e
      · exact no _ (by simp) e
      · exact no _ (by simp) e
      · exact no _ (by simp) e
    have same : ∀ c : U64, ∀ K : U64, K.val < 4096 → 552 ≤ K.val → c.val = yf.val + K.val → L.mem s' c = mA c := by
      intro c K k1 k2 e
      have : c = wa yf K := UScalar.eq_of_val_eq (e.trans (kv K k1).symm)
      rw [this]
      exact (mAn _ (offR K k1 k2)).symm
    obtain ⟨z, hz, rel1⟩ := R1.tcb yf hy
    have ez : z = y0 := by
      rw [show σA.kheap (specPtr yf) = some (.tcb y0) from Function.update_self _ _ _] at hz
      cases hz; rfl
    subst ez
    have X : TcbRelE Rp (L.mem s') yf y := by
      refine rel1.with_regsA hta (fun c al hc => ?_) rfl (fun i => ?_)
      · refine (mAn c fun cr => ?_).symm
        have key : ∀ K : U64, K.val = 256 ∨ K.val = 264 ∨ K.val = 272 → c ≠ wa yf K := by
          intro K hK e
          have v := kv K (by omega)
          rw [← e] at v
          have := hc.2
          omega
        rcases cr with e | e | e
        · exact key _ (by simp) e
        · exact key _ (by simp) e
        · exact key _ (by simp) e
      · have at_ : ∀ K : U64, K.val < 4096 → (regIdxA i).val * 8 + 256 = K.val → Endp.regA yf (regIdxA i) = wa yf K :=
          fun K k1 k2 => UScalar.eq_of_val_eq (by rw [rv, kv K k1]; omega)
        obtain ⟨-, v0, v1, v2⟩ := END.yT c0
        rw [ey]
        simp only [yieldDoneA, yieldRegA, archTcbSetRegisters, archTcbGetRegisters, archTcbContextGet,
          archTcbContextSet, badge_register, msg_info_register, badgeRegister, msgInfoRegister]
        by_cases i0 : i = .x0
        · subst i0
          rw [at_ 256#u64 (by simp) (by simp [regIdxA]),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self, v0]
          rfl
        by_cases ix1 : i = .x1
        · subst ix1
          rw [at_ 264#u64 (by simp) (by simp [regIdxA]), Function.update_self]
          exact v1
        by_cases ix2 : i = .x2
        · subst ix2
          rw [at_ 272#u64 (by simp) (by simp [regIdxA]), Function.update_of_ne (by decide), Function.update_self]
          exact v2
        rw [Function.update_of_ne ix1, Function.update_of_ne ix2, Function.update_of_ne i0]
        have n0 : (regIdxA i).val ≠ 0 ∧ (regIdxA i).val ≠ 1 ∧ (regIdxA i).val ≠ 2 := by
          revert i0 ix1 ix2
          cases i <;> simp [regIdxA]
        have lt := regIdxA_lt i
        have off : ¬ ScConsumedRegsA yf (Endp.regA yf (regIdxA i)) := by
          intro cr
          have no : ∀ K : U64, K.val = 256 ∨ K.val = 264 ∨ K.val = 272 → Endp.regA yf (regIdxA i) ≠ wa yf K := by
            intro K hK e
            have := congrArg UScalar.val e
            rw [rv, kv K (by omega)] at this
            omega
          rcases cr with e | e | e
          · exact no _ (by simp) e
          · exact no _ (by simp) e
          · exact no _ (by simp) e
        have keep : L.mem s' (Endp.regA yf (regIdxA i)) = L.mem s (Endp.regA yf (regIdxA i)) :=
          ef _ (a_reg hta i).1 (Or.inr (Or.inr (Or.inl ⟨yf, hy, Or.inl (a_reg hta i).2⟩))) fun x => off x.2
        rw [keep]
        exact rel0.regs i
    have ST : L.mem s' (stA yf) = mA (stA yf) := same _ 3328#u64 (by simp) (by simp) (by rw [val_st hta]; simp)
    have BL : L.mem s' (tBlockA yf) = mA (tBlockA yf) := same _ 3336#u64 (by simp) (by simp)
      (by rw [val_blk hta]; simp)
    have U := R1.upd_tcb hP.e hy y AG (Or.inr ⟨ST, BL⟩) X
    have eσ : updK σA (specPtr yf) (.tcb y) = σ' := by
      have : Function.update (Function.update σ'.kheap (specPtr yf) (some (.tcb y0))) (specPtr yf)
          (some (.tcb y)) = σ'.kheap := by
        rw [Function.update_idem, ← hyk, Function.update_eq_self]
      show ({ σ' with kheap := _ } : Fl4SpecA64.State Unit) = σ'
      rw [show Function.update σA.kheap (specPtr yf) (some (.tcb y)) = σ'.kheap from this]
    rwa [eσ] at U
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine ⟨fun r hr => ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx', rel⟩ := J.ntfn.ntfn r hr
      obtain ⟨o, ho, o1, o2⟩ := END.nt _ _ hx'
      have hna := hP.n.ntfn r hr
      have g : ∀ K : U64, K.val < 32 → K.val % 8 = 0 → L.mem s' (wa r K) = L.mem s (wa r K) :=
        fun K k1 k2 => nw r hr K (by omega) k2 (fun c => by omega)
      have bd : L.mem s' (nBoundA r) = L.mem s (nBoundA r) := by
        rw [Notif.nBoundA_eq]; exact g _ (by simp) (by simp)
      refine ⟨_, ho, ?_, ?_, ?_, ?_⟩
      · refine ntfnObjRel_frame4A rel.obj (by rw [Notif.epHeadA_eq]; exact g _ (by simp) (by simp))
          (by rw [Notif.epTSA_eq]; exact g _ (by simp) (by simp))
          (by rw [Notif.nBadgeA_eq]; exact g _ (by simp) (by simp)) fun y hy hm => ?_
        obtain ⟨hyT, -, -⟩ := rel.obj.blocked hm
        have hya := hP.e.tcb y hyT
        refine ⟨?_, ?_, ?_, ?_⟩
        · have e : stA y = wa y 3328#u64 := by rw [stA_eq]
          exact e ▸ twS y hyT 3328#u64 (by simp) (by simp) (by simp)
        · rw [Notif.tBlockA_eq]; exact twS y hyT _ (by simp) (by simp) (by simp)
        · rw [Notif.prevEp_eq]; exact twS y hyT _ (by simp) (by simp) (by simp)
        · rw [Notif.nextEp_eq]; exact twS y hyT _ (by simp) (by simp) (by simp)
      · change x.ntfnBoundTcb = _
        rw [bd]; exact rel.bound
      · rw [bd]; exact rel.bound_mem
      · change o = optRef (L.mem s' (nScA r))
        by_cases c : q ≠ 0#u64 ∧ specPtr r = specPtr q
        · have e : r = q := specPtr_inj c.2
          rw [o1 c, e, show nScA q = nScSc q from rfl, (END.ntf c.1).2]
          rfl
        · have keep : L.mem s' (nScA r) = L.mem s (nScA r) := by
            rw [Notif.nScA_eq]
            exact nw r hr _ (by simp) (by simp) (fun x => c ⟨x.1, by rw [x.2.1]⟩)
          rw [o2 c, keep]; exact rel.sc
    · obtain ⟨x, hx', rel⟩ := J.ntfn.tcb u hu
      obtain ⟨y, o, hy, c1, c2⟩ := END.tcb _ _ hx'
      refine ⟨y, hy, ?_⟩
      have hst : L.mem s' (stA u) = L.mem s (stA u) := by
        rw [show stA u = wa u 3328#u64 from by rw [stA_eq]]
        exact twS u hu _ (by simp) (by simp) (by simp)
      have hbl : L.mem s' (tBlockA u) = L.mem s (tBlockA u) := by
        rw [Notif.tBlockA_eq]; exact twS u hu _ (by simp) (by simp) (by simp)
      have hpr : L.mem s' (prioA u) = L.mem s (prioA u) := by
        rw [Notif.prioA_eq']; exact twS u hu _ (by simp) (by simp) (by simp)
      obtain ⟨y', hy', es, -, -, -, ep, -⟩ := TK _ _ hx'
      rw [hy] at hy'
      cases hy'
      refine ⟨by rw [hst, es]; exact rel.st, fun k hk' => by rw [hbl]; exact rel.blk k (es ▸ hk'), ?_,
        by rw [hpr, ep]; exact rel.prio⟩
      by_cases c : yf ≠ 0#u64 ∧ specPtr u = specPtr yf
      · have e : u = yf := specPtr_inj c.2
        rw [c1 c, e, badgeRegA_eq, (END.yT c.1).2.1]
        simp only [badgeOf, yieldDoneA, yieldRegA, archTcbSetRegisters, archTcbGetRegisters, archTcbContextGet,
          archTcbContextSet, badge_register, msg_info_register, badgeRegister, msgInfoRegister]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
        rfl
      · have keep : L.mem s' (badgeRegA u) = L.mem s (badgeRegA u) := by
          rw [badgeRegA_eq]
          exact tw u hu 256#u64 (by simp) (by simp) (by simp) (fun h0 e => absurd ⟨h0, by rw [e]⟩ c)
        rw [c2 c, keep]; exact rel.badge
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q' R' := by
    obtain ⟨Q0, R0, h0'⟩ := bk.1
    exact SchedQueuesInv.reQA h0' (by rw [J.tcbs]; exact H5.core)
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
    have x := (WP.spec_ok _).1 h0' hne asid
    exact ⟨x.al, x.om, x.sg, x.os, RegionOffNodes.ksb kb x.ks⟩
  have buf : BufCover st Z.T Bf s' σ' :=
    J.bufCover_wA END.wr (fun u hu K hK x => by
      have k4 : K.val < 4096 := by omega
      rcases x with x | ⟨c0, x⟩ | ⟨c0, x⟩ | ⟨c0, x⟩
      · exact J.tcbWord_offMA hu k4 (by omega) x
      · exact J.ipc_ne_tcbA hu k4 (Or.inl ⟨q, (END.ntf c0).1, by rw [vq c0]; omega, by rw [vq c0]; omega⟩) x
      · exact J.ipc_ne_tcbA hu k4 (Or.inr (Or.inr ⟨h, hRp c0, by rw [vnext _ (hRp c0)]; omega,
          by rw [vnext _ (hRp c0)]; omega⟩)) x
      · have hy := (END.yT c0).1
        have no : ∀ K' : U64, K'.val < 4096 → 224 ≤ K'.val → K'.val ≠ 3512 → wa u K ≠ wa yf K' :=
          fun K' h4 h5 h6 => field_ne (tH u hu) (tH yf hy) k4 h4 (fun _ => by omega)
        rcases x with (x | x | x) | x
        · exact no _ (by simp) (by simp) (by simp) x
        · exact no _ (by simp) (by simp) (by simp) x
        · exact no _ (by simp) (by simp) (by simp) x
        · exact no _ (by simp) (by simp) (by simp) x)
      (fun r y h' => by
        obtain ⟨y2, hy, -, f, g, -⟩ := TK r y h'
        exact ⟨y2, hy, f, g⟩)
  have bufAl : UtBufAlA Z.T σ' := fun u hu y hy => by
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
    obtain ⟨y', hy', -, -, e, -⟩ := TK _ _ hx0
    rw [hy] at hy'; cases hy'
    rw [e]; exact J.bufAl u hu x0 hx0
  have idle : IdleNoFaultA m σ' := fun c hc' => by
    obtain ⟨x0, hx0, hf⟩ := J.idleNoFault c hc'
    obtain ⟨y, hy, -, -, -, g, -⟩ := TK _ _ hx0
    exact ⟨y, hy, g.trans hf⟩
  have scCov : ScCovA Z.C m σ' := fun r y k h' => by
    obtain ⟨y', hy⟩ := F.2.1 r y k h'
    exact J.scCov r y' k hy
  have rv : RunVcpuInv st Z.T s' := J.runVcpu.rvSt fun y hy =>
    ⟨by rw [show stA y = wa y 3328#u64 from by rw [stA_eq]]
        exact twS y hy _ (by simp) (by simp) (by simp),
      twS y hy 3672#u64 (by simp) (by simp) (by simp)⟩
  have hvr : ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st s' r := by
    refine J.vr_specA bk hsub (fun sc _ r _ c _ _ x o hx' _ => ?_) E' (fun c hc => ?_)
    · obtain ⟨y, hy, es, -⟩ := TK _ _ hx'
      exact ⟨y, hy, es⟩
    · rw [show tReplyA c = wa c 3360#u64 from rfl]
      exact twS c hc _ (by simp) (by simp) (by simp)
  have j := J.j57_stepNWA w σ'
  have bq : BlkQueuedA Z.T E N (L.mem s') σ' := by
    obtain ⟨xh, kh, hxh⟩ := hpk
    have M : BlkMonoA P σ σ' := by
      refine ⟨fun u x hx => ?_, fun r y _ hy => END.ep r y hy, fun r y _ hy => ?_⟩
      · obtain ⟨y, hy, es, -⟩ := TK u x hx
        exact ⟨y, hy, Or.inl es⟩
      · obtain ⟨o, ho, -⟩ := END.nt r y hy
        exact ⟨_, ho, rfl⟩
    refine J.blkQ.finA M (fun u hu => ?_) (fun u hu => ?_) (fun y hy => ?_) (fun y q' hn => ?_)
    · obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
      exact ⟨x0, hx0⟩
    · rw [Notif.tBlockA_eq]; exact twS u hu _ (by simp) (by simp) (by simp)
    · rw [hxh] at hy; cases hy
    · rw [hxh] at hn; cases hn
  have J' := JStage3TA.of_schedWrSN (blkQ := bq) J (stack' := stack') hsub (Q := Q') (Rl := R')
    (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s') (a' := a) (σ' := σ') w F.1 F.2.1 Qk F.2.2 J.j.1.ar
    (fun _ _ => rfl) bufAl (J.ent_stepAcA w bk) sq poolOff H5 scCov E' ntfn reply buf idle END.mcp END.yield
    inv.sinv inv.sidle rv hvr nsw inv.sact j.1 (by rw [hQ7]; exact j.2)
  exact ⟨J', w, J.sigW_osKeepA w, twS⟩

set_option maxHeartbeats 3200000 in
/-- **The record across the final SC finaliser** (module docstring). -/
theorem JStage3TA.scFin_recA {ipa : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
    {p b : U64} (hp : p ∈ Z.C) (hni : specPtr p ≠ m.idleScOf m.curCore)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    objects.finalise_cap_object st ar s a (.SchedContext p b) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ1 σ2 σ3 σ4 σ' Q R Ac' stack',
        ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (specPtr p) σ).1 ∧
        ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (specPtr p) σ1).1 ∧
        ((), σ3) ∈ (schedContextUnbindReply (Z := Unit) (specPtr p) σ2).1 ∧
        ((), σ4) ∈ (schedContextUnbindYieldFrom (Z := Unit) (specPtr p) σ3).1 ∧
        ((), σ') ∈ (schedContextSetInactive (Z := Unit) (specPtr p) σ4).1 ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.2.1 a σ' m ∧
        OSKeep st OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.cpu r.2.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.2.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        Std6KeepA st Z H OS Bf s σ r.2.1 σ' ⦄ := by
  have hpS : p ∈ H.scs := by rw [J.scs]; exact hp
  have hp0 := J.scNZ p hp
  have hcc := J.curCore_lt hCs
  have hnm : scNameA m p = specPtr p := if_neg hni
  have hni' : scNameA m p ≠ idleScPtr := by rw [hnm]; exact J.sr.sch.scOff p hp hni
  obtain ⟨xs, ns, hk, hx⟩ := J.sr.scr.sc p hp
  have hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p) := by
    intro h0 e
    have ht : L.mem s (scTcbA p) ∈ Z.T := by rw [← J.tcbs]; exact J.blkA.2.2.1.2.2.yt.1 p hpS h0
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
  refine WP.spec_mono (WP.spec_and
    (Fl4ProofsA64.P1.K7.fin_sc.blk (ar := ar) hA s a p b true J.blkA hpS hp0 hna hidle)
    (J.scFin_schedA (b := b) hp hni hA hCs h1 hmax htu)) ?_
  rintro ⟨caps, s', a'⟩ ⟨⟨Ac', -, bk, -⟩, e0, ha, σ1, σ2, σ3, σ4, σ', Q', R', m1, m2, m3, m4, m5, H5, inv, nsw, F,
    q, h, yf, d, END⟩
  dsimp only at e0 ha H5 bk END ⊢
  have hP := J.iplaced
  have tH : ∀ t ∈ Z.T, TcbAddr t := fun t ht => J.sr.core.tcbs t ht
  have hRp : h ≠ 0#u64 → h ∈ Rp := fun c => (END.rep c).1
  have vnext : ∀ r ∈ Rp, (rNextA r).val = r.val + 16 := fun r hr => (replyNextPlaceA (Z := Z) hP.e hr).2
  have vq : q ≠ 0#u64 → (nScSc q).val = q.val + 32 := fun c => by
    have e : nScSc q = Notif.nScA q := rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val (hP.n.ntfn q (END.ntf c).1) (by simp)]; simp
  have hsub : ∀ c, ∀ r ∈ Function.update stack p [] c, r ∈ stack c := by
    intro c r hr
    by_cases e : c = p
    · subst e; rw [Function.update_self] at hr; cases hr
    · rwa [Function.update_of_ne e] at hr
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) (Function.update stack p []) := by
    have rw8 : ∀ r ∈ Rp, ∀ c : U64, c.val = r.val + 8 ∨ (c.val = r.val + 16 ∧ ¬ (h ≠ 0#u64 ∧ r = h)) →
        Aligned c → L.mem s' c = L.mem s c := by
      intro r hr c hc al
      obtain ⟨r32, -, -⟩ := hP.e.rep r hr
      have hw : IpcObjWA N E Rp c := Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)
      refine END.wr.mem_eq al ?_
      rintro (x | ⟨c0, x⟩ | ⟨c0, x⟩ | ⟨c0, x⟩)
      · exact J.ipc_offMA hw x
      · have v : c.val = q.val + 32 := by rw [x, vq c0]
        have := hP.nr q (END.ntf c0).1 r hr
        omega
      · have v : c.val = h.val + 16 := by rw [x, vnext _ (hRp c0)]
        obtain ⟨h32, -, -⟩ := hP.e.rep h (hRp c0)
        rcases hc with hc | ⟨hc, hn⟩
        · omega
        · exact hn ⟨c0, UScalar.eq_of_val_eq (by omega)⟩
      · have hy := (END.yT c0).1
        rcases x with (x | x | x) | x
        · exact J.ipc_ne_tcbA hy (K := 256#u64) (by simp) hw x.symm
        · exact J.ipc_ne_tcbA hy (K := 264#u64) (by simp) hw x.symm
        · exact J.ipc_ne_tcbA hy (K := 272#u64) (by simp) hw x.symm
        · exact J.ipc_ne_tcbA hy (K := 3472#u64) (by simp) hw x.symm
    have al : ∀ r ∈ Rp, ∀ c : U64, c.val = r.val + 8 ∨ c.val = r.val + 16 → Aligned c := by
      intro r hr c hc
      obtain ⟨r32, -, -⟩ := hP.e.rep r hr
      show c.val % 8 = 0
      omega
    have vprev : ∀ r ∈ Rp, (rPrevA r).val = r.val + 8 := fun r hr => (replyPrevPlaceA (Z := Z) hP.e hr).2
    obtain ⟨x, k, hxk, hhd⟩ := END.head
    have hh : (stack p).head?.map specPtr = optRefS h := by
      obtain ⟨⟨y, k', hy, hl⟩, -⟩ := J.reply.stackRel p hp
      rw [hxk] at hy
      cases hy
      rw [← hhd, hl, List.head?_map]
    refine ReplyStackRelA.unbindHeadA J.reply (fun d hd => replyPointerNonzeroA (Z := Z) hP.e hd)
      (fun d hd => by have := (hP.e.rep d hd).1; omega) hp hh
      (fun d hd => rw8 d hd _ (Or.inl (vprev d hd)) (al d hd _ (Or.inl (vprev d hd))))
      (fun d hd c => rw8 d hd _ (Or.inr ⟨vnext d hd, c⟩) (al d hd _ (Or.inr (vnext d hd))))
      (fun c => (END.rep c).2) ?_ ?_ (fun d hd => ?_) (fun d hd x' hx' => ?_)
    · obtain ⟨y, hy, e, -⟩ := END.sc _ _ _ hxk
      exact ⟨y, k, hy, e rfl⟩
    · intro c hc ne x' k' hx'
      obtain ⟨y, hy, -, e⟩ := END.sc _ _ _ hx'
      exact ⟨y, k', hy, e fun x => ne (J.sr.scp.inj c hc p hp x)⟩
    · obtain ⟨x', hx', -⟩ := J.ep.reply d hd
      exact ⟨x', hx'⟩
    · exact END.re _ _ hx'
  obtain ⟨xh, kh, hxh, -⟩ := END.head
  have Qk : QKeepA σ σ' := by
    refine ((((Sched.qk_of m1).trans (Sched.qk_of m2)).trans (Sched.qk_of m3)).trans (Sched.qk_of m4)).trans
      (Sched.setInactive_qA m5 fun y k e => ?_)
    obtain ⟨⟨x', n', hx', hl⟩, -⟩ := reply.stackRel p hp
    rw [hnm, e] at hx'
    cases hx'
    rw [hl, Function.update_self]
    rfl
  obtain ⟨J', w, osk, twS⟩ := J.rec_scEndA bk H5 inv nsw F Qk END.toG hsub reply ⟨xh, kh, hxh⟩ (fun _ _ => rfl)
  exact ⟨e0, ha, σ1, σ2, σ3, σ4, σ', Q', R', Ac', _, m1, m2, m3, m4, m5, J', osk, w.1, w.2.1, F,
    fun t ht => twS t ht 3664#u64 (by simp) (by simp) (by simp),
    fun {_} sub h => Std6GA.schedStepA J h sub w (J.sigW_osKeepA w) F⟩

end

end

end Fl4ProofsA64.P3
