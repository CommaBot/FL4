/-
P3 (aarch64, A64-P3 Untyped, full-record post, part B): **the scheduler relation `SchedSRA` after a creation**
(`JStage3A.sr`), with the new TCBs (inactive, unqueued, core 0) and SCs (zero, no refills, `CORE` word 0).

`sch`, `rest`, `thT`, the placement and the current thread come from the `JAtZAX` post (hypotheses here); the old
queues, SC objects and scheduler words are kept (`UtRtRdA`), the old spec objects too (`UtNewObjA`).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullPlaceA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- **`ScInvA` after a creation.** -/
theorem utRt_scInvA {m m' : McState} {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject}
    (h : ScInvA m σ) (O : UtNewObjA σ σ' P d) (hidt : m'.idleThreadOf = m.idleThreadOf)
    (hids : m'.idleScOf = m.idleScOf)
    (hdt : ∀ x, d = .tcb x → x.tcbSchedContext = none)
    (hds : ∀ y k, d = .schedContext y k → scActive y = false)
    (hdn : ∀ x, d = .notification x → x.ntfnSc = none) : ScInvA m' σ' := by
  have kt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have ks : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k) := fun p y k g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have hR := h.relKeep (σ' := σ') O.glob.rls (fun u _ x hx => ⟨x, kt _ _ hx, rfl⟩) (fun u _ x p hx hp => by
    obtain ⟨y, n, hy, -⟩ := h.back u x p hx hp
    rw [hy]; exact ks _ _ _ hy)
  have nis : ∀ p, NotIdleScA m p → NotIdleScA m' p := fun p g =>
    ⟨g.1, fun c hc => by rw [hids]; exact g.2 c hc⟩
  have nis' : ∀ p, NotIdleScA m' p → NotIdleScA m p := fun p g =>
    ⟨g.1, fun c hc => by rw [← hids]; exact g.2 c hc⟩
  have bsc : ∀ p y n, σ'.kheap p = some (.schedContext y n) → scActive y = true →
      σ.kheap p = some (.schedContext y n) := fun p y n g ha => by
    rcases O.back p _ g (fun _ _ e => by cases e) with g' | ⟨-, e⟩
    · exact g'
    · rw [hds y n e.symm] at ha; cases ha
  have btcb : ∀ u x p, σ'.kheap u = some (.tcb x) → x.tcbSchedContext = some p → σ.kheap u = some (.tcb x) :=
    fun u x p g hp => by
      rcases O.back u _ g (fun _ _ e => by cases e) with g' | ⟨-, e⟩
      · exact g'
      · rw [hdt x e.symm] at hp; cases hp
  have bn : ∀ q x, σ'.kheap q = some (.notification x) → x.ntfnSc ≠ none → σ.kheap q = some (.notification x) :=
    fun q x g ne => by
      rcases O.back q _ g (fun _ _ e => by cases e) with g' | ⟨-, e⟩
      · exact g'
      · exact absurd (hdn x e.symm) ne
  refine ⟨fun p y n g ha hp => h.refills p y n (bsc p y n g ha) ha hp, fun p y n g ha hp => ?_,
    fun q x g e => h.ntfnIdle q x (bn q x g (by rw [e]; exact fun c => by cases c)) e,
    fun q x g c hc e => h.ntfnIdleOf q x (bn q x g (by rw [e]; exact fun c => by cases c)) c hc
      (by rw [← hids]; exact e), hR.1, hR.2, fun u x p g hp => ?_, fun u x p g hp hni => ?_⟩
  · obtain ⟨a, b⟩ := h.rr p y n (bsc p y n g ha) ha hp
    exact ⟨a, fun c => b (nis' p c)⟩
  · obtain ⟨y, n, hy, e⟩ := h.back u x p (btcb u x p g hp) hp
    exact ⟨y, n, ks _ _ _ hy, e⟩
  · exact nis p (h.tcbScNotIdle u x p (btcb u x p g hp) hp (fun c hc => by rw [← hidt]; exact hni c hc))

/-- **`RdA` after a creation.** -/
theorem utRt_rdA {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (h : RdA σ) (O : UtNewObjA σ σ' P d)
    (hback : ∀ u x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p →
      ∃ y n, σ.kheap p = some (.schedContext y n))
    (hdt : ∀ x, d = .tcb x → ¬ inClassRSc x.tcbState x.tcbFault) : RdA σ' := by
  intro u x hx hc x' scp y n h1 h2 h3 h4 h5
  have ex : x' = x := by
    rw [hx] at h1
    cases h1
    rfl
  subst ex
  rcases O.back u _ hx (fun _ _ e => by cases e) with g | ⟨-, e⟩
  · obtain ⟨y0, n0, hy⟩ := hback u _ scp g h2
    have := (O.keep scp _ hy (fun _ _ e => by cases e)).symm.trans h3
    cases this
    rw [O.glob.rls] at h5
    have := h u _ g hc _ scp y n g h2 hy h4 h5
    unfold releasedSc at this ⊢
    rw [O.glob.time]; exact this
  · exact absurd hc (hdt _ e.symm)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`SchedCoreA` with new TCBs**: unqueued, of core 0 and priority 0. -/
theorem utRt_schedCoreA {T Tn Cs : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedCoreA st T Cs s Q R) (h0 : (0#u64 : U64) ∈ Cs) (hd : ∀ t ∈ Tn, t ∉ T)
    (ha : ∀ t ∈ Tn, TcbAddr t)
    (hn : ∀ c ∈ Cs, ∀ t ∈ Tn, t.val + 2 ^ 12 ≤ L.nodeBase s c ∨ L.nodeBase s c + 4288 ≤ t.val)
    (hw : ∀ t ∈ Tn, L.mem s (affA t) = 0#u64 ∧ L.mem s (prioA t) = 0#u64 ∧ L.mem s (inqA t) = 0#u64) :
    SchedCoreA st (T ∪ Tn) Cs s Q R := by
  have qm : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → ∀ t ∈ Q c p, t ∈ T := fun c hc p hp t ht =>
    ((h.ready c hc).1.rel p hp).mem t ht
  have rm : ∀ c ∈ Cs, ∀ t ∈ R c, t ∈ T := fun c hc t ht => (h.release c hc).mem t ht
  have z256 : (0#u64 : U64).val < 256 := by simp
  have notQ : ∀ t ∈ Tn, t ∉ Q (L.mem s (affA t)) (L.mem s (prioA t)) := fun t ht g => by
    rw [(hw t ht).1, (hw t ht).2.1] at g
    exact hd t ht (qm _ h0 _ z256 t g)
  have notR : ∀ t ∈ Tn, t ∉ R (L.mem s (affA t)) := fun t ht g => by
    rw [(hw t ht).1] at g
    exact hd t ht (rm _ h0 t g)
  refine ⟨fun t ht => ht.elim (h.tcbs t) (ha t), fun c hc => ?_, fun t ht => ?_, fun t ht => ?_, fun c hc => ?_,
    fun c hc => utQueue_monoA (h.release c hc) Set.subset_union_left, h.inQ, h.inR, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have n := h.nodes c hc
    exact ⟨n.align, n.fits, fun t ht => ht.elim (n.disj t) (hn c hc t)⟩
  · rcases ht with g | g
    · exact h.aff t g
    · rw [(hw t g).1]; exact h0
  · rcases ht with g | g
    · exact h.prio t g
    · rw [(hw t g).2.1]; simp
  · obtain ⟨⟨r, dj⟩, bm⟩ := h.ready c hc
    exact ⟨⟨fun p hp => utQueue_monoA (r p hp) Set.subset_union_left, dj⟩, bm⟩
  · rcases ht with g | g
    · exact h.queued t g
    · rw [(hw t g).2.2]
      exact ⟨fun c => absurd (by simp) c, fun c => absurd c (notQ t g)⟩
  · rcases ht with g | g
    · exact h.released t g
    · rw [(hw t g).2.2]
      exact ⟨fun c => absurd (by simp) c, fun c => absurd c (notR t g)⟩
  · rcases ht with g | g
    · exact h.excl t g
    · exact fun c => absurd c (notQ t g)

/-- **The new SCs of a creation**: their placement and zeroed words. -/
structure UtNewScA (st : machine.Store S) [L : LawfulStore st] (th' : TypedHeapA) (C Cn : Set U64) (m : McState)
    (s s' : S) (σ σ' : State Unit) : Prop where
  fresh : ∀ c ∈ Cn, c ∉ C
  nameEq : ∀ c ∈ Cn, scNameA m c = specPtr c
  notIdle : ∀ c ∈ Cn, ¬ IdleScA m c
  notIdlePtr : ∀ c ∈ Cn, specPtr c ≠ idleScPtr
  obj : ∀ c ∈ Cn, ∃ k, σ'.kheap (specPtr c) = some (.schedContext defaultSchedContext k) ∧
    ScRelWA st (IdleScA m c) s' c defaultSchedContext k
  core : ∀ c ∈ Cn, L.mem s' (scCoreA c) = 0#u64
  apart : ∀ c ∈ Cn, ∀ c' ∈ Cn, c ≠ c' → ∀ k k', σ'.kheap (specPtr c) = some (.schedContext defaultSchedContext k) →
    σ'.kheap (specPtr c') = some (.schedContext defaultSchedContext k') → ∀ a, ScObjA c k a → ¬ ScObjA c' k' a
  off : ∀ c ∈ Cn, ∀ k, σ'.kheap (specPtr c) = some (.schedContext defaultSchedContext k) → ∀ a, ScObjA c k a →
    (∀ p kd, th' p = some kd → a.val < p.val ∨ p.val + kd.size ≤ a.val) ∧
    (a.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ a.val) ∧
    (∀ c' ∈ C, ∀ x n, σ.kheap (scNameA m c') = some (.schedContext x n) → ¬ ScObjA c' n a)
  /-- The old SC objects are off the new typed heap. -/
  oldOff : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) → ∀ a, ScObjA c n a →
    ∀ p kd, th' p = some kd → a.val < p.val ∨ p.val + kd.size ≤ a.val

/-- **`SchedSRA` after a creation** (module docstring). -/
theorem utRt_fullSchedSRA {Z Z' : XSetsA} {Tn Cn : Set U64} {m m' : McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject}
    (H : SchedSRA st Z m κ s σ) (O : UtNewObjA σ σ' P d)
    (eT : Z'.T = Z.T ∪ Tn) (eC : Z'.C = Z.C ∪ Cn) (eCs : Z'.Cs = Z.Cs) (eQ : Z'.Q = Z.Q) (eR : Z'.R = Z.R)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hids : m'.idleScOf = m.idleScOf) (hidt : m'.idleThreadOf = m.idleThreadOf) (hcc : m'.curCore = m.curCore)
    (sch : SchedRelA (L := L) Z'.T Z'.C Z'.Cs Z'.curOf Z'.curScOf s' σ' m')
    (rest : SchedRestA (L := L) Z' s' σ' m')
    (thT : ∀ t, Z'.th t = some .tcb ↔ t ∈ Z'.T) (place : PlaceA Z'.th (L.ksb s'))
    -- the kept words
    (hm : ∀ a, Aligned a → SReadA st Z m s σ a → a ≠ nwA st s → L.mem s' a = L.mem s a)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    -- the new TCBs and SCs
    (hTd : ∀ t ∈ Tn, t ∉ Z.T) (hTa : ∀ t ∈ Tn, TcbAddr t)
    (hTnode : ∀ c ∈ Z.Cs, ∀ t ∈ Tn, t.val + 2 ^ 12 ≤ L.nodeBase s' c ∨ L.nodeBase s' c + 4288 ≤ t.val)
    (hTw : ∀ t ∈ Tn, L.mem s' (affA t) = 0#u64 ∧ L.mem s' (prioA t) = 0#u64 ∧ L.mem s' (inqA t) = 0#u64)
    (K : UtNewScA st Z'.th Z.C Cn m s s' σ σ')
    (hdt : ∀ x, d = .tcb x → x.tcbSchedContext = none ∧ x.tcbState = .inactive ∧ x.tcbFault = none)
    (hds : ∀ y k, d = .schedContext y k → scActive y = false)
    (hdn : ∀ x, d = .notification x → x.ntfnSc = none) :
    SchedSRA st Z' m' (fun c => if c ∈ Cn then 0#u64 else κ c) s' σ' := by
  have hname : ∀ c, scNameA m' c = scNameA m c := fun c => by unfold scNameA; rw [hids, hcc]
  have hidle : ∀ c, IdleScA m' c ↔ IdleScA m c := fun c => by unfold IdleScA; rw [hids]
  have hT := H.core.tcbs
  have kt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have ks : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k) := fun p y k g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have tK : ∀ t ∈ Z.T, ∀ k : U64, (k = 3520#u64 ∨ k = 3448#u64 ∨ k = 3432#u64 ∨ k = 3464#u64 ∨ k = 3592#u64 ∨
      k = 3480#u64 ∨ k = 3488#u64) → L.mem s' (wa t k) = L.mem s (wa t k) := by
    intro t ht k hk
    have al : Aligned (wa t k) := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact field_aligned (hT t ht) (by simp) (by simp)
    have hr : SReadA st Z m s σ (wa t k) := Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, k, hk, rfl⟩)))
    refine hm _ al hr (fun e => ?_)
    have n := H.core.nodes 0#u64 (by
      obtain ⟨k0, h0, -, h⟩ := H.csN
      exact (h 0#u64).2 (by simpa using h0))
    have f := (hT t ht).fits
    have kv : k.val < 4096 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have v : (wa t k).val = t.val + k.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have w := congrArg UScalar.val e
    rw [v, nodeAt_val n (by rw [debug_val]; omega), debug_val] at w
    rcases n.disj t ht with g | g <;> omega
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := fun c hc o h1 h2 h3 => by
    rw [nodeAt_of_ksb hks]; exact hnode c hc o h1 h2 h3
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k0, hk, -, h⟩ := H.csN
    exact (h 0#u64).2 (by simpa using hk)
  have core0 : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hks (fun y hy => ⟨tK y hy 3480#u64 (by simp), tK y hy 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 h3 => hnode c hc o h1 h2 (by omega)) (fun y hy => tK y hy 3592#u64 (by simp))
      (fun y hy => tK y hy 3520#u64 (by simp)) (fun y hy => tK y hy 3448#u64 (by simp))
  have core : SchedCoreA st Z'.T Z'.Cs s' Z'.Q Z'.R := by
    rw [eT, eCs, eQ, eR]
    exact utRt_schedCoreA core0 h0 hTd hTa hTnode hTw
  have curT : L.curW s' = L.curW s := by
    have := nK _ H.sch.cpuCs layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
    unfold LawfulStore.curW
    rw [hcpu]; exact this
  -- the SC relation
  have mfoot : ∀ a, Aligned a → ScFootA Z.C m σ a → L.mem s' a = L.mem s a := by
    intro a al hf
    refine hm a al (Or.inr (Or.inr (Or.inr (Or.inr hf)))) (fun e => ?_)
    obtain ⟨c, hc, x, n, hk, ha⟩ := hf
    have out := (H.scp.out c hc x n hk a ha).2
    have nd := H.core.nodes 0#u64 h0
    have w := congrArg UScalar.val e
    rw [nodeAt_val nd (by rw [debug_val]; omega), debug_val] at w
    unfold LawfulStore.nodeBase at w
    unfold ksSizeA at out
    simp at w
    omega
  have hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := fun c hc => by
    obtain ⟨x, n, hk, -⟩ := H.scr.sc c hc
    rw [hk]; exact ks _ _ _ hk
  have scr0 : ScStateRelA st Z.C m s' σ' := H.scr.frame mfoot hkc
  have scr : ScStateRelA st Z'.C m' s' σ' := by
    refine ⟨fun c hc => ?_⟩
    rw [eC] at hc
    rcases hc with hc | hc
    · obtain ⟨x, n, hk, r⟩ := scr0.sc c hc
      refine ⟨x, n, by rw [hname]; exact hk, ?_⟩
      rw [show IdleScA m' c = IdleScA m c from propext (hidle c)]
      exact r
    · obtain ⟨k, hk, r⟩ := K.obj c hc
      refine ⟨_, k, by rw [hname, K.nameEq c hc]; exact hk, ?_⟩
      rw [show IdleScA m' c = IdleScA m c from propext (hidle c)]
      exact r
  -- the SC placement
  have oldK : ∀ c ∈ Z.C, ∀ x n, σ'.kheap (scNameA m c) = some (.schedContext x n) →
      σ.kheap (scNameA m c) = some (.schedContext x n) := fun c hc x n g => by rwa [hkc c hc] at g
  have newK : ∀ c ∈ Cn, ∀ x n, σ'.kheap (scNameA m c) = some (.schedContext x n) →
      σ'.kheap (specPtr c) = some (.schedContext defaultSchedContext n) := fun c hc x n g => by
    rw [K.nameEq c hc] at g
    obtain ⟨k, hk, -⟩ := K.obj c hc
    have := g.symm.trans hk
    cases this
    exact hk
  have scp : ScPlacedA Z'.th (L.ksb s') Z'.C m' σ' := by
    refine ⟨fun c hc c' hc' e => ?_, fun c hc c' hc' ne x n x' n' g g' a ha ha' => ?_, fun c hc x n g a ha => ?_⟩
    · rw [hname, hname] at e
      rw [eC] at hc hc'
      rcases hc with hc | hc <;> rcases hc' with hc' | hc'
      · exact H.scp.inj c hc c' hc' e
      · rw [K.nameEq c' hc'] at e
        unfold scNameA at e
        split_ifs at e with g
        · exact absurd e.symm (K.notIdlePtr c' hc')
        · exact absurd (specPtr_inj e ▸ hc) (K.fresh c' hc')
      · rw [K.nameEq c hc] at e
        unfold scNameA at e
        split_ifs at e with g
        · exact absurd e (K.notIdlePtr c hc)
        · exact absurd (specPtr_inj e.symm ▸ hc') (K.fresh c hc)
      · rw [K.nameEq c hc, K.nameEq c' hc'] at e
        exact specPtr_inj e
    · rw [hname] at g g'
      rw [eC] at hc hc'
      rcases hc with hc | hc <;> rcases hc' with hc' | hc'
      · exact H.scp.disj c hc c' hc' ne x n x' n' (oldK c hc x n g) (oldK c' hc' x' n' g') a ha ha'
      · exact (K.off c' hc' n' (newK c' hc' x' n' g') a ha').2.2 c hc x n (oldK c hc x n g) ha
      · exact (K.off c hc n (newK c hc x n g) a ha).2.2 c' hc' x' n' (oldK c' hc' x' n' g') ha'
      · exact K.apart c hc c' hc' ne n n' (newK c hc x n g) (newK c' hc' x' n' g') a ha ha'
    · rw [hname] at g
      rw [eC] at hc
      rw [hks]
      rcases hc with hc | hc
      · have g0 := oldK c hc x n g
        exact ⟨K.oldOff c hc x n g0 a ha, (H.scp.out c hc x n g0 a ha).2⟩
      · obtain ⟨a1, a2, -⟩ := K.off c hc n (newK c hc x n g) a ha
        exact ⟨a1, a2⟩
  -- the node words naming SCs
  have csc : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) :=
    fun c hc => nK c hc _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have coreW : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = L.mem s (scCoreA c) := by
    intro c hc
    obtain ⟨x, n, hk, r⟩ := H.scr.sc c hc
    have pl := r.pl
    have h7 : 2 ^ 7 ≤ 2 ^ (n + minSchedContextBits) :=
      Nat.pow_le_pow_right (by norm_num) (by unfold minSchedContextBits; omega)
    have f := pl.fits
    have e : (scCoreA c).val = c.val + 16 := by
      unfold scCoreA
      rw [wa_valP, show layout.sc.CORE.val = 16 by simp [layout.sc.CORE]]
      exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (scCoreA c) := by
      show _ % 8 = 0
      have := pl.align
      have d : 8 ∣ 2 ^ (n + minSchedContextBits) := Nat.dvd_trans (by norm_num) (Nat.pow_dvd_pow 2
        (show 3 ≤ n + minSchedContextBits by unfold minSchedContextBits; omega))
      have : 8 ∣ c.val := Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero this)
      omega
    exact mfoot _ al ⟨c, hc, x, n, hk, by omega, by omega⟩
  refine
    { sch := ?_, rest := rest, scr := scr, scp := scp, thT := thT, place := place, csN := by rw [eCs]; exact H.csN,
      ksFit := by rw [hks]; exact H.ksFit, curT := by rw [curT, eT]; exact Or.inl H.curT, core := core,
      curOn := ?_, run := ?_, actOn := ?_, cscC := ?_,
      inv := utRt_scInvA H.inv O hidt hids (fun x e => (hdt x e).1) hds hdn, scCore := ?_, cscAll := ?_,
      rd := utRt_rdA H.rd O (fun u x p hx hp => by
        obtain ⟨y, n, hy, -⟩ := H.inv.back u x p hx hp
        exact ⟨y, n, hy⟩) (fun x e => by
        obtain ⟨-, e1, e2⟩ := hdt x e
        rw [e1, e2]
        rintro (g | ⟨_, g⟩ | ⟨_, _, g, -⟩ | ⟨_, _, _, g⟩) <;> simp [runnable] at g) }
  · exact
      { core := sch.core, cpuCs := sch.cpuCs, curOfW := sch.curOfW, curScOfW := sch.curScOfW, cur := sch.cur,
        csc := sch.csc, idle := sch.idle, idleOf := sch.idleOf, idleScOf := sch.idleScOf, act := sch.act,
        time := sch.time, aff := sch.aff, affT := sch.affT,
        tcb := fun t ht => by
          obtain ⟨x, hx, -, e⟩ := sch.tcb t ht
          exact ⟨x, hx, e⟩,
        sc := sch.sc, scOff := sch.scOff }
  · rw [curT, hcpu]
    exact (tK _ H.curT 3520#u64 (by simp)).trans H.curOn
  · refine ⟨fun dd p t g => ?_, fun t g => ?_⟩
    · rw [O.glob.rq] at g
      obtain ⟨x, hx, r⟩ := H.run.1 dd p t g
      exact ⟨x, kt _ _ hx, r⟩
    · rw [O.glob.rls] at g
      obtain ⟨x, hx, r⟩ := H.run.2 t g
      exact ⟨x, kt _ _ hx, r⟩
  · intro u hu
    rw [O.glob.act] at hu
    obtain ⟨a, b⟩ := H.actOn u hu
    exact ⟨by rw [eT]; exact Or.inl a, (tK u a 3520#u64 (by simp)).trans (b.trans hcpu.symm)⟩
  · rw [hcpu, csc _ H.sch.cpuCs, eC]
    exact Or.inl H.cscC
  · intro c hc
    rw [eC] at hc
    show L.mem s' (scCoreA c) = if c ∈ Cn then 0#u64 else κ c
    rcases hc with hc | hc
    · rw [ite_eq_right (fun g => K.fresh c g hc), coreW c hc]
      exact H.scCore c hc
    · rw [ite_eq_left hc]
      exact K.core c hc
  · intro c hc
    rw [eCs] at hc
    rw [csc c hc, eC]
    exact Or.inl (H.cscAll c hc)

end

end

end Fl4ProofsA64.P3
