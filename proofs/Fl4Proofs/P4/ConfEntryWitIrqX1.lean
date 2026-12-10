/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4 stage S1** (`ConfEntryWitIrqX1`, over `ConfEntryWitIrqX0`).

**Gate (this part): `PasRefined aagWX` at both witness worlds** `σ1D`, `σ1hD`. The idle thread and its context (`hi`) have no edge to or from any
other object: `Cw σ` collects the heap facts the proof needs (every held cap is null / the root CNode / the two thread-side caps and an idle slot
holds only null; no thread state, bound notification, reply, yield or VSpace edge; the two contexts point at their own thread), and
`cewx1_pasRefined` derives `PasRefined aagWX σ` from it. `σ1hD` differs from `σ1D` only in the idle TCB's registers.
Named premises: none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX0

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

/-- The two `hi` objects. -/
abbrev cewx1_I (p : ObjRef) : Prop := p = idleThreadPtr ∨ p = idleScPtr

theorem cewx1_objAbs_eq {x y : ObjRef} (h : cewx1_I x ↔ cewx1_I y) : aagWX.objAbs x = aagWX.objAbs y := by
  show (if cewx1_I x then ExL.hi else ExL.mid) = (if cewx1_I y then ExL.hi else ExL.mid)
  by_cases hx : cewx1_I x
  · rw [if_pos hx, if_pos (h.1 hx)]
  · rw [if_neg hx, if_neg (fun hy => hx (h.2 hy))]

theorem cewx1_nI_rT : ¬ cewx1_I rT.bv := by decide
theorem cewx1_nI_rS : ¬ cewx1_I rS.bv := by decide
theorem cewx1_nI_rC : ¬ cewx1_I rC.bv := by decide

/-- **The heap facts of `PasRefined aagWX`** (module docstring). -/
structure Cw (σ : State DetExt) : Prop where
  cap : ∀ sl c, capsOfState σ sl = some c →
    (cewx1_I sl.1 → c = .nullCap) ∧ (c = .nullCap ∨ c = rootCnCap ∨ c = .threadCap rT.bv ∨ c = .schedContextCap rS.bv 0)
  st : ∀ t tc, σ.kheap t = some (.tcb tc) → ∀ x, x ∉ tcbStToAuth tc.tcbState
  bd : ∀ t tc, σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none
  tsc : ∀ t tc sc, σ.kheap t = some (.tcb tc) → tc.tcbSchedContext = some sc → (cewx1_I t ↔ cewx1_I sc)
  sc : ∀ p s n, σ.kheap p = some (.schedContext s n) →
    (∀ t, s.scTcb = some t → (cewx1_I p ↔ cewx1_I t)) ∧ s.scReplies = [] ∧ s.scYieldFrom = none
  obj : ∀ p o, σ.kheap p = some o → (∀ x, o ≠ .notification x) ∧ (∀ x, o ≠ .reply x) ∧ ∀ v, o ≠ .archObj (.vcpu v)
  cdt : ∀ sl, σ.cdt sl = none
  asid : ∀ h, σ.archState.x64AsidTable h = none
  irq : ∀ i, ¬ cewx1_I (σ.interruptIrqNode i)

/-! ## `Cw` at the two worlds -/

theorem cewx1_cap_idle {i : CnodeIndex} {c : Cap} (p : ObjRef) (hI : cewx1_I p) (h : capsOfState σ1D (p, i) = some c) :
    c = .nullCap := by
  rcases hI with rfl | rfl
  · have hk : σ1D.kheap idleThreadPtr = some (.tcb idleTcbV) := kh1_idleT
    have h' : Fl4Spec.capOf (.tcb idleTcbV) i = some c := by simpa [capsOfState, hk] using h
    simp only [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply] at h'
    split_ifs at h' <;> simp_all [idleTcbV]
  · have hk : σ1D.kheap idleScPtr = some (.schedContext idleScV 0) := kh1_idleS
    have h' : Fl4Spec.capOf (.schedContext idleScV 0) i = some c := by simpa [capsOfState, hk] using h
    simp [Fl4Spec.capOf] at h'

theorem cewx1_kinds {p : ObjRef} {o : KernelObject} (h : σ1D.kheap p = some o) :
    (∀ x, o ≠ .notification x) ∧ (∀ x, o ≠ .reply x) ∧ ∀ v, o ≠ .archObj (.vcpu v) := by
  rcases kh1_objs (show kh1 p = some o from h) with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cewx1_irq_ne (i : Irq) : ¬ cewx1_I (σ1D.interruptIrqNode i) := by
  have e1 : idleThreadPtr.toNat = 18446744071562072064 := rfl
  have e2 : idleScPtr.toNat = 18446744071562096640 := rfl
  have hn : σ1D.interruptIrqNode i = Fl4Proofs.P3.JBoot.fIrqNode i := rfl
  rw [hn]
  intro h
  rcases fIrqNode_cases i with ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> rcases h with h | h <;> (have := congrArg BitVec.toNat h; omega)

theorem cewx1_cw : Cw σ1D where
  cap := fun sl c h => ⟨fun hI => cewx1_cap_idle sl.1 hI h, σ1_capsOfState h⟩
  st := fun t tc h x hx => by
    rcases kh1_tcb_of (show kh1 t = some (.tcb tc) from h) with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [tcbStToAuth, rootTcbV, idleTcbV] at hx
  bd := fun t tc h => by
    rcases kh1_tcb_of (show kh1 t = some (.tcb tc) from h) with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV]
  tsc := fun t tc sc h hs => by
    rcases kh1_tcb_of (show kh1 t = some (.tcb tc) from h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [rootTcbV] at hs; subst hs
      exact ⟨fun h => absurd h cewx1_nI_rT, fun h => absurd h cewx1_nI_rS⟩
    · simp [idleTcbV] at hs; subst hs
      exact ⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩
  sc := fun p s n h => by
    rcases kh1_sc_of (show kh1 p = some (.schedContext s n) from h) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨fun t ht => ?_, by simp [rootScV, idleScV, defaultSchedContext], by simp [rootScV, idleScV, defaultSchedContext]⟩
      simp [rootScV] at ht; subst ht
      exact ⟨fun h => absurd h cewx1_nI_rS, fun h => absurd h cewx1_nI_rT⟩
    · refine ⟨fun t ht => ?_, by simp [idleScV, defaultSchedContext], by simp [idleScV, defaultSchedContext]⟩
      simp [idleScV] at ht; subst ht
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩
  obj := fun _ _ h => cewx1_kinds h
  cdt := fun sl => σ1_cdt sl
  asid := fun _ => rfl
  irq := cewx1_irq_ne

theorem cewx1_cwH : Cw σ1hD where
  cap := fun sl c h => by rw [σ1hD_caps] at h; exact cewx1_cw.cap sl c h
  st := fun t tc h x => by
    by_cases e : t = idT.bv
    · subst e; rw [σ1hD_idle] at h; cases h; exact cewx1_cw.st idT.bv idleTcbV σ1D_idle x
    · rw [← σ1D_kheap e] at h; exact cewx1_cw.st t tc h x
  bd := fun t tc h => by
    by_cases e : t = idT.bv
    · subst e; rw [σ1hD_idle] at h; cases h; exact cewx1_cw.bd idT.bv idleTcbV σ1D_idle
    · rw [← σ1D_kheap e] at h; exact cewx1_cw.bd t tc h
  tsc := fun t tc sc h hs => by
    by_cases e : t = idT.bv
    · subst e; rw [σ1hD_idle] at h; cases h; exact cewx1_cw.tsc idT.bv idleTcbV sc σ1D_idle hs
    · rw [← σ1D_kheap e] at h; exact cewx1_cw.tsc t tc sc h hs
  sc := fun p s n h => by
    by_cases e : p = idT.bv
    · subst e; rw [σ1hD_idle] at h; cases h
    · rw [← σ1D_kheap e] at h; exact cewx1_cw.sc p s n h
  obj := fun p o h => by
    by_cases e : p = idT.bv
    · subst e; rw [σ1hD_idle] at h; cases h; simp
    · rw [← σ1D_kheap e] at h; exact cewx1_cw.obj p o h
  cdt := fun sl => cewx1_cw.cdt sl
  asid := fun h => cewx1_cw.asid h
  irq := cewx1_cw.irq

/-! ## `PasRefined aagWX` from `Cw` -/

theorem cewx1_pol {x y : ObjRef} (h : cewx1_I x ↔ cewx1_I y) (a : Auth) : (aagWX.objAbs x, a, aagWX.objAbs y) ∈ aagWX.policy :=
  Or.inl (cewx1_objAbs_eq h)

theorem cewx1_noVs {σ : State DetExt} (h : Cw σ) {q : ObjRef} (hr : VsReach σ q) : False := by
  induction hr with
  | pool hi p f h1 _ => rw [h.asid] at h1; cases h1
  | root pl r ko _ _ _ ih => exact ih
  | child q p ko _ _ _ ih => exact ih

theorem cewx1_vcpu {σ : State DetExt} (h : Cw σ) {v : ObjRef} {s : VcpuState} (hs : vcpuAt σ v = some s) : False := by
  unfold vcpuAt at hs
  split at hs
  · rename_i v' hk; exact (h.obj _ _ hk).2.2 v' rfl
  · cases hs

theorem cewx1_objs {σ : State DetExt} (h : Cw σ) {x y : ObjRef} {a : Auth} (e : StateObjsToPolicy σ x a y) :
    cewx1_I x ↔ cewx1_I y := by
  cases e with
  | caps ptr cap oref a hc ho _ =>
    obtain ⟨h1, h2⟩ := h.cap ptr cap hc
    by_cases hI : cewx1_I ptr.1
    · have := h1 hI; subst this; simp [objRefsAc, objRefs] at ho
    · rcases h2 with rfl | rfl | rfl | rfl
      · simp [objRefsAc, objRefs] at ho
      · simp [objRefsAc, objRefs, rootCnCap] at ho; subst ho
        exact ⟨fun h' => absurd h' hI, fun h' => absurd h' cewx1_nI_rC⟩
      · simp [objRefsAc, objRefs] at ho; subst ho
        exact ⟨fun h' => absurd h' hI, fun h' => absurd h' cewx1_nI_rT⟩
      · simp [objRefsAc, objRefs] at ho; subst ho
        exact ⟨fun h' => absurd h' hI, fun h' => absurd h' cewx1_nI_rS⟩
  | untyped ptr cap oref hc ho =>
    rcases (h.cap ptr cap hc).2 with rfl | rfl | rfl | rfl <;> simp [untypedRange] at ho
  | threadSt oref oref' st a hs hm =>
    obtain ⟨t, hT, rfl⟩ : ∃ t, tcbOf σ x = some t ∧ t.tcbState = st := by unfold tcbStates at hs; simpa using hs
    exact (h.st _ _ (kheap_of_tcbOf hT) _ hm).elim
  | bound oref oref' a hb _ =>
    obtain ⟨t, ht, hn⟩ := hb
    have := h.bd x t (kheap_of_tcbOf ht); rw [this] at hn; cases hn
  | cdt slot slot' hc => rw [h.cdt] at hc; cases hc
  | cdtDel slot slot' hc => rw [h.cdt] at hc; cases hc
  | hrefTcb t v hv => obtain ⟨s, hs, -⟩ := hv; exact (cewx1_vcpu h hs).elim
  | hrefVcpu v t hv => obtain ⟨s, hs, -⟩ := hv; exact (cewx1_vcpu h hs).elim
  | scTcb sc t hs => obtain ⟨s, n, hk, ht⟩ := hs; exact (h.sc x s n hk).1 y ht
  | tcbSc t sc hs =>
    obtain ⟨x', ht, hsc⟩ := hs
    exact (h.tsc y x' x (kheap_of_tcbOf ht) hsc).symm
  | ntfnSc n sc hs => obtain ⟨x', hk, -⟩ := hs; exact absurd rfl ((h.obj _ _ hk).1 x')
  | replyCapTcb ptr r t a hs =>
    obtain ⟨r', hc, -⟩ := hs
    rcases (h.cap ptr _ hc).2 with e | e | e | e <;> cases e
  | scReply sc r hs =>
    obtain ⟨s, n, hk, hr⟩ := hs; rw [(h.sc x s n hk).2.1] at hr; cases hr
  | replyTcb r t hs => obtain ⟨x', hk, -⟩ := hs; exact absurd rfl ((h.obj _ _ hk).2.1 x')
  | scYieldFrom sc t hs =>
    obtain ⟨s, n, hk, hy⟩ := hs; rw [(h.sc x s n hk).2.2] at hy; cases hy
  | vref p p' a hv => obtain ⟨ko, hr, -⟩ := hv; exact (cewx1_noVs h hr).elim

theorem cewx1_pasRefined {σ : State DetExt} (h : Cw σ) : PasRefined aagWX σ where
  wf := cewx_wf
  irqMap := fun i => by
    have := h.irq i
    show (if cewx1_I _ then ExL.hi else ExL.mid) = ExL.mid
    rw [if_neg this]
  domMap := fun _ _ _ => Set.mem_univ _
  objs := fun _ _ _ e => cewx1_pol (cewx1_objs h e) _
  asids := fun l a l' e => by
    cases e with
    | asid ptr a' asid hc _ => rcases (h.cap ptr _ hc).2 with e | e | e | e <;> cases e
    | pool asid poolptr ht _ => rw [h.asid] at ht; cases ht
    | lookup asid poolptr root ht _ => rw [h.asid] at ht; cases ht
  irqs := fun l a l' e => by
    cases e with
    | controlled ptr cap irq hc hi =>
      rcases (h.cap ptr _ hc).2 with rfl | rfl | rfl | rfl <;> simp [capIrqsControlled] at hi
  replyCapLabel := fun sl r rr hc => by
    rcases (h.cap sl _ hc).2 with e | e | e | e <;> cases e
  recvReplyLabel := fun t x ep r pl hk hs => by
    exact absurd (by rw [hs]; exact Or.inl rfl) (h.st t x hk (ep, .receive))
  replyGrantLabel := fun sl r rr hc => by
    rcases (h.cap sl _ hc).2 with e | e | e | e <;> cases e
  io := fun l a l' e => by
    cases e with
    | port ptr f la o p hc _ _ => rcases (h.cap ptr _ hc).2 with e | e | e | e <;> cases e
    | ctl ptr p hc => rcases (h.cap ptr _ hc).2 with e | e | e | e <;> cases e

theorem cewx1_refined : PasRefined aagWX σ1D := cewx1_pasRefined cewx1_cw
theorem cewx1_refinedH : PasRefined aagWX σ1hD := cewx1_pasRefined cewx1_cwH

end

end Fl4Proofs.P4
