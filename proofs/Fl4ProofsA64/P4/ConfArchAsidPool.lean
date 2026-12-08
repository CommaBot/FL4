/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2a-1: the ASID pool assignment** (l4v `perform_asid_pool_invocation_reads_respects`).

`write_same_pool`: both runs write the same ASID pool object at `p`; every equivalence is kept (the entries of a readable ASID agree because both
pools are the written one). `performAsidPoolInvocation_rr` (`assign`): the slot's object and the pool are readable (`PoolPre.own` gives the
second as owned); no `PoolPre.lookup` is needed (it is an integrity condition). No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcVsPool
import Fl4ProofsA64.P4.ConfWitArchMap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem write_same_pool (h : StatesEquivFor P Q R S s t) (p : ObjRef) (f : AsidPool) :
    StatesEquivFor P Q R S (updK s p (.archObj (.asidPool f))) (updK t p (.archObj (.asidPool f))) where
  kheap := fun x hx => by
    by_cases e : x = p
    · subst e; simp [updK]
    · simp [updK, Function.update_of_ne e, h.kheap x hx]
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := fun a ha hr => by
    obtain ⟨h1, h2⟩ := h.asids a ha hr
    refine ⟨h1, fun q hq => ?_⟩
    obtain ⟨h3, h4⟩ := h2 q hq
    by_cases e : q = p
    · subst e
      have hn : ∀ σ : State DetExt, asidPoolOf (updK σ q (.archObj (.asidPool f))) q = some f := fun σ => by
        simp [asidPoolOf, updK]
      rw [hn, hn]
      exact ⟨Iff.rfl, fun x y hx hy => by
        obtain rfl := (Option.some.inj hx).symm
        obtain rfl := (Option.some.inj hy).symm
        rfl⟩
    · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
  hyp := fun x hx => by
    obtain ⟨a, b, c⟩ := h.hyp x hx
    refine ⟨a, b, ?_⟩
    by_cases e : x = p
    · subst e
      have hn : ∀ σ : State DetExt, vcpuAt (updK σ x (.archObj (.asidPool f))) x = none := fun σ => by simp [vcpuAt, updK]
      unfold hwVcpuOf
      rw [hn, hn]
      rfl
    · rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.write_same_pool {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (p : ObjRef) (f : AsidPool) :
    ReadsEquiv aag (updK s p (.archObj (.asidPool f))) (updK t p (.archObj (.asidPool f))) :=
  { h with states := fun d hd => StatesEquivFor.write_same_pool (h.states d hd) p f }

theorem AffectsEquiv.write_same_pool {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (p : ObjRef)
    (f : AsidPool) : AffectsEquiv aag l (updK s p (.archObj (.asidPool f))) (updK t p (.archObj (.asidPool f))) :=
  fun hc => StatesEquivFor.write_same_pool (h hc) p f

/-- **`performAsidPoolInvocation`** (`assign`) respects `ReadsEquiv`: the slot's object and the pool are readable. -/
theorem performAsidPoolInvocation_rr (aag : PASA L) (l : L) (asid : Asid) (poolPtr : ObjRef) (ctSlot : CslotPtr) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead ctSlot.1 ∧ aag.canRead poolPtr)
      (performAsidPoolInvocation (.assign asid poolPtr ctSlot) : SMonad DetExt Unit) := by
  obtain ⟨cp, cref⟩ := ctSlot
  intro s t hI hA hs ht x hx y hy
  obtain ⟨hc, hp⟩ := hs
  refine ⟨rfl, ?_⟩
  unfold performAsidPoolInvocation at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨c1, e1⟩ := getCap_memC hy1
  obtain ⟨d1, f1⟩ := getCap_memC hz1
  have ek := kheap_eq_of_obs hI hA (Or.inl hc)
  have hcap : y1.1 = z1.1 := by
    have : capsOfState s (cp, cref) = capsOfState t (cp, cref) := by unfold capsOfState; simp only; rw [ek]
    exact Option.some.inj (c1.symm.trans (this.trans d1))
  obtain ⟨ptCap, s1⟩ := y1
  obtain ⟨ptCap', t1⟩ := z1
  simp only at e1 f1 hcap
  subst e1 f1 hcap
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨-, e2⟩ := vsAssert_mem hy2
  obtain ⟨-, f2⟩ := vsAssert_mem hz2
  subst e2 f2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  have e3 := pure_mem hy3
  have f3 := pure_mem hz3
  subst e3 f3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  obtain ⟨-, e4⟩ := vsAssert_mem hy4
  obtain ⟨-, f4⟩ := vsAssert_mem hz4
  subst e4 f4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨z5, hz5, g5⟩ := bind_mem g4
  obtain ⟨a5, b5⟩ := setCap_rr aag l hI hA hc hy5 hz5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨z6, hz6, g6⟩ := bind_mem g5
  have e6 := pure_mem hy6
  have f6 := pure_mem hz6
  subst e6 f6
  obtain ⟨f, hk, ex⟩ := storeAsidPoolEntry_mem h6
  obtain ⟨f', hk', ey⟩ := storeAsidPoolEntry_mem g6
  have e := kheap_eq_of_obs a5 b5 (Or.inl hp)
  rw [hk, hk'] at e
  have hf : f = f' := by
    have := Option.some.inj e
    cases this; rfl
  subst hf
  rw [ex, ey]
  exact ⟨a5.write_same_pool _ _, b5.write_same_pool _ _⟩

/-! ### The witness: the pair `pW` with an empty ASID pool at `qA` and a page-table cap in slot `(4, [true])` -/

def qA : ObjRef := 8192
def poolE : AsidPool := fun _ => none
def capPT : Cap := .archObjectCap (.pageTableCap pX .vsRootPtT none)

def pP (o : Notification) : State DetExt := updK (pW o) qA (.archObj (.asidPool poolE))
def pC (o : Notification) : State DetExt := updHeap (pP o) 4 (.cnode 1 (Function.update csF [true] (some capPT)))

theorem pP_k4 (o : Notification) : (pP o).kheap 4 = some (.cnode 1 csF) := by
  show Function.update (pW o).kheap qA (some (.archObj (.asidPool poolE))) 4 = _
  rw [Function.update_of_ne (show (4 : ObjRef) ≠ qA by decide)]
  exact pW_k4 o

theorem pP_refined {o : Notification} (ho : o = nIdle ∨ o = nAct) : PasRefined aagP (pP o) := by
  have ch : ∀ x, (pP o).kheap x ≠ (pW o).kheap x → x = qA := fun x hx => by
    by_contra e
    exact hx (by simp [pP, updK, Function.update_of_ne e])
  refine PasRefined.of_noEdgeHeap (pW_refined ho) (fun x hx => Or.inl ?_) (fun x t hx ht => ?_) rfl rfl rfl
  · rw [ch x hx]
    show NoEdgeObj (some (.archObj (.asidPool poolE)))
    exact ⟨fun idx cap h => by simp [capOf] at h, fun t h => by simp at h, fun vc h => by simp at h, fun sc n h => by simp at h,
      fun n h => by simp at h, fun r h => by simp at h, fun sc n h => by simp at h,
      fun e h => h.elim, fun r ⟨lo, h⟩ => by simp [poolE] at h⟩
  · rw [ch x hx] at ht
    simp [pP, updK] at ht

theorem pC_refined {o : Notification} (ho : o = nIdle ∨ o = nAct) : PasRefined aagP (pC o) :=
  PasRefined.of_setCap (pP_refined ho) (pP_k4 o) (cref := [true]) (c := capPT)
    (ko' := .cnode 1 (Function.update csF [true] (some capPT)))
    ⟨rfl, rfl, by simp [dom, csF]⟩
    ⟨fun a o' h ha => by
        have : o' = pX := by
          simp [objRefsAc, archObjRefsAc, aobjRef, capPT] at h
          first | exact h | exact h.symm
        subst this; simp [aagP, wAag, gD, pX],
      fun o' h => by simp [untypedRange, capPT] at h, fun r r' rep t a h => by simp [capPT] at h,
      fun r r' h => by simp [capPT] at h, fun r r' h => by simp [capPT] at h,
      fun a asid h hs => by
        simp [capPT] at h; subst h; simp [acapAsid] at hs,
      fun i h => by simp [capIrqsControlled, capPT] at h⟩

end

end Fl4ProofsA64.P4
