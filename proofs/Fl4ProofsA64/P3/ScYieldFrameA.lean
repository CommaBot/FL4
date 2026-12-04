/-
P3 (AArch64): the write frames for the MCP and yield-link words.
-/
import Fl4ProofsA64.P3.ScYieldRelA
import Fl4ProofsA64.P3.ScConsumeMsgA
import Fl4ProofsA64.P1.S1aEpoch
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The bound TCB is local by the SC/TCB affinity equality. -/
theorem yield_local_target_of_scAffA {T : Set U64} {s : S}
    (H : ScAff st T s) {t sc : U64} (ht : t ∈ T)
    (h0 : sc ≠ 0#u64) (hsc : L.mem s (scA t) = sc)
    (hc : L.mem s (scCoreA sc) = L.cpu s) :
    L.mem s (affA t) = L.cpu s := by
  rw [H.core_eq ht (fun h => h0 (hsc.symm.trans h)), hsc, hc]

theorem yieldTcbOffA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) :
    ((wa t K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa t K).val) ∧
      ¬ ScFootA Z.C m σ (wa t K) := by
  have hv := field_val (H.core.tcbs t ht) hK
  constructor
  · have h := H.tcb_ks ht
    rw [hv]
    omega
  · intro h
    have hn := H.scp.th_out h ((H.thT t).2 ht)
    simp only [ObjKindA.size] at hn
    rw [hv] at hn
    omega

/-- A TCB's state, MCP and yield target are outside the scheduler write footprint. -/
theorem yieldTcbNotMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T)
    (hK : K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) :
    ¬ MWrA (st := st) Z m σ s (wa t K) := by
  have hb : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> decide
  obtain ⟨hks, hsc⟩ := yieldTcbOffA H ht hb
  refine not_mwrA hsc (fun u hu => ?_) hks
  have field {k : U64} (hk : k.val < 4096) (hne : K.val ≠ k.val) :
      wa t K ≠ wa u k := field_ne (H.core.tcbs t ht) (H.core.tcbs u hu) hb hk (fun _ => hne)
  refine ⟨field (by decide) ?_, field (by decide) ?_, field (by decide) ?_, field (by decide) ?_⟩ <;>
    rcases hK with rfl | rfl | rfl <;> decide

/-- (item 9) A TCB's flags word is outside the scheduler write footprint. -/
theorem yieldFlagsNotMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) :
    ¬ MWrA (st := st) Z m σ s (flagsA t) := by
  have hb : (3456#u64).val < 4096 := by decide
  obtain ⟨hks, hsc⟩ := yieldTcbOffA H ht hb
  refine not_mwrA hsc (fun u hu => ?_) hks
  have field {k : U64} (hk : k.val < 4096) (hne : (3456#u64).val ≠ k.val) :
      wa t 3456#u64 ≠ wa u k := field_ne (H.core.tcbs t ht) (H.core.tcbs u hu) hb hk (fun _ => hne)
  exact ⟨field (by decide) (by decide), field (by decide) (by decide), field (by decide) (by decide),
    field (by decide) (by decide)⟩

theorem yieldWordOffReadA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) :
    ¬ SReadA st Z m s σ (yieldA t) := by
  change ¬ SReadA st Z m s σ (wa t 3472#u64)
  obtain ⟨hks, hsc⟩ := yieldTcbOffA H ht (K := 3472#u64) (by decide)
  have glob {k : U64} (hk : k.val < ksSizeA) : wa t 3472#u64 ≠ wa (L.ksb s) k := by
    intro e
    have hf := H.ksFit
    have hv : (wa (L.ksb s) k).val = (L.ksb s).val + k.val := by rw [wa_valm]; omega
    rw [e, hv] at hks
    omega
  rintro (⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, k, hk, e⟩ | h)
  · have hv := H.node_in hc ho
    rw [e] at hks
    omega
  · exact glob (by decide) e
  · exact glob (by decide) e
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact field_ne (H.core.tcbs t ht) (H.core.tcbs u hu) (by decide) (by decide) (fun _ => by decide) e
  · exact hsc h

/-- Memory at the state, MCP and yield words is unchanged by the ordinary
scheduler footprint and a one-word reply. -/
theorem yieldWordKeepA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {v : U64} (hv : v ∈ Z.T)
    (hw : WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA v b))
    {t K : U64} (ht : t ∈ Z.T) (hK : K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) :
    L.mem s' (wa t K) = L.mem s (wa t K) := by
  refine hw.mem_eq (field_aligned (H.core.tcbs t ht) ?_ ?_) ?_
  · rcases hK with rfl | rfl | rfl <;> decide
  · rcases hK with rfl | rfl | rfl <;> decide
  · rintro (h | h)
    · exact yieldTcbNotMWrA H ht hK h
    · rcases h with h | h | h <;> rcases hK with rfl | rfl | rfl <;>
        exact field_ne (H.core.tcbs t ht) (H.core.tcbs v hv) (by decide) (by decide) (fun _ => by decide) h

/-- (item 9) The flags word is unchanged by the ordinary scheduler footprint and a one-word reply. -/
theorem yieldFlagsKeepA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {v : U64} (hv : v ∈ Z.T)
    (hw : WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA v b))
    {t : U64} (ht : t ∈ Z.T) : L.mem s' (flagsA t) = L.mem s (flagsA t) := by
  refine hw.mem_eq (field_aligned (H.core.tcbs t ht) (K := 3456#u64) (by decide) (by decide)) ?_
  rintro (h | h)
  · exact yieldFlagsNotMWrA H ht h
  · rcases h with h | h | h <;>
      exact field_ne (H.core.tcbs t ht) (H.core.tcbs v hv) (K1 := 3456#u64) (by decide) (by decide)
        (fun _ => by decide) h

end

/-- Replacing the registers or yield target of an existing TCB leaves
its scheduling fields and IPC classification unchanged. -/
theorem yieldTcbStepA {σ : State Unit} {p : ObjRef} {x z : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (hsc : z.tcbSchedContext = x.tcbSchedContext)
    (hd : z.tcbDomain = x.tcbDomain) (hp : z.tcbPriority = x.tcbPriority)
    (hs : z.tcbState = x.tcbState) (hf : z.tcbFault = x.tcbFault) :
    SStepA σ (updKSc σ p (.tcb z)) ∧ NoBlockESc σ (updKSc σ p (.tcb z)) := by
  let σ' := updKSc σ p (.tcb z)
  have hh : σ'.kheap p = some (.tcb z) := updKSc_same _ _ _
  have far : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q hq => by simp [σ', updKSc, hq]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    fun q y n hq => far q (fun e => by rw [e, hk] at hq; cases hq),
    ?_, fun q y n hq => (far q (fun e => by rw [e, hh] at hq; cases hq)).symm, ?_, ?_⟩, ?_⟩
  · intro q y hq
    by_cases e : q = p
    · subst q
      rw [hk] at hq
      cases hq
      exact ⟨z, hh, hsc, hd, hp⟩
    · exact ⟨y, (far q e).trans hq, rfl, rfl, rfl⟩
  · intro q y hq
    by_cases e : q = p
    · exact ⟨x, e.symm ▸ hk⟩
    · exact ⟨y, (far q e).symm.trans hq⟩
  · intro q y hq
    exact ⟨y, (far q (fun e => by rw [e, hh] at hq; cases hq)).symm.trans hq, rfl⟩
  · intro q y w h1 h2
    by_cases e : q = p
    · subst q
      rw [hk] at h1
      rw [hh] at h2
      cases h1
      cases h2
      exact Or.inl ⟨hs, by rw [hf, hs]; exact id⟩
    · rw [far q e, h1] at h2
      cases h2
      exact Or.inl ⟨rfl, id⟩

/-- Transport the independent relations across steps preserving their
word and heap projections. -/
theorem yieldFrameA {T C : Set U64} {m : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (M : McpRelA T m mem σ) (Y : YieldRelA T C m mem σ)
    (hm : ∀ t ∈ T, mem' (mcpA t) = mem (mcpA t) ∧ mem' (flagsA t) = mem (flagsA t))
    (hy : ∀ t ∈ T, mem' (yieldA t) = mem (yieldA t))
    (htcb : ∀ t ∈ T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
      ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
        x'.tcbMcpriority = x.tcbMcpriority ∧ x'.tcbYieldTo = x.tcbYieldTo ∧ x'.tcbFlags = x.tcbFlags)
    (hsc : ∀ c ∈ C, ∃ y n y', σ.kheap (scNameA m c) = some (.schedContext y n) ∧
      σ'.kheap (scNameA m c) = some (.schedContext y' n) ∧ y'.scYieldFrom = y.scYieldFrom) :
    McpRelA T m mem' σ' ∧ YieldRelA T C m mem' σ' := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨x, hx, h, hf⟩ := M t ht
    obtain ⟨x', hx', h', _, hf'⟩ := htcb t ht x hx
    exact ⟨x', hx', by rw [(hm t ht).1, h', h], fun g => (hf g).keep (hm t ht).2 hf'⟩
  · intro t ht
    obtain ⟨x, hx, h⟩ := Y.tcb t ht
    obtain ⟨x', hx', _, h', _⟩ := htcb t ht x hx
    exact ⟨x', hx', by rw [hy t ht, h', h]⟩
  · intro t ht h
    rw [hy t ht] at h ⊢
    obtain ⟨hc, y, n, h1, h2⟩ := Y.toSc t ht h
    obtain ⟨z, k, z', hz, hz', he⟩ := hsc _ hc
    rw [h1] at hz
    cases hz
    exact ⟨hc, z', n, hz', he.trans h2⟩
  · intro c hc y n h p e
    obtain ⟨z, k, z', hz, hz', he⟩ := hsc c hc
    rw [h] at hz'
    cases hz'
    obtain ⟨t, ht, hp, hc'⟩ := Y.frm c hc z n hz p (he.symm.trans e)
    exact ⟨t, ht, hp, (hy t ht).trans hc'⟩

end

end Fl4ProofsA64.P3.Sched
