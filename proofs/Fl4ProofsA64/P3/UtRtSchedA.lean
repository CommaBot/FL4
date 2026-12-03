/-
P3 (aarch64, A64-P3 Untyped W5): **the scheduler and VCPU records after a retype's creation**.

A retype adds new TCBs, SCs or VCPUs that nothing refers to: a new TCB is `default_tcb` over zero words (affinity 0
in the view, D5), a new SC the default SC bound to nothing, a new VCPU unbound.

* `utRtMA`: the view after the creation (`tcbAffinity` of the new TCBs is `some 0`).
* `utRt_schedRelA`, `utRt_schedRestA`, `utRt_vcpuCoreA`: `SchedRelA`, `SchedRestA`, `VcpuCoreA` over the grown sets.

Hypotheses: the creation keeps the old objects' words and spec objects and the scheduler globals; each new object's
spec default and words; no new SC is at the view's idle SC or at `idle_sc_ptr`. No named premise. New definitions
and theorems only.
-/
import Fl4ProofsA64.P3.JointA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The view after a creation that made the TCBs `Tn`. -/
def utRtMA (m : Fl4SpecA64.McState) (Tn : Set U64) : Fl4SpecA64.McState :=
  { m with tcbAffinity := fun p => if ∃ t ∈ Tn, specPtr t = p then some 0 else m.tcbAffinity p }

theorem utRtMA_scRen (m : Fl4SpecA64.McState) (Tn : Set U64) (p : U64) : scRenA (utRtMA m Tn) p = scRenA m p := rfl

theorem utRtMA_optSc (m : Fl4SpecA64.McState) (Tn : Set U64) (w : U64) : optScA (utRtMA m Tn) w = optScA m w := rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`SchedRelA` after the creation.** -/
theorem utRt_schedRelA {T Tn C Cn Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    {s s' : S} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (h : SchedRelA (L := L) T C Cs curOf curScOf s σ m)
    -- the creation keeps
    (kcpu : L.cpu s' = L.cpu s)
    (knode : ∀ c ∈ Cs, ∀ o : U64, o = layout.node.CUR_THREAD ∨ o = layout.node.CUR_SC ∨
      o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC → L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o))
    (kidle : L.idleW s' = L.idleW s) (kact : L.actionW s' = L.actionW s) (ktime : L.curTime s' = L.curTime s)
    (kt : ∀ t ∈ T, L.mem s' (affA t) = L.mem s (affA t) ∧ L.mem s' (stA t) = L.mem s (stA t) ∧
      L.mem s' (scA t) = L.mem s (scA t))
    (kc : ∀ c ∈ C, L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64))
    (kth : ∀ t ∈ T, σ'.kheap (specPtr t) = σ.kheap (specPtr t))
    (kch : ∀ c ∈ C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c))
    (kσ : σ'.curThread = σ.curThread ∧ σ'.curSc = σ.curSc ∧ σ'.idleThread = σ.idleThread ∧
      σ'.schedulerAction = σ.schedulerAction ∧ σ'.curTime = σ.curTime)
    -- the new threads
    (hnt : ∀ t ∈ Tn, (L.mem s' (affA t)).val = 0 ∧ L.mem s' (stA t) = 0#u64 ∧ L.mem s' (scA t) = 0#u64 ∧
      ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = .inactive ∧ x.tcbSchedContext = none)
    -- the new SCs
    (hnc : ∀ c ∈ Cn, L.mem s' (wa c 24#u64) = 0#u64 ∧ specPtr c ≠ m.idleScOf m.curCore ∧
      specPtr c ≠ Fl4SpecA64.idleScPtr ∧ ∃ y k, σ'.kheap (specPtr c) = some (.schedContext y k) ∧ y.scTcb = none) :
    SchedRelA (L := L) (T ∪ Tn) (C ∪ Cn) Cs curOf curScOf s' σ' (utRtMA m Tn) := by
  obtain ⟨σ1, σ2, σ3, σ4, σ5⟩ := kσ
  have aff0 : ∀ t ∈ Tn, (utRtMA m Tn).tcbAffinity (specPtr t) = some 0 := fun t ht =>
    ite_eq_left (⟨t, ht, rfl⟩ : ∃ u ∈ Tn, specPtr u = specPtr t)
  refine
    { core := by rw [kcpu]; exact h.core
      cpuCs := by rw [kcpu]; exact h.cpuCs
      curOfW := fun c hc => by rw [knode c hc _ (Or.inl rfl)]; exact h.curOfW c hc
      curScOfW := fun c hc => by
        rw [knode c hc _ (Or.inr (Or.inl rfl)), utRtMA_scRen]; exact h.curScOfW c hc
      cur := by rw [σ1]; exact h.cur
      csc := by rw [σ2]; exact h.csc
      idle := by rw [σ3, kidle]; exact h.idle
      idleOf := fun c hc => by rw [knode c hc _ (Or.inr (Or.inr (Or.inl rfl)))]; exact h.idleOf c hc
      idleScOf := fun c hc => by rw [knode c hc _ (Or.inr (Or.inr (Or.inr rfl)))]; exact h.idleScOf c hc
      act := by rw [σ4, kact]; exact h.act
      time := by rw [σ5, ktime]; exact h.time
      aff := fun t ht => ?_
      affT := fun p c hp => ?_
      tcb := fun t ht => ?_
      sc := fun c hc => ?_
      scOff := fun c hc ne => ?_ }
  · by_cases hn : t ∈ Tn
    · rw [aff0 t hn, (hnt t hn).1]
    · have ho : t ∈ T := ht.resolve_right hn
      have e : (utRtMA m Tn).tcbAffinity (specPtr t) = m.tcbAffinity (specPtr t) :=
        ite_eq_right (fun ⟨u, hu, e⟩ => hn (specPtr_inj e ▸ hu))
      rw [e, (kt t ho).1]
      exact h.aff t ho
  · change (if ∃ t ∈ Tn, specPtr t = p then some 0 else m.tcbAffinity p) = some c at hp
    split at hp
    case isTrue g =>
      obtain ⟨t, ht, e⟩ := g
      exact ⟨t, Or.inr ht, e⟩
    case isFalse =>
      obtain ⟨t, ht, e⟩ := h.affT p c hp
      exact ⟨t, Or.inl ht, e⟩
  · by_cases hn : t ∈ Tn
    · obtain ⟨-, h1, h2, x, hx, e1, e2⟩ := hnt t hn
      refine ⟨x, hx, ?_, ?_⟩
      · rw [h1, e1]; rfl
      · rw [h2, e2]; rfl
    · have ho : t ∈ T := ht.resolve_right hn
      obtain ⟨x, hx, e1, e2⟩ := h.tcb t ho
      refine ⟨x, (kth t ho).trans hx, by rw [(kt t ho).2.1]; exact e1, ?_⟩
      rw [(kt t ho).2.2, utRtMA_optSc]
      exact e2
  · rw [utRtMA_scRen]
    rcases hc with ho | hn
    · obtain ⟨y, k, hy, e⟩ := h.sc c ho
      exact ⟨y, k, (kch c ho).trans hy, by rw [kc c ho]; exact e⟩
    · obtain ⟨h1, h2, -, y, k, hy, e⟩ := hnc c hn
      have er : scRenA m c = specPtr c := ite_eq_right h2
      refine ⟨y, k, by rw [er]; exact hy, ?_⟩
      rw [h1, e]; rfl
  · rcases hc with ho | hn
    · exact h.scOff c ho ne
    · exact (hnc c hn).2.2.1

/-- **`SchedRestA` after the creation.** -/
theorem utRt_schedRestA {Z Z' : XSetsA} {Tn Cn : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (h : SchedRestA (L := L) Z s σ m)
    (eT : Z'.T = Z.T ∪ Tn) (eC : Z'.C = Z.C ∪ Cn) (eQ : Z'.Q = Z.Q) (eR : Z'.R = Z.R)
    (kcpu : L.cpu s' = L.cpu s) (kksb : L.ksb s' = L.ksb s)
    (kn : ∀ o : U64, o = layout.node.CONSUMED ∨ o = layout.node.REPROGRAM →
      L.mem s' (L.nodeAt s' (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o))
    (kg : L.mem s' (wa (L.ksb s) 8#u64) = L.mem s (wa (L.ksb s) 8#u64) ∧
      L.mem s' (wa (L.ksb s) 16#u64) = L.mem s (wa (L.ksb s) 16#u64))
    (kσ : σ'.readyQueues = σ.readyQueues ∧ σ'.releaseQueue = σ.releaseQueue ∧ σ'.consumedTime = σ.consumedTime ∧
      σ'.reprogramTimer = σ.reprogramTimer ∧ σ'.curDomain = σ.curDomain ∧ σ'.domainTime = σ.domainTime)
    (kt : ∀ t ∈ Z.T, L.mem s' (domA t) = L.mem s (domA t) ∧ L.mem s' (prioA t) = L.mem s (prioA t) ∧
      L.mem s' (scA t) = L.mem s (scA t))
    (kc : ∀ c ∈ Z.C, L.mem s' (wa c 72#u64) = L.mem s (wa c 72#u64))
    (kth : ∀ t ∈ Z.T, σ'.kheap (specPtr t) = σ.kheap (specPtr t))
    (kch : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c))
    (hnt : ∀ t ∈ Tn, L.mem s' (domA t) = 0#u64 ∧ (L.mem s' (prioA t)).val = 0 ∧ L.mem s' (scA t) = 0#u64 ∧
      ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ x.tcbDomain = 0 ∧ x.tcbPriority = 0)
    (hnc : ∀ c ∈ Cn, ∃ y k, σ'.kheap (scRenA m c) = some (.schedContext y k) ∧
      y.scRefillMax = (L.mem s' (wa c 72#u64)).val) :
    SchedRestA (L := L) Z' s' σ' (utRtMA m Tn) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := kσ
  refine
    { rq := fun p hp => by rw [q1, eQ, kcpu]; exact h.rq p hp
      rqDom := fun d p hd => by rw [q1]; exact h.rqDom d p hd
      rel := by rw [q2, eR, kcpu]; exact h.rel
      consumed := by rw [q3, kcpu, kn _ (Or.inl rfl)]; exact h.consumed
      repr := by rw [q4, kcpu, kn _ (Or.inr rfl)]; exact h.repr
      curDom := by rw [q5, kksb, kg.1]; exact h.curDom
      domTime := by rw [q6, kksb, kg.2]; exact h.domTime
      prio := fun t ht => ?_
      scMem := fun t ht ne => ?_
      refillMax := fun c hc => ?_ }
  · rw [eT] at ht
    by_cases hn : t ∈ Tn
    · obtain ⟨h1, h2, -, x, hx, e1, e2⟩ := hnt t hn
      refine ⟨x, hx, e1, h1, ?_⟩
      rw [h2, e2]; rfl
    · have ho : t ∈ Z.T := ht.resolve_right hn
      obtain ⟨x, hx, e1, e2, e3⟩ := h.prio t ho
      exact ⟨x, (kth t ho).trans hx, e1, by rw [(kt t ho).1]; exact e2, by rw [(kt t ho).2.1]; exact e3⟩
  · rw [eT] at ht
    rw [eC]
    by_cases hn : t ∈ Tn
    · exact absurd (hnt t hn).2.2.1 ne
    · have ho : t ∈ Z.T := ht.resolve_right hn
      rw [(kt t ho).2.2] at ne ⊢
      exact Or.inl (h.scMem t ho ne)
  · rw [eC] at hc
    rw [utRtMA_scRen]
    rcases hc with ho | hn
    · obtain ⟨y, k, hy, e⟩ := h.refillMax c ho
      exact ⟨y, k, (kch c ho).trans hy, by rw [kc c ho]; exact e⟩
    · exact hnc c hn

/-- **`VcpuCoreA` after the creation.** -/
theorem utRt_vcpuCoreA {Z Z' : XSetsA} {Tn Vn : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (h : VcpuCoreA (L := L) Z s σ) (eT : Z'.T = Z.T ∪ Tn) (eV : Z'.V = Z.V ∪ Vn)
    (kv : ∀ v ∈ Z.V, L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64))
    (kt : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
      L.mem s' (runVcpuA t) = L.mem s (runVcpuA t))
    (kvh : ∀ v ∈ Z.V, σ'.kheap (specPtr v) = σ.kheap (specPtr v))
    (kth : ∀ t ∈ Z.T, σ'.kheap (specPtr t) = σ.kheap (specPtr t))
    (back : ∀ p y, σ'.kheap p = some (.archObj (.vcpu y)) →
      σ.kheap p = some (.archObj (.vcpu y)) ∨ ∃ v ∈ Vn, specPtr v = p)
    (hnv : ∀ v ∈ Vn, L.mem s' v = 0#u64 ∧ L.mem s' (wa v 24#u64) = 0#u64 ∧
      ∃ y, σ'.kheap (specPtr v) = some (.archObj (.vcpu y)) ∧ y.vcpuTcb = none ∧ y.vcpuExt.runCaller = none)
    (hnt : ∀ t ∈ Tn, L.mem s' (wa t 3664#u64) = 0#u64 ∧ L.mem s' (runVcpuA t) = 0#u64 ∧
      ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ x.tcbArch.tcbVcpu = none ∧ x.tcbExt.tcbRunVcpu = none)
    (hcap : ∀ y, IsSlotA Z'.th y → ∀ p, capAtA (L.mem s') y = .Vcpu p →
      (∃ y0, IsSlotA Z.th y0 ∧ capAtA (L.mem s) y0 = .Vcpu p) ∨ p ∈ Vn) :
    VcpuCoreA (L := L) Z' s' σ' := by
  refine ⟨fun v hv => ?_, fun p y hp => ?_, fun t ht => ?_, fun y hy p hc => ?_⟩
  · rw [eV] at hv
    by_cases hn : v ∈ Vn
    · obtain ⟨h1, h2, z, hz, e1, e2⟩ := hnv v hn
      refine ⟨z, hz, ?_, ?_⟩
      · rw [h1, e1]; rfl
      · rw [h2, e2]; rfl
    · have ho : v ∈ Z.V := hv.resolve_right hn
      obtain ⟨z, hz, e1, e2⟩ := h.obj v ho
      exact ⟨z, (kvh v ho).trans hz, by rw [(kv v ho).1]; exact e1, by rw [(kv v ho).2]; exact e2⟩
  · rw [eV]
    rcases back p y hp with g | ⟨v, hv, e⟩
    · obtain ⟨v, hv, e⟩ := h.back p y g
      exact ⟨v, Or.inl hv, e⟩
    · exact ⟨v, Or.inr hv, e⟩
  · rw [eT] at ht
    by_cases hn : t ∈ Tn
    · obtain ⟨h1, h2, x, hx, e1, e2⟩ := hnt t hn
      refine ⟨x, hx, ?_, ?_⟩
      · rw [h1, e1]; rfl
      · rw [h2, e2]; rfl
    · have ho : t ∈ Z.T := ht.resolve_right hn
      obtain ⟨x, hx, e1, e2⟩ := h.tcb t ho
      exact ⟨x, (kth t ho).trans hx, by rw [(kt t ho).1]; exact e1, by rw [(kt t ho).2]; exact e2⟩
  · rw [eV]
    rcases hcap y hy p hc with ⟨y0, hy0, h0⟩ | g
    · exact Or.inl (h.cap y0 hy0 p h0)
    · exact Or.inr g

end

end

end Fl4ProofsA64.P3
