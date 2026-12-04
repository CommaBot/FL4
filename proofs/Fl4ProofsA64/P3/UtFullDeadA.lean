/-
P3 (aarch64, A64-P3 Untyped, full-record post, part C): **`deadExt` and `bufOff` after a creation.** New VCPUs have no TCB, new
replies and SCs are on no stack, and a thread, VCPU, reply or pool dead after was dead before (`utRt_deadMonoA`). The
splits are hypotheses here, discharged at the assembly.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullSlotA
import Fl4ProofsA64.P3.UtRtFrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem utRt_deadExtA {Z Z' : XSetsA} {OS OS' Rp Rp' : Set U64} {stack stack' : U64 → List U64} {s s' : S}
    {σ σ' : State Unit} (h : DeadExtA st Z OS Rp stack s σ)
    (mono : ∀ k q, DeadA st OS' k s' q → DeadA st OS k s q)
    -- old VCPUs keep their object; new ones have no TCB
    (hV : ∀ v ∈ Z'.V, (v ∈ Z.V ∧ σ'.kheap (specPtr v) = σ.kheap (specPtr v)) ∨
      ∀ y, σ'.kheap (specPtr v) = some (.archObj (.vcpu y)) → y.vcpuTcb = none)
    -- old replies are on old stacks only; new ones on none
    (hR : ∀ r ∈ Rp', ∀ c ∈ Z'.C, r ∈ stack' c → r ∈ Rp ∧ c ∈ Z.C ∧ r ∈ stack c)
    (hA : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    -- old threads keep their VCPU word; new ones have none
    (hT : ∀ t ∈ Z'.T, (t ∈ Z.T ∧ L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∨
      L.mem s' (wa t 3664#u64) = 0#u64)
    -- old VCPUs keep their run-caller word; new ones have none
    (hW : ∀ v ∈ Z'.V, (v ∈ Z.V ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)) ∨
      L.mem s' (wa v 24#u64) = 0#u64)
    -- old replies keep their object; new ones have no caller
    (hY : ∀ r ∈ Rp', ∀ y, σ'.kheap (specPtr r) = some (.reply y) →
      (r ∈ Rp ∧ σ.kheap (specPtr r) = some (.reply y)) ∨ y.replyTcb = none) :
    DeadExtA st Z' OS' Rp' stack' s' σ' := by
  refine ⟨fun v hv d y e => ?_, fun r hr d c hc g => ?_, fun i q e d => ?_,
    utRt_tvcpuA h.tvcpu (fun t _ => mono .tcb t) hT, fun v hv d => ?_, fun r hr d y e => ?_⟩
  · rcases hV v hv with ⟨old, k⟩ | k
    · exact h.vcpu v old (mono _ _ d) y (k.symm.trans e)
    · exact k y e
  · obtain ⟨old, oc, os⟩ := hR r hr c hc g
    exact h.reply r old (mono _ _ d) c oc os
  · rw [hA] at e
    exact h.asid i q e (mono _ _ d)
  · rcases hW v hv with ⟨old, k⟩ | k
    · rw [k]; exact h.vcDeadRun v old (mono _ _ d)
    · exact k
  · rcases hY r hr y e with ⟨old, k⟩ | k
    · exact h.replyTcb r old (mono _ _ d) y k
    · exact k

/-- `bufOff`: no new buffer words. `hbw`: a tracked buffer word is off every new `OS` slot, VSpace word, table page
and VCPU (the buffers lie in old frames, off the creation's window). -/
theorem utRt_bufOffA {Z Z' : XSetsA} {OS OS' : Set U64} {s s' : S} {Bf : Set (U64 × Word)}
    (h : BufOffA st Z OS s Bf)
    (hos : ∀ b, BufW Bf b → InOS OS' b → InOS OS b)
    (hvs : ∀ b, BufW Bf b → VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s') b → VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b)
    (hpg : ∀ b, BufW Bf b → ∀ p, SchedPageA st Z' OS' s' p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b = wa p o →
      SchedPageA st Z OS s p)
    (hvc : ∀ b, BufW Bf b → ∀ v ∈ Z'.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b = wa v o → v ∈ Z.V)
    (hpin : ∀ bp ∈ Bf, BufPinA st Z'.T OS' s' bp.1) :
    BufOffA st Z' OS' s' Bf :=
  ⟨fun b hb c => h.os b hb (hos b hb c), fun b hb c => h.vs b hb (hvs b hb c),
    fun b hb p hp o o1 o2 e => h.page b hb p (hpg b hb p hp o o1 o2 e) o o1 o2 e,
    fun b hb v hv o o1 o2 e => h.vcw b hb v (hvc b hb v hv o o1 o2 e) o o1 o2 e, hpin⟩

end

end Fl4ProofsA64.P3
