/-
P3 (AArch64): SetMCPriority after the actual caller Restart.
[J] Use the pre-Restart MCP observation for the authority and the
MCP relation at the post-Restart state for the target update.
[S] The target stall has no effects.
-/
import Fl4ProofsA64.P3.TcbInvokeThreadFieldsA
import Fl4ProofsA64.P3.ScDonRefA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

private theorem tcbMcp_specA {σ : State Unit} {t auth : U64} {slot : CslotPtr}
    {x : Tcb} (m : Priority) (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    (fl4InvokeTcb (.threadControlSched (specPtr t) slot none (some (m, specPtr auth)) none none)).run σ =
      ({(.ok [], updKSc σ (specPtr t) (.tcb {x with tcbMcpriority := m}))}, False) := by
  simp only [fl4InvokeTcb, fl4InstallTcbCap, Fl4Spec.NonDet.maybeM]
  have hset : setMcpriority (Z := Unit) (specPtr t) m σ =
      ({((), updKSc σ (specPtr t) (.tcb {x with tcbMcpriority := m}))}, False) :=
    threadSet_eqSc _ hk
  rw [run_bind_okD (run_returnOkD () σ), run_bind_okD (run_liftE_stD hset)]
  rw [run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64}

private theorem mcpAlignedA (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) : Aligned (mcpA t) :=
  field_aligned (hP t ht) (K := 3440#u64) (by decide) (by decide)

private theorem mcpField_neA (hP : TcbPlaced T) {t y : U64} (ht : t ∈ T) (hy : y ∈ T) (hne : y ≠ t) :
    (mcpA t).val ≠ (mcpA y).val := by
  intro e
  exact field_ne (K1 := 3440#u64) (K2 := 3440#u64) (hP t ht) (hP y hy)
    (by decide) (by decide) (fun h => (hne h.symm).elim) (UScalar.eq_of_val_eq e)

private theorem flagsAlignedA (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) : Aligned (flagsA t) :=
  field_aligned (hP t ht) (K := 3456#u64) (by decide) (by decide)

private theorem mcpFlags_neA (hP : TcbPlaced T) {t y : U64} (ht : t ∈ T) (hy : y ∈ T) :
    (mcpA t).val ≠ (flagsA y).val := by
  intro e
  exact field_ne (K1 := 3440#u64) (K2 := 3456#u64) (hP t ht) (hP y hy)
    (by decide) (by decide) (fun _ => by decide) (UScalar.eq_of_val_eq e)

/-- The one-word update has the same 8-bit value in the abstract target,
and leaves the MCP of every other placed TCB intact. -/
theorem tcbMcpRel_writeA {s : S} {σ : State Unit} {t p : U64} {x : Tcb}
    (hP : TcbPlaced T) (ht : t ∈ T) (hM : McpRelA T m (L.mem s) σ)
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hp : p.val < 256) :
    McpRelA T m (L.mem (L.wr s (mcpA t) p))
      (updKSc σ (specPtr t) (.tcb {x with tcbMcpriority := BitVec.ofNat 8 p.val})) := by
  intro y hy
  obtain ⟨old, hOld, hWord, hFl⟩ := hM y hy
  have hfw : L.mem (L.wr s (mcpA t) p) (flagsA y) = L.mem s (flagsA y) :=
    L.mem_wr_ne (mcpAlignedA hP ht) (flagsAlignedA hP hy) (mcpFlags_neA hP ht hy)
  by_cases he : y = t
  · subst y
    obtain rfl : x = old := by
      rw [hk] at hOld; exact KernelObject.tcb.inj (Option.some.inj hOld)
    refine ⟨{x with tcbMcpriority := BitVec.ofNat 8 p.val}, ?_, ?_, fun g => (hFl g).keep hfw rfl⟩
    · rw [updKSc_kheap, Function.update_self]
    · rw [L.mem_wr_same (mcpAlignedA hP ht)]
      exact (Nat.mod_eq_of_lt hp).symm
  · refine ⟨old, ?_, ?_, fun g => (hFl g).keep hfw rfl⟩
    · rw [updKSc_kheap, Function.update_of_ne (fun e => he (specPtr_inj e)), hOld]
    · rw [L.mem_wr_ne (mcpAlignedA hP ht) (mcpAlignedA hP hy) (mcpField_neA hP ht hy he)]
      exact hWord

/-- The accepted SetMCPriority reaches the FL4 abstract operation and its
MCP relation. The authority's observed word proves the cast is lossless. -/
theorem tcbSetMCPriority_performA {ar : machine.Arch A} {s sRestart : S} {a : A}
    {σ σRestart : State Unit} {t p auth argSlot : U64} {κ : CslotPtr} {ctx : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ctx 0#u64 = ok p)
    (ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth))
    (hle : ¬L.mem s (mcpA auth) < p) (hr : tcb.restart_caller st s = ok sRestart)
    (hPre : McpRelA T m (L.mem s) σ) (haT : auth ∈ T)
    (hP : TcbPlaced T) (ht : t ∈ T) (hM : McpRelA T m (L.mem sRestart) σRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBSetMCPriority t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σFinal,
        (.ok [], σFinal) ∈
          ((fl4InvokeTcb (.threadControlSched (specPtr t) κ none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none none)).run σRestart).1 ∧
        McpRelA T m (L.mem r.2.1) σFinal ⦄ := by
  obtain ⟨authority, _, hw, -⟩ := hPre auth haT
  have hb : authority.tcbMcpriority.toNat < 256 := authority.tcbMcpriority.isLt
  have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
  have hWidth : p.val < 256 := by rw [hw] at hv; exact Nat.lt_of_le_of_lt hv hb
  obtain ⟨x, hx, _⟩ := hM t ht
  rw [tcbSetMCPriority_postA hst he hp ha hle hr]
  refine (WP.spec_ok _).2 ⟨rfl, rfl, _, ?_, tcbMcpRel_writeA hP ht hM hx hWidth⟩
  rw [tcbMcp_specA _ hx]
  rfl

end
end
end Fl4ProofsA64.P3
