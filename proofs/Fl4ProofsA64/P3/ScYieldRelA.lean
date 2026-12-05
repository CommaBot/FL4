/-
P3 (AArch64): the caller MCP and reciprocal yield links. These relations
mirror the MCP field of x86 ScDecodeSc.McpRel and the yield links of
ScYield.YieldRel. The SC link uses the current core's SC naming convention.
The Stage-3 join carries both relations independently of SchedSRA and StEqA.
-/
import Fl4ProofsA64.P3.ScBootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The MCP word of TCB `t` (AArch64 `layout::tcb::MCP`). -/
def mcpA (t : U64) : U64 := wa t 3440#u64

/-- The TCB flags word of `t` (`tcb::FLAGS`, `+3456`). -/
def flagsA (t : U64) : U64 := wa t 3456#u64

/-- (record edit #8b-C2, item 9 `hfl`) The flags word represents the spec flags: its flag bits decode to `tcbFlags` (the
raw word may also carry FL4's TRAP_SYSCALLS bit, which the ported projection forgets). -/
def FlagsOkA (mem : U64 → U64) (t : U64) (x : Tcb) : Prop :=
  wordToTcbFlags (mem (flagsA t)).bv = x.tcbFlags

/-- `FlagsOkA` across a step keeping the flags word and the TCB's flags. -/
theorem FlagsOkA.keep {mem mem' : U64 → U64} {t : U64} {x y : Tcb} (h : FlagsOkA mem t x)
    (hw : mem' (flagsA t) = mem (flagsA t)) (hf : y.tcbFlags = x.tcbFlags) : FlagsOkA mem' t y := by
  unfold FlagsOkA at h ⊢
  rw [hw, hf]
  exact h

/-- The concrete MCP word represents the abstract maximum controlled priority, and (item 9) the flags word of a TCB that
is no core's idle thread its flags. Guarded by idle identity (lead ruling): `boot.rs:691` sets `FPU_DISABLED` on the idle
threads. -/
def McpRelA (T : Set U64) (m : McState) (mem : U64 → U64) (σ : State Unit) : Prop :=
  ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ (mem (mcpA t)).val = x.tcbMcpriority.toNat ∧
    ((∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) → FlagsOkA mem t x)

/-- **`McpRelA` across a step** (Integration round 2): the MCP and flags words of each listed TCB kept, and each TCB
kept with the same MCP and flags. -/
theorem McpRelA.congrA {T : Set U64} {m : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : McpRelA T m mem σ) (hmem : ∀ t ∈ T, mem' (mcpA t) = mem (mcpA t) ∧ mem' (flagsA t) = mem (flagsA t))
    (hb : ∀ t ∈ T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbMcpriority = x.tcbMcpriority ∧ y.tcbFlags = x.tcbFlags) : McpRelA T m mem' σ' := fun t ht => by
  obtain ⟨x, hx, e1, e2⟩ := h t ht
  obtain ⟨y, hy, hm, hf⟩ := hb t ht x hx
  exact ⟨y, hy, by rw [(hmem t ht).1, e1, hm], fun hn => (e2 hn).keep (hmem t ht).2 hf⟩

/-- The TCB word represents its yield target, and the TCB and SC yield
links point back to each other. The SC-side concrete word is in `ScRelWA`. -/
structure YieldRelA (T C : Set U64) (m : McState) (mem : U64 → U64) (σ : State Unit) : Prop where
  tcb : ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧
    x.tcbYieldTo = optScA m (mem (yieldA t))
  toSc : ∀ t ∈ T, mem (yieldA t) ≠ 0#u64 → mem (yieldA t) ∈ C ∧
    ∃ y n, σ.kheap (scNameA m (mem (yieldA t))) = some (.schedContext y n) ∧ y.scYieldFrom = some (specPtr t)
  frm : ∀ c ∈ C, ∀ y n, σ.kheap (scNameA m c) = some (.schedContext y n) → ∀ p, y.scYieldFrom = some p →
    ∃ t ∈ T, specPtr t = p ∧ mem (yieldA t) = c

theorem obj.Tcb.mcp.specA {S : Type} {st : machine.Store S} [L : LawfulStore st] (s : S) (t : U64) :
    obj.Tcb.mcp st t s = ok (L.mem s (mcpA t)) := by
  unfold obj.Tcb.mcp
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.MCP.spec, bind_ok]
  simp only [lift, bind_ok]
  change st.read s (mcpA t) = _
  exact L.read_eq s (mcpA t)

section Boot
open Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

private theorem bootM_mcpA (P : BootLay kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) :
    bL.mem (bootS kb ib nc r now mt) (mcpA t) = 0#u64 :=
  tz P ht (K := 3440#u64) (k := 3440) (by simp) (by omega) (by unfold TZ; decide)

/-- Every idle thread has MCP zero at `w0`. -/
theorem w0_mcpRelA (hL : BootLayA ib nc) (P : BootLay kb ib nc)
    (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) :
    McpRelA (bootZA kb ib nc).T (bootMA ib nc) (bL.mem (bootS kb ib nc r now mt)) (bootSA kb ib nc now mt) := by
  intro t ht
  change t ∈ bootTA ib nc at ht
  have hm : t ∈ (bootH kb ib nc).tcbs := by rwa [bootTA_eq hL] at ht
  obtain ⟨c, hc, rfl⟩ := ht
  exact ⟨_, bootKA_tcb hL hc, by rw [bootM_mcpA P hm]; rfl,
    fun hg => absurd rfl (hg c (lt_of_lt_of_le hc hnc))⟩

/-- The idle TCBs and SCs have no yield links at `w0`. -/
theorem w0_yieldRelA (hL : BootLayA ib nc) (P : BootLay kb ib nc) :
    YieldRelA (bootZA kb ib nc).T (bootZA kb ib nc).C (bootMA ib nc)
      (bL.mem (bootS kb ib nc r now mt)) (bootSA kb ib nc now mt) where
  tcb t ht := by
    change t ∈ bootTA ib nc at ht
    have hm : t ∈ (bootH kb ib nc).tcbs := by rwa [bootTA_eq hL] at ht
    obtain ⟨c, hc, rfl⟩ := ht
    exact ⟨_, bootKA_tcb hL hc, by rw [m_yield P hm]; rfl⟩
  toSc t ht h := by
    change t ∈ bootTA ib nc at ht
    rw [bootTA_eq hL] at ht
    exact (h (m_yield P ht)).elim
  frm _ _ _ _ hk _ hp := by
    rcases bootSA_cases hL hk with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e
    · cases e
    · cases e; cases hp
    · cases e

/-- The idle threads keep MCP zero, and the root thread has MCP 255 at `w1`. -/
theorem w1_mcpRelA (hL : BootLayA ib nc) (P : BootLay1 kb ib nc)
    (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) :
    McpRelA (w1ZA kb ib nc).T (w1MA ib nc) (bL.mem (w1S kb ib nc r now mt sl uw)) (w1SA kb ib nc now mt sl) := by
  intro t ht
  change t ∈ (w1H kb ib nc).tcbs at ht
  rcases w1T P ht with hi | rfl
  · obtain ⟨c, hc, rfl⟩ := bootT_of hL hi
    refine ⟨_, w1KA_idle hL P hc, ?_, fun hg => absurd rfl (hg c (lt_of_lt_of_le hc hnc))⟩
    have hm := w1_tI (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
      P hi (K := 3440#u64) (by simp) (fun _ => by simp)
    change bL.mem (w1S kb ib nc r now mt sl uw) (mcpA (idleTA ib c)) = _ at hm
    rw [hm]
    exact congrArg UScalar.val (bootM_mcpA (r := r) (now := now) (mt := mt) P.w0 hi)
  · refine ⟨_, w1KA_rt, ?_, fun _ => ?_⟩
    · have hm := w1_tR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
        P (K := 3440#u64) (by simp)
      change bL.mem (w1S kb ib nc r now mt sl uw) (mcpA (bwv RTb)) = _ at hm
      rw [hm]
      rfl
    · have hm := w1_tR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
        P (K := 3456#u64) (by simp)
      change bL.mem (w1S kb ib nc r now mt sl uw) (flagsA (bwv RTb)) = _ at hm
      unfold FlagsOkA
      rw [hm]
      have h0 : rtW ib (3456#u64).val = 0#u64 := by unfold rtW; simp (config := {decide := true})
      rw [h0]
      change wordToTcbFlags 0#u64.bv = (Fl4SpecA64.defaultTcb 0).tcbFlags
      ext f
      simp [wordToTcbFlags, Fl4SpecA64.defaultTcb]

/-- Neither the idle threads nor the root task have a yield link at `w1`. -/
theorem w1_yieldRelA (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) :
    YieldRelA (w1ZA kb ib nc).T (w1ZA kb ib nc).C (w1MA ib nc)
      (bL.mem (w1S kb ib nc r now mt sl uw)) (w1SA kb ib nc now mt sl) where
  tcb t ht := by
    change t ∈ (w1H kb ib nc).tcbs at ht
    rcases w1T P ht with hi | rfl
    · obtain ⟨c, hc, rfl⟩ := bootT_of hL hi
      exact ⟨_, w1KA_idle hL P hc, by rw [m1_yield P ht]; rfl⟩
    · exact ⟨_, w1KA_rt, by rw [m1_yield P ht]; rfl⟩
  toSc _ ht h := (h (m1_yield P ht)).elim
  frm _ _ _ _ hk _ hp := by
    change w1KA kb ib nc now mt sl _ = _ at hk
    rcases w1KA_cases hL hk with e | e | e | e | ⟨_, e⟩ | e | ⟨_, e⟩
    all_goals try (cases e; done)
    · cases e; cases hp
    · rcases e with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e
      · cases e
      · cases e; cases hp
      · cases e

end Boot

end

end Fl4ProofsA64.P3.Sched
