/-
# P2 (AArch64): guarded-store lemmas for `set_vm_root` and `set_stage2_root`

AArch64's own text (no x86_64 counterpart: x86_64's `set_vm_root` reads a different set, its guard lives in
x86_64 `P2/AccessVm.lean`). Generic over any `GRd gS st R`, like `P2/AccessSched.lean`, for every A64 local
path whose tail runs `switch_to` (VM fault, ARMVCPURun, timer, NBWait, syscall).

The read sets are stated through P1's `VmOff` (`P1/VmRootRd.lean`, which already lists every word
`set_vm_root t` reads at `s`, the value-dependent ones at the values of `s`), contrapositively:

* `VmRootR R s t`: some word is off `set_vm_root t`'s reads (`VmOff s t q0`, which also gives the alignment of
  every word read), and every aligned word outside `R` is off them (`¬ R q → VmOff s t q`): so every word read
  is in `R` (`rd_of_off`);
* `TabRd R s`: the ASID table words (`hi < 128`) and, for a nonzero table entry, its pool's words (`lo < 512`)
  are in `R` (what `find_asid_raw` may read); `S2Rd R s t`: `t`'s VTABLE slot (two words) and `TabRd`.

Proved: `rd_of_off`, `VmRootR.tab`, `VmRootR.s2`, `vspace.asid_table_ks`, and the guards
`vspace.find_asid_raw.guard`, `vspace.find_vspace_for_asid.guard`, `vspace.find_high_asid.guard`,
`ept.find.guard`, `vspace.high_root_of.guard`, **`vspace.set_stage2_root.guard`**,
**`vspace.set_vm_root.guard`**: each runs on `gS` as on `st`.

No premises.
-/
import Fl4ProofsA64.P2.AccessSched
import Fl4ProofsA64.P1.VmRootRd
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R : U64 → Prop} {gS : machine.Store S} [GRd gS st R]
variable [L : LawfulStore st]

/-! ## The read-set hypotheses -/

/-- A word every `P`-word avoids (aligned) lies in `R`, when some `P`-word exists and every aligned word
outside `R` is a `P`-word. -/
theorem rd_of_off {P : U64 → Prop} {w : U64} (hw : ∃ q, P q) (hR : ∀ q, Aligned q → ¬ R q → P q)
    (hx : ∀ q, P q → Aligned w ∧ q ≠ w) : R w := by
  obtain ⟨q0, h0⟩ := hw
  by_contra hn
  exact (hx w (hR w (hx q0 h0).1 hn)).2 rfl

variable (R) in
/-- The words `find_asid_raw` may read at `s` are in `R`. -/
def TabRd (s : S) : Prop :=
  ∀ hi : U64, hi.val < 128 → R (atAF (L.ksb s) hi) ∧
    ∀ lo : U64, lo.val < 512 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → R (peAF (L.mem s (atAF (L.ksb s) hi)) lo)

variable (R) in
/-- The words `set_stage2_root t` reads at `s` are in `R`. -/
def S2Rd (s : S) (t : U64) : Prop :=
  R (vtA t) ∧ R (core.num.U64.wrapping_add (vtA t) 8#u64) ∧ TabRd (L := L) R s

variable (R) in
/-- **The words `set_vm_root t` reads at `s` are in `R`**, stated over P1's `VmOff`: some word is off them
(and so they are aligned), and every aligned word outside `R` is off them. -/
def VmRootR (s : S) (t : U64) : Prop :=
  (∃ q, VmOff (L := L) s t q) ∧ ∀ q, Aligned q → ¬ R q → VmOff (L := L) s t q

theorem VmRootR.tab {s : S} {t : U64} (h : VmRootR (L := L) R s t) : TabRd (L := L) R s := fun hi hhi =>
  ⟨rd_of_off h.1 h.2 fun _ hq => (hq.tab hi hhi).1, fun lo hlo hp =>
    rd_of_off h.1 h.2 fun _ hq => (hq.tab hi hhi).2 lo hlo hp⟩

theorem VmRootR.s2 {s : S} {t : U64} (h : VmRootR (L := L) R s t) : S2Rd (L := L) R s t :=
  ⟨rd_of_off h.1 h.2 fun _ hq => hq.sl.1, rd_of_off h.1 h.2 fun _ hq => hq.sl.2, h.tab⟩

/-! ## The ASID lookup -/

/-- `asid_table`, for any store, is the kernel-global read at the table word (store-free offset). -/
theorem vspace.asid_table_ks (g : machine.Store S) (s : S) (hi : U64) :
    vspace.asid_table g s hi =
      obj.ks_get g s (core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul (hi &&& 127#u64) 8#u64)) := by
  unfold vspace.asid_table
  rw [eq_ok_of_spec vspace.N_ASID_POOLS.spec, eq_ok_of_spec layout.ks.ASID_TABLE.spec]
  obtain ⟨z, ez, hz⟩ := spec_ex_fd (U64.sub_spec (x := 128#u64) (y := 1#u64) (by scalar_tac))
  have e : z = 127#u64 := by apply UScalar.eq_of_val_eq; scalar_tac
  subst e
  simp only [bind_ok, ez, lift]

theorem vspace.find_asid_raw.guard (s : S) (asid : U64) (hT : TabRd (L := L) R s) :
    vspace.find_asid_raw gS s asid = vspace.find_asid_raw st s asid := by
  unfold vspace.find_asid_raw
  congr 1; funext i
  by_cases h0 : (i != 0#u64) = true
  · simp only [if_pos h0]
  · simp only [if_neg h0]
    congr 1; funext i1
    have h1 := hT (i1 &&& 127#u64) (and127_lt i1)
    rw [vspace.asid_table_ks gS, obj.ks_get.guard s _ h1.1, ← vspace.asid_table_ks st, asid_table_eq]
    by_cases hp : L.mem s (atAF (L.ksb s) (i1 &&& 127#u64)) = 0#u64
    · simp only [hp, bind_ok, ↓reduceIte]
    · simp only [hp, bind_ok, ↓reduceIte, lift]
      have h2 : R (core.num.U64.wrapping_add (L.mem s (atAF (L.ksb s) (i1 &&& 127#u64)))
          (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := h1.2 _ (and511_lt asid) hp
      rw [gst_read h2]

theorem vspace.find_vspace_for_asid.guard (s : S) (asid : U64) (hT : TabRd (L := L) R s) :
    vspace.find_vspace_for_asid gS s asid = vspace.find_vspace_for_asid st s asid := by
  unfold vspace.find_vspace_for_asid vspace.find_asid
  rw [vspace.find_asid_raw.guard s asid hT]

theorem vspace.find_high_asid.guard (s : S) (asid : U64) (hT : TabRd (L := L) R s) :
    vspace.find_high_asid gS s asid = vspace.find_high_asid st s asid := by
  unfold vspace.find_high_asid
  rw [vspace.find_asid_raw.guard s asid hT]

theorem ept.find.guard (s : S) (asid : U64) (hT : TabRd (L := L) R s) :
    ept.find gS s asid = ept.find st s asid := by
  unfold ept.find
  rw [vspace.find_asid_raw.guard s asid hT]

theorem vspace.high_root_of.guard (s : S) (t : U64) (h : R (hvA t))
    (h8 : R (core.num.U64.wrapping_add (hvA t) 8#u64)) (hT : TabRd (L := L) R s) :
    vspace.high_root_of gS s t = vspace.high_root_of st s t := by
  unfold vspace.high_root_of
  rw [slot_hv]; simp only [bind_ok]
  rw [obj.Slot.cap.guard _ s h h8]
  congr 1; funext c
  cases c <;> try rfl
  rename_i ptr b asid
  dsimp only
  rw [vspace.find_high_asid.guard (gS := gS) s asid hT]

/-! ## `set_stage2_root`, `set_vm_root` -/

variable {A : Type} (ar : machine.Arch A)

/-- **`set_stage2_root t`** reads `t`'s VTABLE slot and, for a Stage-2 (`Ept`) cap, the ASID words. -/
theorem vspace.set_stage2_root.guard (s : S) (a : A) (t : U64) (h : S2Rd (L := L) R s t) :
    vspace.set_stage2_root gS ar s a t = vspace.set_stage2_root st ar s a t := by
  obtain ⟨h0, h8, hT⟩ := h
  unfold vspace.set_stage2_root
  rw [slot_vt]; simp only [bind_ok]
  rw [obj.Slot.cap.guard _ s h0 h8]
  congr 1; funext c
  cases c <;> try rfl
  dsimp only
  rw [ept.find.guard (gS := gS) s _ hT]

/-- **`set_vm_root t`** (AArch64) runs on `gS` as on `st` when `R` holds every word it reads at `s`
(`VmRootR`). -/
theorem vspace.set_vm_root.guard (s : S) (a : A) (t : U64) (h : VmRootR (L := L) R s t) :
    vspace.set_vm_root gS ar s a t = vspace.set_vm_root st ar s a t := by
  have hkr : R (krA (L := L) s) := rd_of_off h.1 h.2 fun _ hq => hq.kr
  have hvc : R (vcA t) := rd_of_off h.1 h.2 fun _ hq => hq.vc
  have hst : R (stA t) := rd_of_off h.1 h.2 fun _ hq => hq.st
  have hrv : R (core.num.U64.wrapping_add t 3672#u64) := rd_of_off h.1 h.2 fun _ hq => hq.rv
  have hS2 := h.s2
  have hT := h.tab
  unfold vspace.set_vm_root
  rw [vcpu.bound.guard s t hvc]
  refine bind_guard_congr rfl fun i _ => ?_
  by_cases hi : (i != 0#u64) = true
  · simp only [if_pos hi]
    rw [vspace.set_kernel_vm_root.guard (gS := gS) ar s a hkr]
    refine bind_guard_congr rfl fun r hr => ?_
    obtain ⟨s1, a1⟩ := r
    have e : s1 = s := set_kernel_vm_root_ok_s ar hr
    rw [e]
    try simp only [Aeneas.Std.uncurry_apply_pair]
    exact vspace.set_stage2_root.guard ar _ a1 t hS2
  · simp only [if_neg hi]
    rw [slot_vt]; simp only [bind_ok]
    rw [obj.Slot.cap.guard _ s hS2.1 hS2.2.1]
    refine bind_guard_congr rfl fun c hc => ?_
    refine bind_guard_congr ?_ fun r hr => ?_
    · cases c <;> (try dsimp only) <;> try exact vspace.set_kernel_vm_root.guard (gS := gS) ar s a hkr
      rename_i ptr b asid
      cases b
      · try simp only [Bool.false_eq_true, ↓reduceIte]
        exact vspace.set_kernel_vm_root.guard (gS := gS) ar s a hkr
      · try simp only [↓reduceIte]
        rw [vspace.find_vspace_for_asid.guard (gS := gS) s asid hT]
        refine bind_guard_congr rfl fun r _ => ?_
        rcases r with r1 | e
        · by_cases e1 : r1 = ptr
          · simp only [e1, ↓reduceIte]
            rw [obj.Tcb.state.guard (gS := gS) t s hst,
              vspace.high_root_of.guard (gS := gS) s t (rd_of_off h.1 h.2 fun _ hq => hq.hv.1)
                (rd_of_off h.1 h.2 fun _ hq => hq.hv.2) hT]
          · simp only [e1, ↓reduceIte]
            exact vspace.set_kernel_vm_root.guard (gS := gS) ar s a hkr
        · exact vspace.set_kernel_vm_root.guard (gS := gS) ar s a hkr
    · obtain ⟨s2, a1⟩ := r
      have e : s2 = s := vmHead_ok_s (st := st) ar (t := t) (c := c) hr
      rw [e]
      try simp only [Aeneas.Std.uncurry_apply_pair]
      rw [obj.Tcb.state.guard t s hst]
      refine bind_guard_congr rfl fun i1 _ => ?_
      by_cases h1 : i1 = sched.TS_RUNNING_VM
      · simp only [if_pos h1]
        rw [eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
        simp only [bind_ok, lift]
        rw [gst_read hrv]
        refine bind_guard_congr rfl fun rv hrv' => ?_
        rw [L.read_eq] at hrv'
        have erv := (ok_inj_ff hrv').symm
        subst erv
        by_cases h0 : (L.mem s (core.num.U64.wrapping_add t 3672#u64) != 0#u64) = true
        · simp only [if_pos h0]
          have hn : L.mem s (runVcpuA t) ≠ 0#u64 := by
            unfold runVcpuA; rw [bne_iff_ne] at h0; exact h0
          have hg : R (core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add t 3672#u64)) vcpu.TCB) :=
            rd_of_off h.1 h.2 fun _ hq => hq.gt hn
          rw [gst_read hg]
          refine bind_guard_congr rfl fun g hg' => ?_
          rw [L.read_eq] at hg'
          have eg := (ok_inj_ff hg').symm
          subst eg
          by_cases h2 : (L.mem s (core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add t 3672#u64))
              vcpu.TCB) != 0#u64) = true
          · simp only [if_pos h2]
            have hg2 : L.mem s (gtA (L := L) s t) ≠ 0#u64 := by
              unfold gtA runVcpuA; rw [bne_iff_ne] at h2; exact h2
            exact vspace.set_stage2_root.guard ar _ a1 _
              ⟨rd_of_off h.1 h.2 fun _ hq => (hq.gs hn hg2).1,
                rd_of_off h.1 h.2 fun _ hq => (hq.gs hn hg2).2, hT⟩
          · simp only [if_neg h2]
        · simp only [if_neg h0]
      · simp only [if_neg h1]

end

end Fl4ProofsA64.P2.PathObl
