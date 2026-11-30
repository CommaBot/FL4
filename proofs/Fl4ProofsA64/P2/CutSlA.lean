/-
# P2 (AArch64 cut-lift): **the syscall_local path at the rule-7/8 cut** (`sl_avoidW7`, `sl_avDecA`, `sl_cutV`)

`AvoidW7` / `AvDecA` (`P2/AvoidW7A.lean`, `P2/AvDecA.lean`) for `sl_localPathG2` (`syscall.handle_syscall_local`,
P2-A64S gen 6). Both arms are run once more on a store guarded to the cut, the way `SlNUF` / `SlOnceR1` run them at
`NU K`, and combined with the entry's own guarded run by `interp_guard_meet`:

* **Does the run read a bound guest's register?** No. The registers an accepted run touches are the caller's (no
  bound VCPU: `VcEnt.ctub` [P]), the trap arm's handler `dest` (checked unbound: `FaultChecks.vcpu`, the a64 decline
  at `vcpu::bound(dest) != 0`) and the ReplyRecv arm's receiver `u` (checked unbound: `RRChecksG.vcpu`); both
  `vcpuOf … = 0` by `VcEnt.vof` [J] at the entry (`sl_ub`: the prefix keeps the `VCPU` word). Every other TCB word
  either run reads is at an offset outside rule 8's (`STATE`, registers, FP state): `cw_hi`.
* **Does it read a VCPU word?** The kernel globals, ASID table and pools: `VcOut` [J]; the IPC buffer words of the
  trap arm's handler (written) and of the ReplyRecv caller (read, `copy_mrs_fault_reply_loop1` /
  `trap_extra_reply_loop`): user words, **`VcU`** [J] (new, the Architect's ruling of 00:25Z: a VCPU is a kernel
  object, never a user frame); every other word lies in a typed region (`VcNone` [J]).
* word lemmas `cw_*` (`NcW`: rule-7/8 free), `nv_st`, `nv_slTW` (`NvA`); `sl_ub`;
* `rdHead_cut`, `slAccC_cut`, `slCom_cut`, `sl_vrCut`: the common words at the prefix state, `NcW`;
* **`fltAcc_cut`** / **`rrAcc_cut`** / `rrSW_cutS`: the accepted arms' `FltAcc` / `RrAcc` at `NcW` / `NcW`;
  **`sl_acc_cut`**: an accepted run is the same run on `guard st NcW NcW` (`guard_acc`);
* `fltDecT_cut`, `rrDecT_cut`, `fltDec_cut`, `rrDec_cut`: the declining arms' words (`NvA`; a declining receiver may
  be bound, its `STATE` is still outside rule 8's lock words); **`sl_dec_cut`**: a declined run is the same on
  `guard st NvA ⊤`;
* **`sl_awayA`**: p2sl's `sl_away` for the read set `(SlRS s ∧ NvA) ∨ (SlLive ∧ slTW)` (x86_64 `sl_awayV`);
* `sl_ofP`, **`sl_accG`** (meet with `sl_acc`), **`sl_decG`** (homed here: `sl_home` met with `sl_dec_cut`,
  carried to the alternative by `interp_agree`; elsewhere `sl_awayA`), **`sl_avoidW7`**, **`sl_avDecA`**,
  **`SlPremVA`**, **`sl_cutOK`**, **`sl_cutV`**.

Premises: `VcNone` [J], **`VcU` [J]** (new), `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut` [J] at the entry,
`VcUF` [J]; `sl_localPathG2`'s own. No [W].
(P2-A64X gen 20) The walks are stated once over a read predicate `R`: the accepted runs (`fltAcc_cutR`,
`rrAcc_cutR`, `rrSW_cutSR`, `sl_acc_cutR`; reads `R`, writes `NcW`) over **`SlRdA`** (`R` holds of the rule-7/8-free
words of the typed regions and the kernel globals) and **`SlTabA`** (of the ASID words) and, for the IPC buffer
words read, `R` on the user words; the declines (`fltDec_cutR`, `rrDec_cutR`, `sl_dec_cutR`, `sl_awayR`, `sl_decR`)
over `RdCutA` (`P2/AvDecA.lean`) and `SlTabA`. The word lemmas `cr_*`, `nr_st`, `nr_slTW`, `cr_node`, `cr_ks`. The
lemmas above are their instances at `R := NcW` / `NvA` (statements unchanged); `P2/CutSlP.lean` takes the joint cut.
-/
import Fl4ProofsA64.P2.CutRrA
import Fl4ProofsA64.P2.SlOnceT2
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## Words -/

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- **`VcU`** [J] (the Architect's ruling of 00:25Z): no user word is a VCPU word (a VCPU is a kernel object, never
a user frame; S1b discharges it from `EntryInvA` / `PlaceA`). -/
def VcU (K : KLayout) (Vc : Set U64) : Prop := ∀ b ∈ K.user, ¬ InVcA Vc b

theorem ngW_none {b : U64} (h : region K b = .none) : ¬ GuestWA K vcpuOf b :=
  fun ⟨t, hr, _⟩ => by rw [h] at hr; cases hr

theorem cw_none {b : U64} (h : region K b = .none) (h' : ¬ InVcA Vc b) : NcW K Vc vcpuOf b := ⟨ngW_none h, h'⟩

/-- A user word is rule-7/8 free (region `.none`, `VcU`). -/
theorem cw_user (hX : RegionOKX K) (hVU : VcU K Vc) {b : U64} (hb : b ∈ K.user) : NcW K Vc vcpuOf b := by
  refine cw_none ?_ (hVU b hb)
  by_contra hne
  exact hX.kern b hne hb

/-- A TCB word at an offset from 3336 on is rule-7/8 free, whatever the thread's binding. -/
theorem cw_hi (hVn : VcNone K Vc) (hX : RegionOKX K) {t o : U64} (ht : K.heap t = some .tcb)
    (h1 : 3336 ≤ o.val) (h2 : o.val < 4096) (h3 : o.val % 8 = 0) :
    NcW K Vc vcpuOf (core.num.U64.wrapping_add t o) := by
  obtain ⟨hr, hv, -⟩ := hX.tcbW t ht o (by omega) h2 h3
  exact ncW_of_tcb hVn hr (Or.inr (by rw [hv]; unfold GuestOffA RegOffA FpOffA; omega))

/-- A TCB word (from offset 224, past the seven cap slots) of a thread with no bound VCPU is rule-7/8 free. -/
theorem cw_lo (hVn : VcNone K Vc) (hX : RegionOKX K) {t o : U64} (ht : K.heap t = some .tcb)
    (h0 : vcpuOf t = 0#u64) (h1 : 224 ≤ o.val) (h2 : o.val < 4096) (h3 : o.val % 8 = 0) :
    NcW K Vc vcpuOf (core.num.U64.wrapping_add t o) := by
  obtain ⟨hr, -, -⟩ := hX.tcbW t ht o h1 h2 h3
  exact ncW_of_tcb hVn hr (Or.inl h0)

theorem cw_reg (hVn : VcNone K Vc) (hX : RegionOKX K) {t r : U64} (ht : K.heap t = some .tcb)
    (h0 : vcpuOf t = 0#u64) (hr : r.val < 384) : NcW K Vc vcpuOf (regA t r) := by
  obtain ⟨o, ho, e⟩ := regA_eq' (t := t) hr
  rw [e]; exact cw_lo hVn hX ht h0 (by omega) (by omega) (by omega)

theorem cw_regs (hVn : VcNone K Vc) (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb)
    (h0 : vcpuOf t = 0#u64) : Regs (NcW K Vc vcpuOf) t := fun _ hr => cw_reg hVn hX ht h0 hr

/-- A TCB's `STATE` is outside the cut, whatever the thread's binding (rule 8's lock words are the registers). -/
theorem nv_st (hVn : VcNone K Vc) (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb) :
    NvA K Vc vcpuOf (stA t) := by
  rw [stA_eq]
  obtain ⟨hr, hv, -⟩ := hX.tcbW t ht 3328#u64 (by simp) (by simp) (by simp)
  have h3 : (3328#u64 : U64).val = 3328 := by simp
  exact nvd_of (ngR_of_tcb hr (Or.inr (by rw [hv, h3]; unfold RegOffA FpOffA; omega)))
    (n7_of_ne hVn (by rw [hr]; intro e; cases e))

theorem cw_tslot (hVn : VcNone K Vc) (hK : RegionOK K) (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb)
    {i : U64} (hi : i.val < 7) :
    NcW K Vc vcpuOf (slotIdx t i) ∧ NcW K Vc vcpuOf (core.num.U64.wrapping_add (slotIdx t i) 8#u64) := by
  obtain ⟨hs, -, r8, -, -, -⟩ := hX.tslot t ht i hi
  exact ⟨ncW_of_ne hVn (fun _ => by rw [hK.slot _ hs]; intro e; cases e) (by rw [hK.slot _ hs]; intro e; cases e),
    ncW_of_ne hVn (fun _ => by rw [r8]; intro e; cases e) (by rw [r8]; intro e; cases e)⟩

theorem cw_ep (hVn : VcNone K Vc) (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .ep) {o : U64}
    (h1 : o.val < 16) (h2 : o.val % 8 = 0) : NcW K Vc vcpuOf (core.num.U64.wrapping_add p o) :=
  ncW_robj hVn (hX.epW p hp o h1 h2).1

theorem cw_rp (hVn : VcNone K Vc) (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .reply) {o : U64}
    (h1 : o.val < 32) (h2 : o.val % 8 = 0) : NcW K Vc vcpuOf (core.num.U64.wrapping_add p o) :=
  ncW_robj hVn (hX.rpW p hp o h1 h2).1

theorem cw_ntfn (hVn : VcNone K Vc) (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .ntfn) {o : U64}
    (h1 : o.val < 64) (h2 : o.val % 8 = 0) : NcW K Vc vcpuOf (core.num.U64.wrapping_add p o) := by
  obtain ⟨r, -, -⟩ := hX.ntW p hp o h1 h2
  exact ncW_of_ne hVn (fun _ => by rw [r]; intro e; cases e) (by rw [r]; intro e; cases e)

theorem cw_scb (hVn : VcNone K Vc) (hX : RegionOKX K) {sc b : U64} {z : Nat} (hz : K.heap sc = some (.sc z))
    (hb : InSC sc z b) : NcW K Vc vcpuOf b :=
  ncW_rsc hVn (hX.scW sc z hz b hb)

theorem cw_scw (hVn : VcNone K Vc) (hX : RegionOKX K) {sc : U64} {z : Nat} (hz : K.heap sc = some (.sc z))
    {o : U64} (ho : o.val < 128) (h8 : o.val % 8 = 0) : NcW K Vc vcpuOf (core.num.U64.wrapping_add sc o) := by
  obtain ⟨-, -, -, rm⟩ := sc_off hX hz ho h8
  exact ncW_rsc hVn rm

theorem cw_scA (hVn : VcNone K Vc) (hX : RegionOKX K) {sc : U64} {z : Nat} (hz : K.heap sc = some (.sc z)) :
    ScAcc (NcW K Vc vcpuOf) (NcW K Vc vcpuOf) sc z :=
  ⟨fun _ _ hb => cw_scb hVn hX hz hb, fun _ _ hb => cw_scb hVn hX hz hb.inSC,
    cw_scw hVn hX hz (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED])⟩

/-- The decided thread's early words (`slTW`) of a heap TCB are outside the cut. -/
theorem nv_slTW (hVn : VcNone K Vc) (hX : RegionOKX K) {t b : U64} (ht : K.heap t = some .tcb)
    (hb : slTW t b) : NvA K Vc vcpuOf b := by
  obtain ⟨-, h⟩ := hb
  rcases h with rfl | rfl | rfl | rfl
  · exact nvA_of_ncW (cw_hi hVn hX ht (o := 3360#u64) (by simp) (by simp) (by simp))
  · exact nv_st hVn hX ht
  · exact nvA_of_ncW (cw_hi hVn hX ht (o := 3376#u64) (by simp) (by simp) (by simp))
  · exact nvA_of_ncW (cw_hi hVn hX ht (o := 3464#u64) (by simp) (by simp) (by simp))

/-- `VmRootR` is monotone in its read set. -/
theorem vmRootR_mono {S : Type} {st : machine.Store S} [L : LawfulStore st] {R R' : U64 → Prop} {X : S} {d : U64}
    (hR : ∀ q, R q → R' q) (h : VmRootR (L := L) R X d) : VmRootR (L := L) R' X d :=
  ⟨h.1, fun q ha hn => h.2 q ha (fun hr => hn (hR q hr))⟩

/-! ### The walks' words over a read predicate (P2-A64X gen 20)

The syscall walks are stated once over a read predicate `R` (the accepted runs over `R` / `NcW`, the declines over
`R`); the cut above is their `R := NcW` / `NvA` instance, `P2/CutSlP.lean`'s the joint cut's. -/

/-- **`R` holds of the rule-7/8-free words of the typed regions and of the kernel globals** (`RdCutA`'s shape at
`NcW`). -/
structure SlRdA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (R : U64 → Prop) : Prop where
  reg : ∀ b, NcW K Vc vcpuOf b → region K b ≠ .none → R b
  ks : ∀ o : U64, o.val < 223488 → NcW K Vc vcpuOf (core.num.U64.wrapping_add K.ksb o) →
    R (core.num.U64.wrapping_add K.ksb o)

theorem slRdA_ncW : SlRdA K Vc vcpuOf (NcW K Vc vcpuOf) := ⟨fun _ h _ => h, fun _ _ h => h⟩

theorem rdCutA_sl {R : U64 → Prop} (h : RdCutA K Vc vcpuOf R) : SlRdA K Vc vcpuOf R :=
  ⟨fun b hb hr => h.reg b (nvA_of_ncW hb) hr, fun o ho hb => h.ks o ho (nvA_of_ncW hb)⟩

/-- **`R` holds of the rule-7/8-free ASID words `set_vm_root` may read at memory `m`.** -/
def SlTabA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (R : U64 → Prop) (m : U64 → U64) : Prop :=
  ∀ hi : U64, hi.val < 128 → (NcW K Vc vcpuOf (atAF K.ksb hi) → R (atAF K.ksb hi)) ∧
    ∀ lo : U64, lo.val < 512 → m (atAF K.ksb hi) ≠ 0#u64 → NcW K Vc vcpuOf (peAF (m (atAF K.ksb hi)) lo) →
      R (peAF (m (atAF K.ksb hi)) lo)

theorem slTabA_ncW {m : U64 → U64} : SlTabA K Vc vcpuOf (NcW K Vc vcpuOf) m := fun _ _ => ⟨id, fun _ _ _ => id⟩

theorem slTabA_nvA {m : U64 → U64} : SlTabA K Vc vcpuOf (NvA K Vc vcpuOf) m :=
  fun _ _ => ⟨nvA_of_ncW, fun _ _ _ => nvA_of_ncW⟩

section rd
variable {R : U64 → Prop}

theorem cr_hi (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {t o : U64}
    (ht : K.heap t = some .tcb) (h1 : 3336 ≤ o.val) (h2 : o.val < 4096) (h3 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add t o) :=
  H.reg _ (cw_hi hVn hX ht h1 h2 h3) (by rw [(hX.tcbW t ht o (by omega) h2 h3).1]; intro e; cases e)

theorem cr_lo (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {t o : U64}
    (ht : K.heap t = some .tcb) (h0 : vcpuOf t = 0#u64) (h1 : 224 ≤ o.val) (h2 : o.val < 4096) (h3 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add t o) :=
  H.reg _ (cw_lo hVn hX ht h0 h1 h2 h3) (by rw [(hX.tcbW t ht o h1 h2 h3).1]; intro e; cases e)

theorem cr_reg (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {t r : U64}
    (ht : K.heap t = some .tcb) (h0 : vcpuOf t = 0#u64) (hr : r.val < 384) : R (regA t r) := by
  obtain ⟨o, ho, e⟩ := regA_eq' (t := t) hr
  rw [e]; exact cr_lo H hVn hX ht h0 (by omega) (by omega) (by omega)

theorem cr_regs (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {t : U64}
    (ht : K.heap t = some .tcb) (h0 : vcpuOf t = 0#u64) : Regs R t := fun _ hr => cr_reg H hVn hX ht h0 hr

theorem cr_tslot (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hK : RegionOK K) (hX : RegionOKX K) {t : U64}
    (ht : K.heap t = some .tcb) {i : U64} (hi : i.val < 7) :
    R (slotIdx t i) ∧ R (core.num.U64.wrapping_add (slotIdx t i) 8#u64) := by
  obtain ⟨hs, -, r8, -, -, -⟩ := hX.tslot t ht i hi
  exact ⟨H.reg _ (cw_tslot hVn hK hX ht hi).1 (by rw [hK.slot _ hs]; intro e; cases e),
    H.reg _ (cw_tslot hVn hK hX ht hi).2 (by rw [r8]; intro e; cases e)⟩

theorem cr_ep (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {p : U64}
    (hp : K.heap p = some .ep) {o : U64} (h1 : o.val < 16) (h2 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add p o) :=
  H.reg _ (cw_ep hVn hX hp h1 h2) (by rw [(hX.epW p hp o h1 h2).1]; intro e; cases e)

theorem cr_rp (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {p : U64}
    (hp : K.heap p = some .reply) {o : U64} (h1 : o.val < 32) (h2 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add p o) :=
  H.reg _ (cw_rp hVn hX hp h1 h2) (by rw [(hX.rpW p hp o h1 h2).1]; intro e; cases e)

theorem cr_ntfn (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {p : U64}
    (hp : K.heap p = some .ntfn) {o : U64} (h1 : o.val < 64) (h2 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add p o) :=
  H.reg _ (cw_ntfn hVn hX hp h1 h2) (by rw [(hX.ntW p hp o h1 h2).1]; intro e; cases e)

theorem cr_scb (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {sc b : U64} {z : Nat}
    (hz : K.heap sc = some (.sc z)) (hb : InSC sc z b) : R b :=
  H.reg _ (cw_scb hVn hX hz hb) (by rw [hX.scW sc z hz b hb]; intro e; cases e)

theorem cr_scw (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {sc : U64} {z : Nat}
    (hz : K.heap sc = some (.sc z)) {o : U64} (ho : o.val < 128) (h8 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add sc o) :=
  H.reg _ (cw_scw hVn hX hz ho h8) (by rw [(sc_off hX hz ho h8).2.2.2]; intro e; cases e)

theorem cr_scA (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {sc : U64} {z : Nat}
    (hz : K.heap sc = some (.sc z)) : ScAcc R (NcW K Vc vcpuOf) sc z :=
  ⟨fun _ _ hb => cr_scb H hVn hX hz hb, fun _ _ hb => cw_scb hVn hX hz hb.inSC,
    cw_scw hVn hX hz (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED])⟩

/-- A TCB's `STATE` is `R`'s, whatever the thread's binding (`nv_st` over a read cut). -/
theorem nr_st (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {t : U64}
    (ht : K.heap t = some .tcb) : R (stA t) :=
  hR.reg _ (nv_st hVn hX ht) (by
    rw [stA_eq, (hX.tcbW t ht 3328#u64 (by simp) (by simp) (by simp)).1]; intro e; cases e)

/-- The decided thread's early words (`slTW`) of a heap TCB are `R`'s (`nv_slTW` over a read cut). -/
theorem nr_slTW (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (hX : RegionOKX K) {t b : U64}
    (ht : K.heap t = some .tcb) (hb : slTW t b) : R b := by
  obtain ⟨-, h⟩ := hb
  rcases h with rfl | rfl | rfl | rfl
  · exact cr_hi (rdCutA_sl hR) hVn hX ht (o := 3360#u64) (by simp) (by simp) (by simp)
  · exact nr_st hR hVn hX ht
  · exact cr_hi (rdCutA_sl hR) hVn hX ht (o := 3376#u64) (by simp) (by simp) (by simp)
  · exact cr_hi (rdCutA_sl hR) hVn hX ht (o := 3464#u64) (by simp) (by simp) (by simp)

end rd

end words

/-! ## The common words at the prefix state -/

section com
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {Cs Ω U Sg Ac : Set U64} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- A node word is `R`'s (P2-A64X gen 20; `cw_node` is the `NcW` instance). -/
theorem cr_node {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hVn : VcNone K Vc) {s : S} (B : SlNB (L := L) K s)
    {T : Set U64} (hN : NodePlaced st T s (L.cpu s)) {o : U64} (ho : o.val < 4288) :
    R (L.nodeAt s (L.cpu s) o) := by
  have v := nodeAt_val hN ho
  have hr := B.rx.node _ _ ⟨B.cpu, by rw [v]; simp only [LawfulStore.nodeBase, B.ksb]; omega,
    by rw [v]; simp only [LawfulStore.nodeBase, B.ksb]; omega⟩
  exact H.reg _ (ncW_rnode hVn hr) (by rw [hr]; intro e; cases e)

theorem cw_node (hVn : VcNone K Vc) {s : S} (B : SlNB (L := L) K s) {T : Set U64}
    (hN : NodePlaced st T s (L.cpu s)) {o : U64} (ho : o.val < 4288) :
    NcW K Vc vcpuOf (L.nodeAt s (L.cpu s) o) :=
  cr_node slRdA_ncW hVn B hN ho

theorem cw_ks {s : S} (B : SlNB (L := L) K s) {T : Set U64} (hN : NodePlaced st T s (L.cpu s))
    (hO : VcOut Vc (L.ksb s) (L.mem s)) {o : U64} (ho : o.val < 256) (h8 : o.val % 8 = 0) :
    NcW K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) := by
  have hf := hN.fits
  have ha := hN.align
  simp only [LawfulStore.nodeBase] at hf ha
  have e : (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hal : Aligned (core.num.U64.wrapping_add (L.ksb s) o) := by unfold Aligned; rw [e]; omega
  exact cw_none (B.rx.ks _ hal (by rw [e, ← B.ksb]; omega) (by rw [e, ← B.ksb]; omega)) (hO.ks o (by omega))

/-- A kernel-global word is `R`'s (P2-A64X gen 20). -/
theorem cr_ks {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) {s : S} (B : SlNB (L := L) K s) {T : Set U64}
    (hN : NodePlaced st T s (L.cpu s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) {o : U64} (ho : o.val < 256)
    (h8 : o.val % 8 = 0) : R (core.num.U64.wrapping_add (L.ksb s) o) := by
  have c := cw_ks (vcpuOf := vcpuOf) B hN hO ho h8
  rw [B.ksb] at c ⊢
  exact H.ks o (by omega) c

/-- **A thread whose `VCPU` word reads 0 at the prefix state has no bound VCPU** (`VcEnt.vof` at the entry; the
prefix keeps the word). -/
theorem sl_ub (hA : P0.ArchTotal ar) {s : S} (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {d : U64}
    (hd : K.heap d = some .tcb) (h0 : L.mem X (core.num.U64.wrapping_add d 3664#u64) = 0#u64) :
    vcpuOf d = 0#u64 := by
  have E := F.E
  rw [← hE.vof d hd]
  show L.mem s (core.num.U64.wrapping_add d 3664#u64) = 0#u64
  rw [← lp_mem ar hA E.hT E.hN E.hcT LP (F.B.rx.tcbW _ hd 3664#u64 (by simp) (by simp) (by simp)).2.2
    (not_slDS_tcb F.B.rx E.hN E.hT E.hcT E.hSt.1 F.Hh.ksb F.Hh.cpu hd (by simp) (by simp) (by simp) (by simp))]
  exact h0

/-- An SC homed here: its head refill at the prefix state is `R`'s (P2-A64X gen 20). -/
theorem rdHead_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1))
    {sc : U64} (hs : ScHere (st := st) K K.heap.scBits K.heap.scs s sc) :
    RdHead (L := L) R X sc := by
  have E := F.E
  have hX := F.B.rx
  obtain ⟨hz, hin, hmx, -⟩ := hs
  have hW : RefillsWF st X sc (K.heap.scBits sc) := by
    refine ((E.hI a X a1 LP).2.2.2.2.all sc hin).1 ?_
    obtain ⟨-, am, -, rm⟩ := sc_off hX hz (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
      (by simp [layout.sc.REFILL_MAX])
    show L.mem X (core.num.U64.wrapping_add sc layout.sc.REFILL_MAX) ≠ 0#u64
    rw [lp_mem ar hA E.hT E.hN E.hcT LP am (not_slDS_reg hX E.hN E.hT E.hcT E.hSt.1 F.Hh.ksb F.Hh.cpu
      (by rw [rm]; intro c h; cases h) (by rw [rm]; intro h; cases h))]
    exact hmx
  exact ScAcc.head (cr_scA H hVn hX hz) hW

/-- An SC homed here: its head refill at the prefix state is rule-7/8 free. -/
theorem rdHead_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1))
    {sc : U64} (hs : ScHere (st := st) K K.heap.scBits K.heap.scs s sc) :
    RdHead (L := L) (NcW K Vc vcpuOf) X sc :=
  rdHead_cutR ar slRdA_ncW hA hVn F LP hs

/-- **The common words at the prefix state are rule-7/8 free** (`slAccC_nu` at `NcW`: the kernel globals, ASID
table and pools by `VcOut`). -/
theorem slAccC_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s)) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    SlAccC (L := L) K.heap.scBits R (NcW K Vc vcpuOf) X := by
  have B := F.B
  have E := F.E
  have Hh := F.Hh
  have hX := B.rx
  obtain ⟨kX, cX, -, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have nX : ∀ o, L.nodeAt X (L.cpu X) o = L.nodeAt s (L.cpu s) o := fun o => by rw [cX, nodeAt_of_ksb kX]
  have eN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 48 → o.val ≠ 40 →
      L.mem X (L.nodeAt X (L.cpu X) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o h1 h2 h3 h4 => by
    rw [nX]
    exact lp_mem ar hA E.hT E.hN E.hcT LP (nodeAt_aligned E.hN h1 h2) (not_slDS_node E.hN E.hT E.hcT h1 h3 h4)
  have hO' : VcOut Vc K.ksb (L.mem s) := by rw [← B.ksb]; exact hO
  have ks : ∀ {o : U64}, o.val < 256 → o.val % 8 = 0 →
      R (core.num.U64.wrapping_add (L.ksb X) o) :=
    fun h1 h2 => by rw [kX]; exact cr_ks H B E.hN hO h1 h2
  refine ⟨fun o h1 _ => by rw [nX]; exact ⟨cr_node H hVn B E.hN h1, cw_node hVn B E.hN h1⟩,
    ks (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]),
    ks (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]),
    ks (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT]), fun hi hhi => ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [kX, B.ksb]
    obtain ⟨r0, a0⟩ := hX.asidT hi hhi
    have e0 : L.mem X (atAF K.ksb hi) = L.mem s (atAF K.ksb hi) :=
      lp_mem ar hA E.hT E.hN E.hcT LP a0 (not_slDS_reg hX E.hN E.hT E.hcT E.hSt.1 Hh.ksb Hh.cpu
        (by rw [r0]; intro c h; cases h) (by rw [r0]; intro h; cases h))
    refine ⟨(hT hi hhi).1 (cw_none r0 (hO'.ks _ (atAF_off hhi))), fun lo hlo hne => ?_⟩
    rw [e0] at hne ⊢
    exact (hT hi hhi).2 lo hlo hne (cw_none (F.Ai.pool hi hhi hne lo hlo).2 (hO'.pool hi hhi hne lo hlo))
  · have eTm : L.mem X (tmA (L := L) X) = L.mem s (tmA (L := L) s) :=
      eN _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        (by simp [layout.node.TIMER_MIN])
    rw [eTm] at h ⊢
    exact cr_hi H hVn hX (Hh.tm h).1 (o := 3528#u64) (by simp) (by simp) (by simp)
  · have eRh : L.mem X (rhA (L := L) X) = L.mem s (rhA (L := L) s) :=
      eN _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
        (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
    rw [eRh] at h ⊢
    obtain ⟨ht, hs⟩ := Hh.rh h
    have eS : L.mem X (scA (L.mem s (rhA (L := L) s))) = L.mem s (scA (L.mem s (rhA (L := L) s))) :=
      lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ ht 3464#u64 (by simp) (by simp) (by simp)).2.2
        (not_slDS_tcb hX E.hN E.hT E.hcT E.hSt.1 Hh.ksb Hh.cpu ht (by simp) (by simp) (by simp) (by simp))
    rw [eS]
    exact ⟨cr_hi H hVn hX ht (o := 3464#u64) (by simp) (by simp) (by simp), fun b _ hb => cr_scb H hVn hX hs.1 hb,
      rdHead_cutR ar H hA hVn F LP hs⟩

theorem slAccC_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    SlAccC (L := L) K.heap.scBits (NcW K Vc vcpuOf) (NcW K Vc vcpuOf) X :=
  slAccC_cutR ar slRdA_ncW hA hVn F hO slTabA_ncW LP

theorem slCom_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s)) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    SlCom (L := L) R X := by
  have C := slAccC_cutR ar H hA hVn F hO hT LP
  exact ⟨fun o h1 h2 => (C.nd o h1 h2).1, C.dt, C.cd,
    ⟨(C.nd _ (by simp [l1Off]) (by simp [l1Off])).1, fun inv hinv => (C.nd _ (by simp; omega) (by simp <;> omega)).1⟩,
    C.tm, fun h => ⟨(C.rh h).1, (C.rh h).2.2⟩⟩

theorem slCom_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) : SlCom (L := L) (NcW K Vc vcpuOf) X :=
  slCom_cutR ar slRdA_ncW hA hVn F hO slTabA_ncW LP

/-- **`set_vm_root d`'s words at the prefix state are rule-7/8 free**, for an unbound heap TCB `d` running no VCPU
(`vmRootR_nu`, cut by `vmRootR_cut`). -/
theorem sl_vrCutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {d : U64} (hdT : d ∈ K.heap.tcbs)
    (hdt : K.heap d = some .tcb) (hd0 : vcpuOf d = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64) :
    VmRootR (L := L) R X d := by
  have C := slAccC_cutR ar H hA hVn F hO hT LP
  have hX := F.B.rx
  obtain ⟨⟨Q, Rq, hSQ⟩, -, -, -, -⟩ := F.E.hI a X a1 LP
  have hdA := hSQ.tcbs d hdT
  have hv8 : core.num.U64.wrapping_add (vtA d) 8#u64 = fld d 40#u64 := by
    rw [vtA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
  have hvt := cr_tslot H hVn F.B.rok hX hdt (i := layout.tcb.SLOT_VTABLE)
    (by simp [layout.tcb.SLOT_VTABLE])
  rw [← vtA_slot] at hvt
  -- (224 ruling) `HIGH_VSPACE`'s words (offsets 192, 200) are slot 6's, not TCB words
  have hhv := cr_tslot H hVn F.B.rok hX hdt (i := layout.tcb.SLOT_HIGH_VSPACE)
    (by simp [layout.tcb.SLOT_HIGH_VSPACE])
  have hvS : hvA d = slotIdx d layout.tcb.SLOT_HIGH_VSPACE := by
    unfold hvA slotIdx layout.cte.SIZE
    rfl
  rw [← hvS] at hhv
  have hR : ∀ b, VmRdW (L := L) X d b → R b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact cr_hi H hVn hX hdt (o := 3664#u64) (by simp) (by simp) (by simp)
    · exact hvt.1
    · exact hvt.2
    · exact hhv.1
    · exact hhv.2
    · exact C.kr
    · rw [stA_eq]; exact cr_lo H hVn hX hdt hd0 (o := 3328#u64) (by simp) (by simp) (by simp)
    · exact cr_hi H hVn hX hdt (o := 3672#u64) (by simp) (by simp) (by simp)
    · exact (C.tab hi hhi).1
    · exact (C.tab hi hhi).2 lo hlo hne0
  exact vmRootR_mono (fun q hq => not_not.mp hq.2)
    (vmRootR_cut (G := fun b => ¬ R b) (vmRootR_nu ar hA F.B F.E F.Hh F.Ai LP hdT hdt hrv) hrv
      (fun b hb => not_not.mpr (hR b hb)))

theorem sl_vrCut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {d : U64} (hdT : d ∈ K.heap.tcbs)
    (hdt : K.heap d = some .tcb) (hd0 : vcpuOf d = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64) :
    VmRootR (L := L) (NcW K Vc vcpuOf) X d :=
  sl_vrCutR ar slRdA_ncW hA hVn F hO slTabA_ncW LP hdT hdt hd0 hrv

end com

/-! ## The accepted run at the cut -/

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {Cs Ω U Sg Ac : Set U64} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- The trap arm's handler has no bound VCPU (`FaultChecks.vcpu`). -/
theorem flt_ub (hA : P0.ArchTotal ar) {s : S} (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1))
    {ptr badge dest r : U64} (hc : FaultChecks st X (L.curW s) ptr badge dest r) (hdt : K.heap dest = some .tcb) :
    vcpuOf dest = 0#u64 := by
  have h := hc.vcpu
  rw [eq_of_spec_fd (vcpu.bound.spec _ dest)] at h
  exact sl_ub ar hA F hE LP hdt (ok_inj_ff h)

/-- The ReplyRecv arm's receiver has no bound VCPU (`RRChecksG.vcpu`). -/
theorem rr_ubS (hA : P0.ArchTotal ar) {s : S} (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1))
    {u usc : U64} (hc : RRChecks st ar X a1 (L.curW s) found.1 found.2 u usc) (hut : K.heap u = some .tcb) :
    vcpuOf u = 0#u64 := by
  obtain ⟨i, hi, hi0⟩ := hc.vcpu
  rw [eq_of_spec_fd (vcpu.bound.spec _ u)] at hi
  exact sl_ub ar hA F hE LP hut (by rw [ok_inj_ff hi]; exact UScalar.eq_of_val_eq (by simpa using hi0))

set_option maxHeartbeats 4000000 in
/-- **The accepted trap arm's words are `R`'s** (`FltAcc` at `R` / `NcW`, P2-A64X gen 20; the handler unbound, its IPC
buffer user words, `VcU`). -/
theorem fltAcc_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc)
    (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {ptr badge dest r : U64}
    (hc : FaultChecks st X (L.curW s) ptr badge dest r) :
    FltAcc (L := L) K.heap.scBits R (NcW K Vc vcpuOf) X (L.curW s) ptr dest r := by
  have B := F.B
  have E := F.E
  have Hh := F.Hh
  have hK := B.rok
  have hX := B.rx
  have C := slAccC_cutR ar H hA hVn F hO hT LP
  obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have hc0 := E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  obtain ⟨hep, -⟩ := trap_ep ar hA E F.N F.I hS LP hc
  obtain ⟨hdt, -, -, -⟩ := E.hSd hS a X a1 LP hc
  have ecw := lp_cur ar hA E.hT E.hN E.hcT LP
  have hF := E.hF hS a X a1 LP
  have hdT : dest ∈ K.heap.tcbs := (sl_flt_q hF ecw hc dest (Or.inl rfl)).1
  have hrv := sl_flt_rv0 hF (E.hRV a X a1 LP) ecw hc
  have hd0 := flt_ub ar hA F hE LP hc hdt
  obtain ⟨hz, -, -, -⟩ := F.Ai.dsc hS a X a1 LP hc
  obtain ⟨hrp, -⟩ := F.Ai.frp hS a X a1 LP hc
  have eSc : L.mem X (scA dest) = L.mem s (scA dest) :=
    lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hdt 3464#u64 (by simp) (by simp) (by simp)).2.2
      (not_slDS_tcb hX E.hN E.hT E.hcT hc0 Hh.ksb Hh.cpu hdt (by simp) (by simp) (by simp) (by simp))
  have th : ∀ y, K.heap y = some .tcb → ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      NcW K Vc vcpuOf (core.num.U64.wrapping_add y o) := fun y hy o h1 h2 h3 => cw_hi hVn hX hy h1 h2 h3
  have tr : ∀ y, K.heap y = some .tcb → ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      R (core.num.U64.wrapping_add y o) := fun y hy o h1 h2 h3 => cr_hi H hVn hX hy h1 h2 h3
  exact
  { tl :=
    { nd := C.nd
      dt := C.dt
      vr := sl_vrCutR ar H hA hVn F hO hT LP hdT hdt hd0 hrv
      dsc0 := tr _ hdt 3464#u64 (by simp) (by simp) (by simp)
      diq := tr _ hdt 3592#u64 (by simp) (by simp) (by simp)
      dyt := tr _ hdt 3472#u64 (by simp) (by simp) (by simp)
      dst := by rw [stA_eq]; exact cr_lo H hVn hX hdt hd0 (o := 3328#u64) (by simp) (by simp) (by simp)
      dfi := cr_reg H hVn hX hdt hd0 (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
      dni := cw_reg hVn hX hdt hd0 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])
      dsw := ⟨th _ hdt 3480#u64 (by simp) (by simp) (by simp), th _ hdt 3488#u64 (by simp) (by simp) (by simp)⟩
      spo := by
        rw [eSc]; exact cr_scw H hVn hX hz (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
          (by simp [layout.sc.SPORADIC])
      dsc := by rw [eSc]; exact cr_scA H hVn hX hz
      csc := by rw [ecs]; exact cr_scA H hVn hX Hh.cs.1
      tm := C.tm
      rh := fun h => ⟨(C.rh h).1, (C.rh h).2.1⟩ }
    cd := C.cd
    rhd := fun h => (C.rh h).2.2
    fh := fun sl hsl => by
      rw [tcb_slot_val] at hsl
      obtain rfl := ok_inj_ff hsl
      exact cr_tslot H hVn hK hX hc0 (by simp [layout.tcb.SLOT_FAULT_HANDLER])
    eph := ⟨cr_ep H hVn hX hep (o := layout.ep.HEAD) (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD]),
      cw_ep hVn hX hep (o := layout.ep.HEAD) (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD])⟩
    ept := ⟨cr_ep H hVn hX hep (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE])
        (by simp [layout.ep.TAIL_STATE]),
      cw_ep hVn hX hep (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE]) (by simp [layout.ep.TAIL_STATE])⟩
    tfw := ⟨th _ hc0 3376#u64 (by simp) (by simp) (by simp), th _ hc0 3384#u64 (by simp) (by simp) (by simp),
      th _ hc0 3392#u64 (by simp) (by simp) (by simp), th _ hc0 3400#u64 (by simp) (by simp) (by simp),
      th _ hc0 3408#u64 (by simp) (by simp) (by simp), th _ hc0 3416#u64 (by simp) (by simp) (by simp),
      th _ hc0 3424#u64 (by simp) (by simp) (by simp)⟩
    tf := fun o ho => tr _ hc0 o (by rcases ho with h | h | h | h <;> omega)
      (by rcases ho with h | h | h | h <;> omega) (by rcases ho with h | h | h | h <;> omega)
    tfl := tr _ hc0 3456#u64 (by simp) (by simp) (by simp)
    treg := cr_regs H hVn hX hc0 ct0
    trp := th _ hc0 3360#u64 (by simp) (by simp) (by simp)
    drp := tr _ hdt 3360#u64 (by simp) (by simp) (by simp)
    daf := tr _ hdt 3520#u64 (by simp) (by simp) (by simp)
    ddo := tr _ hdt 3432#u64 (by simp) (by simp) (by simp)
    dpr := tr _ hdt 3448#u64 (by simp) (by simp) (by simp)
    dvc := tr _ hdt 3664#u64 (by simp) (by simp) (by simp)
    den := tr _ hdt 3496#u64 (by simp) (by simp) (by simp)
    dib := tr _ hdt 3512#u64 (by simp) (by simp) (by simp)
    dbs := fun sl hsl => by
      rw [tcb_slot_val] at hsl
      obtain rfl := ok_inj_ff hsl
      exact cr_tslot H hVn hK hX hdt (by simp [layout.tcb.SLOT_BUFFER])
    dw := ⟨th _ hdt 3496#u64 (by simp) (by simp) (by simp), th _ hdt 3504#u64 (by simp) (by simp) (by simp)⟩
    dreg := cw_regs hVn hX hdt hd0
    nxt := fun hne => th _ (F.Ai.nq hS a X a1 LP hc hne).1 3504#u64 (by simp) (by simp) (by simp)
    buf := fun rb hrb hne i hi => cw_user hX hVU (F.Ai.fbuf hS a X a1 LP hc rb hrb hne i hi).2
    rt := cw_rp hVn hX hrp (o := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB]) }

set_option maxHeartbeats 4000000 in
/-- **The accepted trap arm's words are rule-7/8 free** (`FltAcc` at `NcW` / `NcW`; the handler unbound, its IPC
buffer user words, `VcU`). -/
theorem fltAcc_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {ptr badge dest r : U64}
    (hc : FaultChecks st X (L.curW s) ptr badge dest r) :
    FltAcc (L := L) K.heap.scBits (NcW K Vc vcpuOf) (NcW K Vc vcpuOf) X (L.curW s) ptr dest r :=
  fltAcc_cutR ar slRdA_ncW hA hVn hVU F hE hO slTabA_ncW hS LP hc

/-- The current thread's bound notification words (ReplyRecv arm) are `R`'s (P2-A64X gen 20). -/
theorem rr_ntfCutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hS : ¬ SlTrap st s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    ∀ nt, obj.Tcb.bound_ntfn st (L.curW s) X = ok nt → (nt != 0#u64) = true →
      R (core.num.U64.wrapping_add nt layout.ntfn.TAIL_STATE) ∧ R (core.num.U64.wrapping_add nt layout.ntfn.SC) := by
  intro nt hnt hne
  have E := F.E
  obtain ⟨-, -, aT, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have eB : L.mem X (boundA (L.curW s)) = L.mem s (boundA (L.curW s)) :=
    aT _ E.hcT 3368#u64 (by simp) (by simp) (by simp)
  have e1 := (eq_of_spec_fd (obj.Tcb.bound_ntfn.val X (L.curW s))).symm.trans hnt
  have en : nt = L.mem X (boundA (L.curW s)) := (ok_inj_ff e1).symm
  subst en
  have h0 : L.mem X (boundA (L.curW s)) ≠ 0#u64 := fun h0 => by rw [h0] at hne; simp at hne
  rw [eB] at h0 ⊢
  obtain ⟨hn, -⟩ := F.Hh.ntf hS h0
  exact ⟨cr_ntfn H hVn F.B.rx hn (by simp [layout.ntfn.TAIL_STATE]) (by simp [layout.ntfn.TAIL_STATE]),
    cr_ntfn H hVn F.B.rx hn (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC])⟩

/-- The current thread's bound notification words (ReplyRecv arm) are rule-7/8 free. -/
theorem rr_ntfCut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hS : ¬ SlTrap st s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    ∀ nt, obj.Tcb.bound_ntfn st (L.curW s) X = ok nt → (nt != 0#u64) = true →
      NcW K Vc vcpuOf (core.num.U64.wrapping_add nt layout.ntfn.TAIL_STATE) ∧
        NcW K Vc vcpuOf (core.num.U64.wrapping_add nt layout.ntfn.SC) :=
  rr_ntfCutR ar slRdA_ncW hA hVn F hS LP

set_option maxHeartbeats 4000000 in
/-- **The accepted ReplyRecv arm's words are `R`'s** (`RrAcc` at `R` / `NcW`, P2-A64X gen 20; the receiver unbound, the
caller's IPC buffer user words, `VcU`). -/
theorem rrAcc_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc)
    (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s)) (hu : ∀ b ∈ K.user, NcW K Vc vcpuOf b → R b)
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {u usc : U64}
    (hc : RRChecks st ar X a1 (L.curW s) found.1 found.2 u usc) :
    RrAcc (L := L) K.heap.scBits R (NcW K Vc vcpuOf) X (L.curW s) found.1 found.2 u usc := by
  have B := F.B
  have E := F.E
  have Hh := F.Hh
  have I := F.I
  have hK := B.rok
  have hX := B.rx
  have C := slAccC_cutR ar H hA hVn F hO hT LP
  obtain ⟨-, cX, aT, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have hc0 := E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  obtain ⟨hut, hus, -, -, -⟩ := E.hSu hS a X a1 LP u usc hc
  have hu0 := rr_ubS ar hA F hE LP hc hut
  have nT : ∀ {t o : U64}, K.heap t = some .tcb → 224 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      o.val ≠ 528 → ¬ SlDS (L := L) s (core.num.U64.wrapping_add t o) := fun ht h1 h2 h3 h4 =>
    not_slDS_tcb hX E.hN E.hT E.hcT hc0 Hh.ksb Hh.cpu ht h1 h2 h3 h4
  have Hs := rr_uscA ar hA hX E Hh I hS LP hc hut hus
  obtain ⟨hz, hin0, hmx0, hco⟩ := Hs
  have hrp := F.N.hrp hS
  have hepH := Hh.ep hS
  obtain ⟨-, aC, -, rC⟩ := sc_off hX hz (o := layout.sc.CORE) (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])
  have eC : L.mem X (core.num.U64.wrapping_add usc layout.sc.CORE) = L.cpu X := by
    rw [lp_mem ar hA E.hT E.hN E.hcT LP aC (not_slDS_reg hX E.hN E.hT E.hcT hc0 Hh.ksb Hh.cpu
      (by rw [rC]; intro c h; cases h) (by rw [rC]; intro h; cases h)), cX]
    have e : core.num.U64.wrapping_add usc layout.sc.CORE = fld usc 16#u64 := by simp [fld, layout.sc.CORE]
    rw [e]
    exact hco
  obtain ⟨hzc, -, -, -⟩ := Hh.csc hS
  have eSt : L.mem X (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    aT _ E.hcT 3464#u64 (by simp) (by simp) (by simp)
  have th : ∀ y, K.heap y = some .tcb → ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      NcW K Vc vcpuOf (core.num.U64.wrapping_add y o) := fun y hy o h1 h2 h3 => cw_hi hVn hX hy h1 h2 h3
  have tr : ∀ y, K.heap y = some .tcb → ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      R (core.num.U64.wrapping_add y o) := fun y hy o h1 h2 h3 => cr_hi H hVn hX hy h1 h2 h3
  have hPl := E.hPl hS a X a1 LP u usc hc
  exact
  { nd := C.nd
    dt := C.dt
    cd := C.cd
    tSt := by rw [stA_eq]; exact cr_lo H hVn hX hc0 ct0 (o := 3328#u64) (by simp) (by simp) (by simp)
    tSc := tr _ hc0 3464#u64 (by simp) (by simp) (by simp)
    tMx := by
      rw [eSt]
      exact cr_scw H hVn hX hzc (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
        (by simp [layout.sc.REFILL_MAX])
    tIq := tr _ hc0 3592#u64 (by simp) (by simp) (by simp)
    tMi := cr_reg H hVn hX hc0 ct0 (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO, layout.reg.X1])
    tBn := tr _ hc0 3368#u64 (by simp) (by simp) (by simp)
    tPr := tr _ hc0 3448#u64 (by simp) (by simp) (by simp)
    tReg := cr_regs H hVn hX hc0 ct0
    tBuf := ⟨_, tcb_slot_val _ _, tr _ hc0 3512#u64 (by simp) (by simp) (by simp),
      (cr_tslot H hVn hK hX hc0 (by simp [layout.tcb.SLOT_BUFFER])).1,
      (cr_tslot H hVn hK hX hc0 (by simp [layout.tcb.SLOT_BUFFER])).2⟩
    tBw := fun buf hb hne i hi => hu _ (F.Ai.rbuf hS a X a1 LP buf hb hne i hi).2
      (cw_user hX hVU (F.Ai.rbuf hS a X a1 LP buf hb hne i hi).2)
    ntf := rr_ntfCutR ar H hA hVn F hS LP
    wRp := th _ hc0 3360#u64 (by simp) (by simp) (by simp)
    wEn := th _ hc0 3496#u64 (by simp) (by simp) (by simp)
    wEp := th _ hc0 3504#u64 (by simp) (by simp) (by simp)
    rRt := cr_rp H hVn hX hrp (o := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
    rNx := cr_rp H hVn hX hrp (o := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
    rPv := cr_rp H hVn hX hrp (o := layout.reply.PREV) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])
    wNx := cw_rp hVn hX hrp (o := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
    wPv := cw_rp hVn hX hrp (o := layout.reply.PREV) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])
    wRt := cw_rp hVn hX hrp (o := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
    uSt := by rw [stA_eq]; exact cr_lo H hVn hX hut hu0 (o := 3328#u64) (by simp) (by simp) (by simp)
    uFt := ⟨tr _ hut 3376#u64 (by simp) (by simp) (by simp), th _ hut 3376#u64 (by simp) (by simp) (by simp)⟩
    uSc := tr _ hut 3464#u64 (by simp) (by simp) (by simp)
    uPr := tr _ hut 3448#u64 (by simp) (by simp) (by simp)
    uAf := tr _ hut 3520#u64 (by simp) (by simp) (by simp)
    uDo := tr _ hut 3432#u64 (by simp) (by simp) (by simp)
    uIq := tr _ hut 3592#u64 (by simp) (by simp) (by simp)
    uMx := cr_scw H hVn hX hz (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
      (by simp [layout.sc.REFILL_MAX])
    uReg := cw_regs hVn hX hut hu0
    uYt := tr _ hut 3472#u64 (by simp) (by simp) (by simp)
    uFi := cr_reg H hVn hX hut hu0 (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    uVr := sl_vrCutR ar H hA hVn F hO hT LP hPl.hu hut hu0 (rr_rv0 ar (E.hRV a X a1 LP) hPl.hu hc)
    uVc := tr _ hut 3664#u64 (by simp) (by simp) (by simp)
    uW1 := tr _ hut 3392#u64 (by simp) (by simp) (by simp)
    eTS := cr_ep H hVn hX hepH (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE])
      (by simp [layout.ep.TAIL_STATE])
    wEh := cw_ep hVn hX hepH (o := layout.ep.HEAD) (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD])
    wEt := cw_ep hVn hX hepH (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE])
      (by simp [layout.ep.TAIL_STATE])
    spo := cr_scw H hVn hX hz (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC])
    cor := cr_scw H hVn hX hz (o := layout.sc.CORE) (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])
    ccs := by
      rw [eC]
      exact (C.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1
    uHd := rdHead_cutR ar H hA hVn F LP ⟨hz, hin0, hmx0, hco⟩
    uscA := cr_scA H hVn hX hz
    csc := by rw [ecs]; exact cr_scA H hVn hX Hh.cs.1
    tm := C.tm
    rh := C.rh }

set_option maxHeartbeats 4000000 in
/-- **The accepted ReplyRecv arm's words are rule-7/8 free** (`RrAcc` at `NcW` / `NcW`; the receiver unbound, the
caller's IPC buffer user words, `VcU`). -/
theorem rrAcc_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {u usc : U64}
    (hc : RRChecks st ar X a1 (L.curW s) found.1 found.2 u usc) :
    RrAcc (L := L) K.heap.scBits (NcW K Vc vcpuOf) (NcW K Vc vcpuOf) X (L.curW s) found.1 found.2 u usc :=
  rrAcc_cutR ar slRdA_ncW hA hVn hVU F hE hO slTabA_ncW (fun _ _ h => h) hS LP hc

/-- **The `STATE` / `BLOCK_OBJ` writes of an accepted ReplyRecv arm on the cut store** (caller and receiver
unbound; any read set, P2-A64X gen 20). -/
theorem rrSW_cutSR {R : U64 → Prop} (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hS : ¬ SlTrap st s) {a X a1}
    (LP : LocalPre (st := st) ar s a (X, a1)) {u usc : U64}
    (hc : RRChecks st ar X a1 (L.curW s) found.1 found.2 u usc) :
    RrSW (L := L) (guard st R (NcW K Vc vcpuOf)) (L.curW s) found.2 u := by
  have hX := F.B.rx
  have hc0 := F.E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have hut := (F.E.hSu hS a X a1 LP u usc hc).1
  have hu0 := rr_ubS ar hA F hE LP hc hut
  have nSt : NcW K Vc vcpuOf (stA (L.curW s)) := by
    rw [stA_eq]; exact cw_lo hVn hX hc0 ct0 (o := 3328#u64) (by simp) (by simp) (by simp)
  have nBl : NcW K Vc vcpuOf (blockA (L.curW s)) := cw_hi hVn hX hc0 (o := 3336#u64) (by simp) (by simp) (by simp)
  have nSu : NcW K Vc vcpuOf (stA u) := by
    rw [stA_eq]; exact cw_lo hVn hX hut hu0 (o := 3328#u64) (by simp) (by simp) (by simp)
  exact
    { tR := SWr.of_W (W := NcW K Vc vcpuOf) nSt
      tN := SWr.of_W (W := NcW K Vc vcpuOf) nSt
      tB := fun _ _ => gst_write (W := NcW K Vc vcpuOf) nSt
      bl := fun _ => gst_write (W := NcW K Vc vcpuOf) nBl
      uI := SWr.of_W (W := NcW K Vc vcpuOf) nSu
      uR := SWr.of_W (W := NcW K Vc vcpuOf) nSu
      uN := SWr.of_W (W := NcW K Vc vcpuOf) nSu }

/-- **The `STATE` / `BLOCK_OBJ` writes of an accepted ReplyRecv arm on the cut store** (caller and receiver
unbound). -/
theorem rrSW_cutS (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hS : ¬ SlTrap st s) {a X a1}
    (LP : LocalPre (st := st) ar s a (X, a1)) {u usc : U64}
    (hc : RRChecks st ar X a1 (L.curW s) found.1 found.2 u usc) :
    RrSW (L := L) (guard st (NcW K Vc vcpuOf) (NcW K Vc vcpuOf)) (L.curW s) found.2 u :=
  rrSW_cutSR ar hA hVn F hE hS LP hc

/-- **An accepted run of the syscall entry runs on `guard st R NcW`** (`guard_acc` at `W := NcW`, P2-A64X gen 20). -/
theorem sl_acc_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc)
    (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s)) (hu : ∀ b ∈ K.user, NcW K Vc vcpuOf b → R b)
    {a : A} {s1 : S} {a1 : A}
    (h : syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1)) :
    syscall.handle_syscall_local (guard st R (NcW K Vc vcpuOf)) ar s a n found =
      ok (true, s1, a1) := by
  have E := F.E
  have hX := F.B.rx
  have hc0 := E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have hpre : PreAcc (L := L) R (NcW K Vc vcpuOf) s :=
    ⟨fun o h1 _ => ⟨cr_node H hVn F.B E.hN h1, cw_node hVn F.B E.hN h1⟩,
      cr_hi H hVn hX hc0 (o := 3456#u64) (by simp) (by simp) (by simp),
      cr_reg H hVn hX hc0 ct0 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP]),
      cw_reg hVn hX hc0 ct0 (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP]),
      cr_reg H hVn hX hc0 ct0 (r := layout.reg.X8) (by simp [layout.reg.X8])⟩
  have hhd : ∀ X a1 csc, LocalPre (st := st) ar s a (X, a1) → sched.cur_sc st X = ok csc →
      RdHead (L := L) R X csc := by
    intro X a1 csc LP hcs
    obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
    have e : csc = L.cscW s := by
      rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X)] at hcs
      rw [← ok_inj_ff hcs]; exact ecs
    subst e
    exact rdHead_cutR ar H hA hVn F LP F.Hh.cs
  exact syscall.handle_syscall_local.guard_acc (gS := guard st R (NcW K Vc vcpuOf))
    (R := R) (W := NcW K Vc vcpuOf) ar hA E.hT E.hN E.hcT hpre hhd (E.hI a) (E.hAs a) (E.hRV a)
    (fun h' => E.hF h' a) (fun h' => E.hy0f h' a)
    (fun hS _ _ LP {_p _b _d _r} hc => fltAcc_cutR ar H hA hVn hVU F hE hO hT hS LP hc)
    (fun hS X a1 LP {_p _b dd _r} hc =>
      ⟨SWr.of_W (W := NcW K Vc vcpuOf) (show NcW K Vc vcpuOf (stA (L.curW s)) by
          rw [stA_eq]; exact cw_lo hVn hX hc0 ct0 (o := 3328#u64) (by simp) (by simp) (by simp)),
        fun _ _ => SWr.of_W (W := NcW K Vc vcpuOf) (show NcW K Vc vcpuOf (stA dd) by
          have hdt := (E.hSd hS a X a1 LP hc).1
          rw [stA_eq]
          exact cw_lo hVn hX hdt (flt_ub ar hA F hE LP hc hdt) (o := 3328#u64) (by simp) (by simp) (by simp))⟩)
    (fun h' => E.hPl h' a) (fun h' => E.hrz h' a) (fun h' => E.hy0r h' a)
    (fun hS _ _ LP u usc hc => rrAcc_cutR ar H hA hVn hVU F hE hO hT hu hS LP hc)
    (fun hS _ _ LP u usc hc => rrSW_cutSR ar hA hVn F hE hS LP hc) h

/-- **An accepted run of the syscall entry runs on `guard st NcW NcW`** (`guard_acc` at `R = W := NcW`). -/
theorem sl_acc_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) {a : A} {s1 : S} {a1 : A}
    (h : syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1)) :
    syscall.handle_syscall_local (guard st (NcW K Vc vcpuOf) (NcW K Vc vcpuOf)) ar s a n found =
      ok (true, s1, a1) :=
  sl_acc_cutR ar slRdA_ncW hA hVn hVU F hE hO slTabA_ncW (fun _ _ h => h) h

end acc

/-! ## The declines at the cut -/

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {Cs Ω U Sg Ac : Set U64} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- A declining trap arm's words but its receiver's are `R`'s (P2-A64X gen 20). -/
theorem fltDecT_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    FltDecT (L := L) R X (L.curW s) := by
  have E := F.E
  have hX := F.B.rx
  have C := slCom_cutR ar H hA hVn F hO hT LP
  obtain ⟨f0, f8, d0, d8⟩ := F.I.fh hS
  have ecap : obj.Slot.cap st (fhA (L := L) s) X = obj.Slot.cap st (fhA (L := L) s) s :=
    cap_congr (lp_mem ar hA E.hT E.hN E.hcT LP f0.1 d0) (lp_mem ar hA E.hT E.hN E.hcT LP f8.1 d8)
  refine ⟨C.nd, C.dt, C.cd, C.bm, C.tm, C.rh,
    cr_tslot H hVn F.B.rok hX E.hSt.1 (i := layout.tcb.SLOT_FAULT_HANDLER) (by simp [layout.tcb.SLOT_FAULT_HANDLER]),
    fun ptr bb x y g gr hcap => ?_⟩
  have hcap' : obj.Slot.cap st (fhA (L := L) s) s = ok (capability.Cap.Endpoint ptr bb x y g gr) := by
    rw [← ecap]; exact hcap
  have hpH : K.heap ptr = some .ep := by
    have h := F.N.hep hS ⟨ptr, bb, x, y, g, gr, hcap'⟩
    rwa [resPtr_ok hcap'] at h
  exact ⟨cr_ep H hVn hX hpH (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE])
      (by simp [layout.ep.TAIL_STATE]),
    cr_ep H hVn hX hpH (o := layout.ep.HEAD) (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD])⟩

/-- A declining trap arm's words but its receiver's are rule-7/8 free. -/
theorem fltDecT_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    FltDecT (L := L) (NcW K Vc vcpuOf) X (L.curW s) :=
  fltDecT_cutR ar slRdA_ncW hA hVn F hO slTabA_ncW hS LP

/-- A declining trap arm's words are `R`'s (`FltDec` at a read cut `R`, P2-A64X gen 20). -/
theorem fltDec_cutR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    FltDec (L := L) R X (L.curW s) := by
  have E := F.E
  have hX := F.B.rx
  refine FltDec.of (fltDecT_cutR ar (rdCutA_sl hR) hA hVn F hO hT hS LP) ?_
  intro ptr bb x y g gr hcap hst d hd
  have hdd : d = slThr st found.1 s := by
    rw [eq_of_spec_fd (obj.Ep.head.spec' (L := L) X ptr)] at hd
    rw [← ok_inj_ff hd]
    exact slThr_hd_trap ar hA E.hT E.hN E.hcT F.I hS LP hcap
  have hdT := F.N.hthr (slLive_trap ar hA E.hT E.hN E.hcT F.I hS LP hcap hst)
  rw [hdd]
  have tv : ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      R (core.num.U64.wrapping_add (slThr st found.1 s) o) := fun o h1 h2 h3 =>
    cr_hi (rdCutA_sl hR) hVn hX hdT h1 h2 h3
  exact ⟨tv 3360#u64 (by simp) (by simp) (by simp), tv 3520#u64 (by simp) (by simp) (by simp),
    fun _ => ⟨tv 3432#u64 (by simp) (by simp) (by simp), tv 3464#u64 (by simp) (by simp) (by simp),
      tv 3592#u64 (by simp) (by simp) (by simp), tv 3448#u64 (by simp) (by simp) (by simp),
      tv 3664#u64 (by simp) (by simp) (by simp)⟩⟩

/-- A declining trap arm's words are outside the cut (`FltDec` at `NvA`). -/
theorem fltDec_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    FltDec (L := L) (NvA K Vc vcpuOf) X (L.curW s) :=
  fltDec_cutR ar rdCutA_nvA hA hVn F hO slTabA_nvA hS LP

/-- A declining ReplyRecv arm's words but its replied thread's are `R`'s (P2-A64X gen 20). -/
theorem rrDecT_cutR {R : U64 → Prop} (H : SlRdA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    RrDecT (L := L) R X (L.curW s) found.1 found.2 := by
  have E := F.E
  have hX := F.B.rx
  have hc0 := E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have C := slCom_cutR ar H hA hVn F hO hT LP
  obtain ⟨-, -, aT, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  obtain ⟨hzc, -, -, -⟩ := F.Hh.csc hS
  have eS : L.mem X (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    aT _ E.hcT 3464#u64 (by simp) (by simp) (by simp)
  have hrp := F.N.hrp hS
  have hep := F.Hh.ep hS
  have th : ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      R (core.num.U64.wrapping_add (L.curW s) o) := fun o h1 h2 h3 => cr_hi H hVn hX hc0 h1 h2 h3
  exact ⟨C.nd, C.dt, C.cd, C.bm, C.tm, C.rh,
    (by rw [stA_eq]; exact cr_lo H hVn hX hc0 ct0 (o := 3328#u64) (by simp) (by simp) (by simp)),
    th 3464#u64 (by simp) (by simp) (by simp),
    (by rw [eS]; exact cr_scw H hVn hX hzc (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])),
    th 3592#u64 (by simp) (by simp) (by simp),
    cr_reg H hVn hX hc0 ct0 (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO, layout.reg.X1]),
    th 3368#u64 (by simp) (by simp) (by simp), th 3448#u64 (by simp) (by simp) (by simp),
    rr_ntfCutR ar H hA hVn F hS LP,
    cr_rp H hVn hX hrp (o := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB]),
    cr_rp H hVn hX hrp (o := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
    cr_ep H hVn hX hep (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE]) (by simp [layout.ep.TAIL_STATE])⟩

/-- A declining ReplyRecv arm's words but its replied thread's are rule-7/8 free. -/
theorem rrDecT_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    RrDecT (L := L) (NcW K Vc vcpuOf) X (L.curW s) found.1 found.2 :=
  rrDecT_cutR ar slRdA_ncW hA hVn F hE hO slTabA_ncW hS LP

set_option maxHeartbeats 4000000 in
/-- A declining ReplyRecv arm's words are `R`'s (`RrDec` at a read cut `R`, P2-A64X gen 20: the replied thread's `STATE` by
`nv_st`, whatever its binding). -/
theorem rrDec_cutR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    RrDec (L := L) R X (L.curW s) found.1 found.2 := by
  have E := F.E
  have Hh := F.Hh
  have I := F.I
  have hX := F.B.rx
  obtain ⟨-, hcX, -, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  refine RrDec.of (rrDecT_cutR ar (rdCutA_sl hR) hA hVn F hE hO hT hS LP) ?_
  intro u hu hu0
  have h1 := obj.Reply.tcb.blk (st := st) X found.1
  rw [hu, WP.spec_ok, slThr_hd_rr ar hA E.hT E.hN E.hcT I hS LP] at h1
  have lv := slLive_rr (st := st) hS (by rw [← h1]; exact hu0)
  have ht := F.N.hthr lv
  rw [h1]
  have tv : ∀ o : U64, 3336 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      R (core.num.U64.wrapping_add (slThr st found.1 s) o) := fun o h1 h2 h3 =>
    cr_hi (rdCutA_sl hR) hVn hX ht h1 h2 h3
  refine ⟨nr_st hR hVn hX ht, tv 3376#u64 (by simp) (by simp) (by simp), tv 3464#u64 (by simp) (by simp) (by simp),
    tv 3520#u64 (by simp) (by simp) (by simp),
    fun hh => ⟨tv 3432#u64 (by simp) (by simp) (by simp), tv 3592#u64 (by simp) (by simp) (by simp),
      tv 3448#u64 (by simp) (by simp) (by simp), fun usc eu hne => ?_, tv 3664#u64 (by simp) (by simp) (by simp)⟩⟩
  have af := I.af lv
  have hh' : L.mem s (affA (slThr st found.1 s)) = L.cpu s := by
    rw [← lp_mem ar hA E.hT E.hN E.hcT LP af.1.1 af.2, hh, hcX]
  have eU : L.mem X (scA (slThr st found.1 s)) = L.mem s (scA (slThr st found.1 s)) :=
    lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ ht 3464#u64 (by simp) (by simp) (by simp)).2.2
      (not_slDS_tcb hX E.hN E.hT E.hcT E.hSt.1 Hh.ksb Hh.cpu ht (by simp) (by simp) (by simp) (by simp))
  have e1 : usc = L.mem s (scA (slThr st found.1 s)) := by
    rw [tcb_sc_ok] at eu; rw [← ok_inj_ff eu, eU]
  subst e1
  exact rdHead_cutR ar (rdCutA_sl hR) hA hVn F LP (Hh.usc hS lv hh' hne)

set_option maxHeartbeats 4000000 in
/-- A declining ReplyRecv arm's words are outside the cut (`RrDec` at `NvA`: the replied thread's `STATE` by
`nv_st`, whatever its binding). -/
theorem rrDec_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    RrDec (L := L) (NvA K Vc vcpuOf) X (L.curW s) found.1 found.2 :=
  rrDec_cutR ar rdCutA_nvA hA hVn F hE hO slTabA_nvA hS LP

/-- **A declined run of the syscall entry runs on `guard st R ⊤`** (`guard_dec` at a read cut `R`, P2-A64X gen 20). -/
theorem sl_dec_cutR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    {a : A} {r : Bool × S × A} (h : syscall.handle_syscall_local st ar s a n found = ok r) (hn : r.1 ≠ true) :
    syscall.handle_syscall_local (guard st R (fun _ => True)) ar s a n found = ok r := by
  have E := F.E
  have hX := F.B.rx
  have hc0 := E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have H := rdCutA_sl hR
  have hp : PreDec (L := L) R (fun _ => True) s :=
    ⟨fun o h1 _ => cr_node H hVn F.B E.hN h1, trivial, trivial,
      cr_hi H hVn hX hc0 (o := 3456#u64) (by simp) (by simp) (by simp),
      cr_reg H hVn hX hc0 ct0 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP]), trivial,
      cr_reg H hVn hX hc0 ct0 (r := layout.reg.X8) (by simp [layout.reg.X8])⟩
  refine syscall.handle_syscall_local.guard_dec (gS := guard st R (fun _ => True)) hA E.hT E.hN
    E.hcT hp (fun X a1 csc LP hcs => ?_) (fun hS X a1 n' LP hf =>
      fastpath.fault.guard_dec (fltDec_cutR ar hR hA hVn F hO hT hS LP) hf hn)
    (fun hS X a1 LP hf => fastpath.reply_recv_found.guard_dec (rrDec_cutR ar hR hA hVn F hE hO hT hS LP) hf hn) h
  obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have e : csc = L.cscW s := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X)] at hcs
    rw [← ok_inj_ff hcs]; exact ecs
  subst e
  exact rdHead_cutR ar H hA hVn F LP F.Hh.cs

/-- **A declined run of the syscall entry runs on `guard st NvA ⊤`** (`guard_dec` at `R := NvA`). -/
theorem sl_dec_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {a : A} {r : Bool × S × A} (h : syscall.handle_syscall_local st ar s a n found = ok r) (hn : r.1 ≠ true) :
    syscall.handle_syscall_local (guard st (NvA K Vc vcpuOf) (fun _ => True)) ar s a n found = ok r :=
  sl_dec_cutR ar rdCutA_nvA hA hVn F hE hO slTabA_nvA h hn

/-- The read set of a run at an alternative whose decided thread is homed elsewhere (x86_64 `sl_awayV`'s): the
entry's read set outside the cut, and the decided thread's early words once it is live. -/
abbrev SlRA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Locks : S → U64 → Prop) (found : U64 × U64) (s : S)
    (b : U64) : Prop :=
  (SlRS (st := st) K Locks s b ∧ NvA K Vc vcpuOf b) ∨ (SlLive st found.1 s ∧ slTW (slThr st found.1 s) b)

/-- `SlRA` over a read cut `R` (P2-A64X gen 20; `SlRA` is its `NvA` instance). -/
abbrev SlRAR (K : KLayout) (R : U64 → Prop) (Locks : S → U64 → Prop) (found : U64 × U64) (s : S) (b : U64) : Prop :=
  (SlRS (st := st) K Locks s b ∧ R b) ∨ (SlLive st found.1 s ∧ slTW (slThr st found.1 s) b)

set_option maxHeartbeats 4000000 in
/-- **`sl_away` at a read cut `R`** (x86_64 `sl_awayV`; P2-A64X gen 20): the decided thread homed elsewhere, a run at
an alternative is the same run on `guard st (SlRAR R s) ⊤`. -/
theorem sl_awayR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc)
    {s s' : S} {a : A} {r : Bool × S × A}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s))
    (Al : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    (hh : L.mem s (affA (slThr st found.1 s)) ≠ L.cpu s)
    (h : syscall.handle_syscall_local st ar s' a n found = ok r) :
    syscall.handle_syscall_local (guard st (SlRAR (st := st) K R Locks found s) (fun _ => True))
      ar s' a n found = ok r := by
  have H := rdCutA_sl hR
  have E := F.P
  have I := F.I
  have D := F.D
  have hX := F.B.rx
  have hc0 := E.hSt.1
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have hn : r.1 ≠ true := fun e => hh (slThr_acc ar hA E I Al h e)
  have hcur := sl_alt_cur E.preG Al
  have hTr := slTrap_alt E.preG.fl Al hcur
  have hN' : NodePlaced st K.heap.tcbs s' (L.cpu s') := by rw [Al.cpu]; exact NodePlaced.of_ksb Al.ksb E.hN
  have hc' : L.curW s' ∈ K.heap.tcbs := by rw [hcur]; exact E.hcT
  have hp : PreDec (L := L) (SlRAR (st := st) K R Locks found s) (fun _ => True) s' :=
    ⟨fun o h1 h2 => Or.inl (by
        rw [slDS_node Al.ksb Al.cpu]; exact ⟨(E.preG.nd o h1 h2).1, cr_node H hVn F.B E.hN h1⟩),
      trivial, trivial,
      Or.inl (by rw [hcur]; exact ⟨E.preG.fl, cr_hi H hVn hX hc0 (o := 3456#u64) (by simp) (by simp)
        (by simp)⟩),
      Or.inl (by rw [hcur]; exact ⟨E.preG.nx, cr_reg H hVn hX hc0 ct0 (r := layout.reg.NEXT_IP)
        (by simp [layout.reg.NEXT_IP])⟩), trivial,
      Or.inl (by rw [hcur]; exact ⟨E.preG.x8, cr_reg H hVn hX hc0 ct0 (r := layout.reg.X8)
        (by simp [layout.reg.X8])⟩)⟩
  have hct : SlRS (st := st) K Locks s (ctA (L := L) s) :=
    (E.preG.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
  have hcn : SlRS (st := st) K Locks s (cnA (L := L) s) :=
    (E.preG.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1
  have PA : ∀ X' a1', LocalPre (st := st) ar s' a (X', a1') → ∃ X, LocalPre (st := st) ar s a (X, a1') ∧
      (∀ b, SlRS (st := st) K Locks s b → L.mem X' b = L.mem X b) ∧ L.ksb X' = L.ksb X ∧ L.cpu X' = L.cpu X := by
    intro X' a1' LP'
    obtain ⟨X, LP, hag⟩ := lp_alt ar hA (fun b hb => hb.1) E.hT E.hN E.hcT Al.ksb Al.cpu hcur Al.read
      E.preG.nx hct hcn LP'
    obtain ⟨hkX, hcX, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
    obtain ⟨hkX', hcX', -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT hN' hc' LP'
    exact ⟨X, LP, hag, by rw [hkX', hkX, Al.ksb], by rw [hcX', hcX, Al.cpu]⟩
  have hrest : SlLive st found.1 s → ∀ X X' a1', LocalPre (st := st) ar s a (X, a1') →
      (∀ b, SlRS (st := st) K Locks s b → L.mem X' b = L.mem X b) → L.cpu X' = L.cpu X →
      L.mem X' (affA (slThr st found.1 s)) ≠ L.cpu X' := by
    intro lv X X' a1' LP hag hcX e
    have af := I.af lv
    apply hh
    obtain ⟨-, hcX0, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
    rw [← lp_mem ar hA E.hT E.hN E.hcT LP af.1.1 af.2, ← hag _ af.1, e, hcX, hcX0]
  have nAf : SlLive st found.1 s → R (affA (slThr st found.1 s)) := fun lv =>
    cr_hi H hVn hX (F.N.hthr lv) (o := 3520#u64) (by simp) (by simp) (by simp)
  refine syscall.handle_syscall_local.guard_dec
    (gS := guard st (SlRAR (st := st) K R Locks found s) (fun _ => True)) hA E.hT hN' hc' hp ?_ ?_ ?_ h
  · intro X' a1' csc LP' ecsc
    obtain ⟨X, LP, hag, hk, hc⟩ := PA X' a1' LP'
    obtain ⟨hkX, hcX, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
    have rcs : SlRS (st := st) K Locks s (L.nodeA X layout.node.CUR_SC) := by
      unfold LawfulStore.nodeA; rw [hcX, nodeAt_of_ksb hkX]
      exact (E.preG.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1
    have en : L.nodeA X' layout.node.CUR_SC = L.nodeA X layout.node.CUR_SC := by
      unfold LawfulStore.nodeA; exact slDS_node hk hc
    have ecsc' : sched.cur_sc st X = ok csc := by
      rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X')] at ecsc
      rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X), ← hag _ rcs, ← en]
      exact ecsc
    have h1 := E.hhd a X a1' csc LP ecsc'
    have e : csc = L.cscW s := by
      rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X)] at ecsc'
      rw [← ok_inj_ff ecsc']; exact ecs
    subst e
    exact RdHead.mono (fun b hb => Or.inl hb) (RdHead.congr (fun b hb => hag b hb.1)
      (RdHead.meet h1 (rdHead_cutR ar H hA hVn F LP F.Hh.cs)))
  · intro hS' X' a1' n' LP' hf
    have hS := hTr.1 hS'
    obtain ⟨X, LP, hag, hk, hc⟩ := PA X' a1' LP'
    have DT := FltDecT.congr hk hc (fun b hb => hag b hb.1) (FltDecT.meet (D.fT hS a X a1' LP)
      (fltDecT_cutR ar H hA hVn F hO hT hS LP))
    rw [hcur] at hf ⊢
    refine fastpath.fault.guard_dec
      (gS := guard st (SlRAR (st := st) K R Locks found s) (fun _ => True))
      (FltDec.of (FltDecT.mono (fun b hb => Or.inl hb) DT) ?_) hf hn
    intro ptr bb x y g gr hcp hst' d hd
    have hc0' : obj.Slot.cap st (fhA (L := L) s) X = ok (capability.Cap.Endpoint ptr bb x y g gr) :=
      (cap_congr (hag _ DT.fh.1.1) (hag _ DT.fh.2.1)).symm.trans hcp
    have hst : obj.Ep.state st ptr X = ok obj.EP_RECV :=
      (ep_state_congr (hag _ (DT.ep ptr bb x y g gr hcp).1.1)).symm.trans hst'
    have lv := slLive_trap ar hA E.hT E.hN E.hcT I hS LP hc0' hst
    have af := I.af lv
    have aA : Aligned (affA (slThr st found.1 s)) := af.1.1
    have e1 := slThr_hd_trap ar hA E.hT E.hN E.hcT I hS LP hc0'
    rw [eq_of_spec_fd (obj.Ep.head.spec' (st := st) X' ptr), hag _ (DT.ep ptr bb x y g gr hcp).2.1, e1] at hd
    rw [← ok_inj_ff hd]
    exact ⟨Or.inr ⟨lv, by unfold replyA; exact tw_al aA (by simp), Or.inl rfl⟩, Or.inl ⟨af.1, nAf lv⟩,
      fun e => absurd e (hrest lv X X' a1' LP hag hc)⟩
  · intro hS' X' a1' LP' hf
    have hS : ¬ SlTrap st s := fun h' => hS' (hTr.2 h')
    obtain ⟨X, LP, hag, hk, hc⟩ := PA X' a1' LP'
    have DT := RrDecT.congr hk hc (fun b hb => hag b hb.1) (RrDecT.meet (D.rT hS a X a1' LP)
      (rrDecT_cutR ar H hA hVn F hE hO hT hS LP))
    rw [hcur] at hf ⊢
    refine fastpath.reply_recv_found.guard_dec
      (gS := guard st (SlRAR (st := st) K R Locks found s) (fun _ => True))
      (RrDec.of (RrDecT.mono (fun b hb => Or.inl hb) DT) ?_) hf hn
    intro u hu hu0
    have h1 := obj.Reply.tcb.blk (st := st) X' found.1
    rw [hu, WP.spec_ok, hag _ DT.rRt.1, slThr_hd_rr ar hA E.hT E.hN E.hcT I hS LP] at h1
    have lv := slLive_rr (st := st) hS (by rw [← h1]; exact hu0)
    have af := I.af lv
    have aA : Aligned (affA (slThr st found.1 s)) := af.1.1
    rw [h1]
    exact ⟨Or.inr ⟨lv, by rw [stA_eq]; exact tw_al aA (by simp), Or.inr (Or.inl rfl)⟩,
      Or.inr ⟨lv, tw_al aA (by simp), Or.inr (Or.inr (Or.inl rfl))⟩,
      Or.inr ⟨lv, by unfold scA; exact tw_al aA (by simp), Or.inr (Or.inr (Or.inr rfl))⟩, Or.inl ⟨af.1, nAf lv⟩,
      fun e => absurd e (hrest lv X X' a1' LP hag hc)⟩

/-- **`sl_away` at the cut** (x86_64 `sl_awayV`): the decided thread homed elsewhere, a run at an alternative is the
same run on `guard st (SlRA s) ⊤`. -/
theorem sl_awayA (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s s' : S} {a : A} {r : Bool × S × A}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (Al : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    (hh : L.mem s (affA (slThr st found.1 s)) ≠ L.cpu s)
    (h : syscall.handle_syscall_local st ar s' a n found = ok r) :
    syscall.handle_syscall_local (guard st (SlRA (st := st) K Vc vcpuOf Locks found s) (fun _ => True))
      ar s' a n found = ok r :=
  sl_awayR ar rdCutA_nvA hA hVn F hE hO slTabA_nvA Al hh h

end dec

/-! ## The path at the cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- The entry facts `SlOF` at a `Pre` state of `sl_localPathG2` (`slOF_of`, the sets by `SlSets`). -/
theorem sl_ofP (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) {s : S} (hP : P s) :
    SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hSe
  subst e0; subst e1; subst e2; subst e3; subst e4; subst e5
  exact slOF_of ar hSt hA hK hX hUu a0 (hPE s hP) (hEj s hP) (hHj s hP) (hAk s hP) (hNk s hP)

theorem sl_hp (mm : machine.Store S) (x : S) (a : A) :
    syscall.handle_syscall_local mm ar x a n found = interp mm ar (R.syscall.handle_syscall_local n found) x a :=
  congrFun (congrFun (sl_isProg S n found A ar mm) x) a

/-- **An accepted run on the cut sets** (`sl_acc` met with `sl_acc_cut`). -/
theorem sl_accG (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hVU : VcU K Vc) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) {a : A} {s1 : S} {a1 : A}
    (h : syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1)) :
    syscall.handle_syscall_local (guard st (fun x => SlRS (st := st) K Locks s x ∧ NvA K Vc vcpuOf x)
      (fun x => SlWS (st := st) K Locks s x ∧ NcW K Vc vcpuOf x)) ar s a n found = ok (true, s1, a1) := by
  have g1 := sl_acc ar hA F.P h
  have g2 := sl_acc_cut ar hA hVn hVU F hE hO h
  rw [sl_hp] at g1 g2 ⊢
  exact interp_guard_meet _ (sl_noZero n found) s a _ g1
    (interp_mono (R' := NvA K Vc vcpuOf) (fun q hq => nvA_of_ncW hq) (fun _ hq => hq) _ (sl_noZero n found) s a _ g2)

set_option maxHeartbeats 4000000 in
/-- **A run at an alternative of a declining entry reads no word outside a read cut `R`** (module docstring; P2-A64X gen 20). -/
theorem sl_decR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)
    (hVn : VcNone K Vc) {s s' : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : SlTabA K Vc vcpuOf R (L.mem s)) {a : A}
    {r r' : Bool × S × A} (h : syscall.handle_syscall_local st ar s a n found = ok r) (hn : r.1 ≠ true)
    (Al : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    (h' : syscall.handle_syscall_local st ar s' a n found = ok r') :
    syscall.handle_syscall_local (guard st R (fun _ => True)) ar s' a n found = ok r' := by
  have hz := sl_noZero n found
  by_cases hh : L.mem s (affA (slThr st found.1 s)) = L.cpu s
  · obtain ⟨b, s1, a1⟩ := r
    have g1 := sl_home ar hA F.P F.I F.D h hn hh
    have g2 := sl_dec_cutR ar hR hA hVn F hE hO hT h hn
    rw [sl_hp] at g1 g2
    have g := interp_guard_meet _ hz s a _ g1 g2
    obtain ⟨s1', hg'⟩ := interp_agree hm (fun w hw => hw.1.1) (fun w hw => (SlDS.ws F.P.preG hw.1).1) _ hz s s' a b
      s1 a1 Al.ksb Al.cpu Al.masks (fun w hw => Al.read w hw.1) g
    have h2 := interp_to (st := st) (st' := st) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      rfl rfl rfl _ hz s' a _ hg'
    rw [sl_hp] at h' ⊢
    rw [h2] at h'
    rw [← h']
    exact interp_mono (fun _ hq => hq.2) (fun _ _ => trivial) _ hz s' a _ hg'
  · have g := sl_awayR ar hR hA hVn F hE hO hT Al hh h'
    rw [sl_hp] at g ⊢
    exact interp_mono (fun q hq => hq.elim (fun h1 => h1.2) (fun h2 => nr_slTW hR hVn F.B.rx (F.N.hthr h2.1) h2.2))
      (fun _ _ => trivial) _ hz s' a _ g

/-- **A run at an alternative of a declining entry reads no cut word** (module docstring). -/
theorem sl_decG (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (hVn : VcNone K Vc) {s s' : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) {a : A}
    {r r' : Bool × S × A} (h : syscall.handle_syscall_local st ar s a n found = ok r) (hn : r.1 ≠ true)
    (Al : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    (h' : syscall.handle_syscall_local st ar s' a n found = ok r') :
    syscall.handle_syscall_local (guard st (NvA K Vc vcpuOf) (fun _ => True)) ar s' a n found = ok r' :=
  sl_decR ar rdCutA_nvA hA hm hVn F hE hO slTabA_nvA h hn Al h'

/-- **`AvoidW7` for the syscall_local path** (module docstring). Premises: `VcNone` [J], `VcU` [J], the path's own;
at each entry `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut` [J]. No [W]. -/
theorem sl_avoidW7 (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hX : RegionOKX K) (hU : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) (hVn : VcNone K Vc) (hVU : VcU K Vc) :
    AvoidW7 K Vc vcpuOf (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk) where
  acc := fun s a r hP hQ hO h hr => by
    obtain ⟨b, s1, a1⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1) at h
    change syscall.handle_syscall_local (guard st (rs7 Vc (rsW K vcpuOf (SlRS (st := st) K Locks s)))
      (wsW K Vc vcpuOf (SlWS (st := st) K Locks s))) ar s a n found = ok (true, s1, a1)
    rw [E2EVA.rs7_rsW_eq]
    exact sl_accG ar hA hVn hVU (sl_ofP ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk hP) hQ hO h
  ds := fun s x hP hQ hx => by
    have F := sl_ofP ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk hP
    have hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s) := hQ
    rcases (hx : SlDS (L := L) s x) with rfl | rfl | rfl
    · exact cw_reg hVn hX F.E.hSt.1 hQ'.ctub (by simp [layout.reg.FAULT_IP])
    · exact cw_node hVn F.B F.E.hN (by simp [layout.node.CUR_TIME])
    · exact cw_node hVn F.B F.E.hN (by simp [layout.node.CONSUMED])

/-- **`AvDecA` for the syscall_local path** (module docstring). Premises: `VcNone` [J], the path's own; at each
entry `VcEnt.ctub` [P] and `VcOut` [J]. No [W]. -/
theorem sl_avDecA (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hX : RegionOKX K) (hU : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) (hVn : VcNone K Vc) :
    AvDecA K Vc vcpuOf (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk) := by
  intro s a r hP hQ hO h hr s' r' hAlt h'
  change syscall.handle_syscall_local st ar s a n found = ok r at h
  change syscall.handle_syscall_local st ar s' a n found = ok r' at h'
  change syscall.handle_syscall_local (guard st (fun b => ¬ VDataA K Vc vcpuOf b) (fun _ => True)) ar s' a n found
    = ok r'
  have hAlt' : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
  have hr' : r.1 ≠ true := hr
  exact sl_decG ar hA hm hVn (sl_ofP ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk hP) hQ hO h hr' hAlt' h'

/-- **The syscall_local path's stage-2 premises** (beside `sl_localPathG2`'s own). -/
structure SlPremVA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Pre : S → Prop) : Prop where
  /-- [J] P2-A64V's `RegionOKV.none`. -/
  vn : VcNone K Vc
  /-- [J] no user word is a VCPU word (the Architect's ruling of 00:25Z). -/
  vu : VcU K Vc
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes. -/
  vqU : E2EVA.VcUF st K Vc vcpuOf Pre

/-- **What `cutLiftVA` takes of the syscall_local path** (`CutOK`: no [W]). -/
theorem sl_cutOK (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hX : RegionOKX K) (hU : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) (Pm : SlPremVA (st := st) K Vc vcpuOf P) :
    E2EVA.CutOK K Vc vcpuOf (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk) where
  av := sl_avoidW7 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm.vn Pm.vu
  dec := sl_avDecA ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm.vn
  prog := IsProg.on (sl_isProg S n found) _ _ _
  vqU := fun s b v hp hq hb ha => Pm.vqU s b v hp hq.1 hq.2 hb ha

/-- **The syscall_local path fed to `cutLiftVA`**: a local path for every map of `OwnVSpec`'s shape. -/
def sl_cutV {ow : (U64 → U64) → U64 → Owner U64 U64} (hS : OwnVSpec K Vc vcpuOf ow)
    (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hX : RegionOKX K) (hU : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) (Pm : SlPremVA (st := st) K Vc vcpuOf P) :
    E2E.LocalPath ow (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  E2EVA.LocalPath.cutLiftVA hS hK hU Pm.vn (fun _ hx => ko_vdataA hK Pm.vn hx m0) _
    (sl_cutOK ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm).av
    (sl_cutOK ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm).dec
    (sl_cutOK ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm).prog
    (sl_cutOK ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm).vqU

end path

end
end Fl4ProofsA64.P2.AvoidWA
