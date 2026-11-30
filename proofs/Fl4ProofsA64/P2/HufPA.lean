/-
# P2 (AArch64 integration, P2-A64X gen 26): user writes at the PageMap / Delete-with-PTE entries (`huf` groundwork)

The Architect's ruling of 11:50Z: discharge A64I's integration [J] `huf` (`PmHufG`, `DelPteHufA`) of the two PTE
slots, given the shared [P] `LkKernelReadsA` (`rd`) and the [P] `cs` (the index's cores below 128, AArch64
`MAX_CPUS`; x86_64's `PmPremX.cs`). This module is the groundwork, ported from x86_64 without P3 (x86_64's
`P2/SlJUB4.lean` `BXI.shrinkU` / `growU`, `P2/InvHuf.lean` / `P2/InvPD.lean` and VX9's bundle-free copies
`P2/E2EPVX9.lean`, `P2/E2EPVX5.lean` `ioPre_wrL`, `P2/E2EPAD2D.lean` `pmEx_wrX` / `pmRoot_wrX` / `pm_pdwGX`). The
user-word facts x86_64 reads off P3 (`UserLayX`) come here from the epoch (`P2/E2EPTopA.lean`, `EpochA.userLay`):

* **`UserLayA K`**: a user word of `K` is a P1 `UsrW` word over the canonical sets with every core below 128 (P1's
  `VcTy.usr` at the epoch's typing state, the nodes of cores `< 128` lie in the kernel-state block, `UbA.ksU`), is
  off the notifications' 64 bytes, is an `omega` word off the kernel-state block, and `K.ncores ≤ 128`.
* **`BXI.shrinkUA`** / **`BXI.growUA`** (x86_64 `shrinkU` / `growU`, the kernel-state bound 223488) and
  **`bxi_wrUA`**: `BXI` at the index's arbitrary `Ω` / `Sg` across a user write (shrink both by the written word,
  P1's `BXI.userWr` there, grow back); the index's cores by [P] `cs`.
* **`ioPre_wrUA`**, **`ioQ_wrUA`**: `IoPre` / `IoQ` across the write (`ioPre_wrL`'s shape: node, TCB and SC words
  are no `UsrW` word, slot words are region `.slot`).
* the frame lemmas `IoPre.cap_wrUA`, `tcbReg_wrUA`, `msgInfo_wrUA`, `planRead_wrUA`, `planReadCap_wrUA`, `lts_wrUA`,
  `invLk_wrUA`; **`planDel_wrUA`** / **`planMap_wrUA`** (`plan_with`'s `CNodeDelete` / `ARMPageMap` arms answer alike);
  `pmEx_wrUA`, `pmRoot_wrUA`; **`walk_wrUA`** (the walk reads only `VsW` words: `pm_walkTrQ`, `del_walkTrQ`);
  `invPlanD_mapUA`, `invPlanD_delUA`; `ownP_wrUA`; **`kd_of_kernelReadsU`** (the locks from [P] `rd`).

No named premise of its own (`cs` and `rd` are hypotheses, ruled 11:50Z). No existing statement changes.
-/
import Fl4ProofsA64.P2.InvPmLPG8
import Fl4ProofsA64.P2.InvDelPteLPA
import Fl4ProofsA64.P2.KernDetA
import Fl4ProofsA64.P2.S1bUserWr
import Fl4ProofsA64.P2.InvCMEnt
import Fl4ProofsA64.P2.InvP3A
import Fl4ProofsA64.P2.InvPmRoot
import Fl4ProofsA64.P2.InvPmWalkA
import Fl4ProofsA64.P2.InvDelPteGA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW fld oAFFINITY)
open Fl4ProofsA64.P2.S1b (usr_tcb usr_node KernDetA LkReadsA LkKernelReadsA kernelDetA_of_reads)

noncomputable section

/-! ## `BXI` over smaller word sets and back (x86_64 `P2/SlJUB4.lean`) -/

section bxi
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- **`BXI` at `Ω \ U`, `Sg \ U`** (x86_64 `BXI.shrinkU`): the words `BXI` names as `Ω` / `Sg` words are no `U`
words. -/
theorem BXI.shrinkUA {U : Set U64} {s : S} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hrp : ∀ r ∈ Rp, ∀ b : U64, r.val ≤ b.val → b.val < r.val + 32 → b ∉ U)
    (hsc : ∀ c ∈ Scs, ∀ b, InSC c (Z c) b → b ∉ U)
    (hsch : ∀ c ∈ Scs, ∀ o : U64, o.val < 128 → o.val % 8 = 0 → core.num.U64.wrapping_add c o ∉ U)
    (hnt : ∀ n ∈ Nt, ∀ o : U64, o.val < 64 → o.val % 8 = 0 → core.num.U64.wrapping_add n o ∉ U)
    (hks : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 → core.num.U64.wrapping_add (L.ksb s) o ∉ U) :
    BXI st T Cs {a | a ∈ Ω ∧ a ∉ U} H {a | a ∈ Sg ∧ a ∉ U} Rp Scs Nt Z Ac s := by
  obtain ⟨⟨Q, R, hSQ⟩, hB, ⟨hO, hR, hX⟩, hSgK, hS⟩ := h
  obtain ⟨E, EQ, w1, w2, w3, w4, w5, w6⟩ := hSQ.eps
  have hSgU : ∀ b ∈ Sg, b ∉ U → b ∈ ({a | a ∈ Sg ∧ a ∉ U} : Set U64) := fun b hb hu => ⟨hb, hu⟩
  have w3' : ∀ e ∈ E, ∀ a ∈ ({a | a ∈ Ω ∧ a ∉ U} : Set U64), a.val + 8 ≤ e.val ∨ e.val + 16 ≤ a.val :=
    fun e he a ha => w3 e he a ha.1
  have hom : ∀ a ∈ ({a | a ∈ Ω ∧ a ∉ U} : Set U64), OutsideObjs st T Cs s a := fun a ha => hSQ.omega a ha.1
  refine ⟨⟨Q, R, { hSQ with eps := ⟨E, EQ, w1, w2, w3', w4, w5, w6⟩, omega := hom }⟩, hB,
    ⟨{ hO with
      rpW := fun r hr b ha h1 h2 => hSgU _ (hO.rpW r hr b ha h1 h2) (hrp r hr b h1 h2)
      scW := fun c hc b ha hin => ⟨hO.scW c hc b ha hin, hsc c hc b hin⟩
      fixW := fun c hc => ⟨hSgU _ (hO.fixW c hc).1 (hsch c hc _ (by simp [layout.sc.TCB]) (by simp [layout.sc.TCB])),
        hSgU _ (hO.fixW c hc).2 (hsch c hc _ (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE]))⟩
      repW := fun c hc => hSgU _ (hO.repW c hc) (hsch c hc _ (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY]))
      ntW := fun n hn => hSgU _ (hO.ntW n hn) (hnt n hn _ (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC]))
      ntB := fun n hn => ⟨hSgU _ (hO.ntB n hn).1 (hnt n hn _ (by simp [layout.ntfn.BADGE]) (by simp [layout.ntfn.BADGE])),
        hSgU _ (hO.ntB n hn).2 (hnt n hn _ (by simp [layout.ntfn.BOUND_TCB]) (by simp [layout.ntfn.BOUND_TCB]))⟩
      snW := fun c hc => hSgU _ (hO.snW c hc) (hsch c hc _ (by simp [layout.sc.NTFN]) (by simp [layout.sc.NTFN]))
      syW := fun c hc => hSgU _ (hO.syW c hc)
        (hsch c hc _ (by simp [layout.sc.YIELD_FROM]) (by simp [layout.sc.YIELD_FROM]))
      mxW := fun c hc => hSgU _ (hO.mxW c hc)
        (hsch c hc _ (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])) }, hR, hX⟩,
    ⟨fun b hb => ⟨hSgK.sub b hb.1, hb.2⟩, fun b hb => hSgK.ks b hb.1,
      fun o h1 h2 => ⟨hSgK.ksΩ o h1 h2, hks o h1 h2⟩⟩,
    { hS with
      sub := fun b hb => ⟨hS.sub b hb.1, hb.2⟩
      ks := fun b hb => hS.ks b hb.1
      ksΩ := fun o h1 h2 => ⟨hS.ksΩ o h1 h2, hks o h1 h2⟩
      all := fun c hc => ⟨(hS.all c hc).1,
        hSgU _ (hS.all c hc).2.1 (hsch c hc _ (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])),
        fun b ha hin => hSgU _ ((hS.all c hc).2.2 b ha hin) (hsc c hc b hin)⟩
      spSg := fun c hc => hSgU _ (hS.spSg c hc)
        (hsch c hc _ (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC]))
      repSg := fun c hc => hSgU _ (hS.repSg c hc)
        (hsch c hc _ (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])) }⟩

/-- **`BXI` back at `Ω`, `Sg`** (x86_64 `BXI.growU`): its placement facts from `BXI` at a state with the same kernel
base, everything else from `BXI` at any other sets. -/
theorem BXI.growUA {Ω' Sg' : Set U64} {s s' : S} (h0 : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hk : L.ksb s' = L.ksb s) (h : BXI st T Cs Ω' H Sg' Rp Scs Nt Z Ac s') :
    BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' := by
  obtain ⟨⟨Q0, R0, hSQ0⟩, -, ⟨hO0, -, -⟩, hSg0, hS0⟩ := h0
  obtain ⟨E0, EQ0, -, -, v3, -, -, v6⟩ := hSQ0.eps
  obtain ⟨⟨Q, R, hSQ⟩, hB, ⟨-, hR, hX⟩, -, hS⟩ := h
  obtain ⟨E, EQ, w1, w2, -, w4, w5, w6⟩ := hSQ.eps
  have w3' : ∀ e ∈ E, ∀ a ∈ Ω, a.val + 8 ≤ e.val ∨ e.val + 16 ≤ a.val :=
    fun e he a ha => v3 e ((v6.2.2.1 e).2 ((w6.2.2.1 e).1 he)) a ha
  have hom : ∀ a ∈ Ω, OutsideObjs st T Cs s' a := fun a ha => (hSQ0.omega a ha).ksb hk
  refine ⟨⟨Q, R, { hSQ with eps := ⟨E, EQ, w1, w2, w3', w4, w5, w6⟩, omega := hom }⟩, hB,
    ⟨{ hO0 with }, hR, hX⟩,
    ⟨hSg0.sub, by rw [hk]; exact hSg0.ks, by rw [hk]; exact hSg0.ksΩ⟩,
    { hS with
      sub := hS0.sub
      ks := by rw [hk]; exact hS0.ks
      ksΩ := by rw [hk]; exact hS0.ksΩ
      all := fun c hc => ⟨(hS.all c hc).1, (hS0.all c hc).2⟩
      spSg := hS0.spSg
      repSg := hS0.repSg }⟩

end bxi

/-! ## The user-word layout facts and `BXI` across a user write -/

section lay
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The user-word layout facts** (module docstring; x86_64's `UserLayX`, here from the epoch, `EpochA.userLay`). -/
structure UserLayA (K : KLayout) : Prop where
  /-- A user word is a P1 `UsrW` word over the canonical sets, every core below 128 (`VcTy.usr`, `UbA.ksU`). -/
  usr : ∀ b ∈ K.user, ∀ X : S, L.ksb X = K.ksb →
    UsrW st K.heap.tcbs {c : U64 | c.val < 128} K.heap K.heap.frame K.heap.scs K.heap.scBits X b
  /-- A user word is off the notifications' 64 bytes (`UbA.nt`). -/
  nt : ∀ b ∈ K.user, ∀ p, K.heap p = some .ntfn → ¬ (p.val ≤ b.val ∧ b.val < p.val + 64)
  /-- A user word is a word of P1's object memory (`UbA.ub`). -/
  om : ∀ b ∈ K.user, b ∈ K.heap.omega
  /-- A user word is off the kernel-state block (`UbA.ksU`). -/
  ksU : ∀ b ∈ K.user, b.val < K.ksb.val ∨ K.ksb.val + 788736 ≤ b.val
  /-- At most 128 cores. -/
  nc : K.ncores ≤ 128

variable {K : KLayout} {Cs Ω Sg Ac : Set U64}

/-- **`BXI` at the index's sets across a user write** (module docstring): shrink `Ω` / `Sg` by the written word
(`BXI.shrinkUA`: reply, SC, notification and kernel-state words are no user word), P1's `BXI.userWr` there (the
index's cores below 128, [P] `cs`), grow back (`BXI.growUA`). -/
theorem bxi_wrUA (U : UserLayA st K) (hcs : ∀ c ∈ Cs, c.val < 128) {s : S}
    (h : BXI st K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hk : L.ksb s = K.ksb) {b : U64} (hb : b ∈ K.user) (v : U64) :
    BXI st K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac (L.wr s b v) := by
  have u := U.usr b hb s hk
  have hba : Aligned b := u.out.1
  have hO := h.2.2.1.1
  have h1 := BXI.shrinkUA (U := {b}) h
    (fun r hr b' h1 h2 e => by
      rw [Set.mem_singleton_iff] at e
      rw [e] at h1 h2
      exact u.sg ⟨hba, r, .reply, hr, Or.inl rfl, h1, by show b.val < r.val + 32; omega⟩)
    (fun c hc b' hin e => by
      rw [Set.mem_singleton_iff] at e
      rw [e] at hin
      exact u.sc c hc hin)
    (fun c hc o h1 h2 e => by
      rw [Set.mem_singleton_iff] at e
      obtain ⟨hP, hz⟩ := hO.sc c hc
      obtain ⟨-, h128, -⟩ := sc_lo hP hz
      have hv := sc_word_val hP hz h1
      exact u.sc c hc ⟨by rw [← e, hv]; omega, by rw [← e, hv]; omega⟩)
    (fun n hn o h1 h2 e => by
      rw [Set.mem_singleton_iff] at e
      have hp := hO.ntP n hn
      have hv : (core.num.U64.wrapping_add n o).val = n.val + o.val := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      exact U.nt b hb n hn ⟨by rw [← e, hv]; omega, by rw [← e, hv]; omega⟩)
    (fun o h1 h2 e => u.ks o h1 h2 (Set.mem_singleton_iff.mp e))
  have hU' : UsrW st K.heap.tcbs Cs K.heap {a | a ∈ Sg ∧ a ∉ ({b} : Set U64)} K.heap.scs K.heap.scBits s b :=
    ⟨⟨hba, u.out.2.1, fun c hc => u.out.2.2 c (hcs c hc)⟩, u.eps, fun hm => hm.2 rfl, u.ks, u.sc⟩
  exact BXI.growUA h (L.ksb_wr _ _ _) (BXI.userWr h1 hU' v)

end lay

/-! ## Frame lemmas at an `IoPre` state (x86_64 `P2/InvHuf.lean`, `P2/InvPD.lean`, VX9) -/

section wr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {s : S} {b : U64}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- A capability slot's word is no user word (x86_64 `IoPre.slotW_nu`). -/
theorem IoPre.slotW_nuUA (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {sl w : U64} (hsl : sl ∈ K.slots)
    (hw : InW sl 32 w) : w ∉ K.user :=
  P.region_kernel (Or.inl (by rw [P.lay.slotw sl hsl w hw]; simp))

/-- A capability slot's cap is kept by an aligned user write (x86_64 `IoPre.cap_userWr`). -/
theorem IoPre.cap_wrUA (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hb : b ∈ K.user) (hba : Aligned b)
    (v : U64) {sl : U64} (hsl : sl ∈ K.slots) : obj.Slot.cap st sl (L.wr s b v) = obj.Slot.cap st sl s := by
  have h8 := P.lay.slot8 sl hsl
  have hf := P.lay.slotf sl hsl
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have n0 := P.slotW_nuUA hsl (w := sl) ⟨le_refl _, by omega⟩
  have n8 := P.slotW_nuUA hsl (w := core.num.U64.wrapping_add sl 8#u64) ⟨by omega, by omega⟩
  exact cap_wr sl hba ⟨h8, fun e => n0 (e ▸ hb)⟩ ⟨by unfold Aligned; omega, fun e => n8 (e ▸ hb)⟩

/-- The current thread's register word is kept by a user write (x86_64 `tcbReg_wrP`). -/
theorem tcbReg_wrUA (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64)
    {r : U64} (hr : r.val < 384) :
    L.mem (L.wr s b v) (regA (L.curW s) r) = L.mem s (regA (L.curW s) r) := by
  have h := (P.reg (Locks := fun _ _ => True) hr).1
  exact mem_wr_ne' hba h.1 (fun e => h.2.1 (e ▸ hb))

/-- The current thread's message info is kept by a user write (x86_64 `msgInfo_wrP`). -/
theorem msgInfo_wrUA (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64) :
    msg.msg_info st (L.wr s b v) (L.curW s) = msg.msg_info st s (L.curW s) := by
  unfold msg.msg_info
  rw [reg_ok, reg_ok, tcbReg_wrUA P hb hba v (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO])]

/-- `Plan.read` of a non-user aligned word answers alike after a user write (x86_64 `planRead_userWr`). -/
theorem planRead_wrUA (hb : b ∈ K.user) (hba : Aligned b) (v : U64) {a : U64} (ha : Aligned a)
    (hau : a ∉ K.user) (q : localinv.Plan) :
    localinv.Plan.read st q (L.wr s b v) a = localinv.Plan.read st q s a := by
  unfold localinv.Plan.read
  by_cases h : q.nseen >= localinv.MAX_LOCKS
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, L.read_eq, L.read_eq, mem_wr_ne' hba ha (fun e => hau (e ▸ hb))]

/-- `Plan.read_cap` of a capability slot answers alike after a user write (x86_64 `planReadCap_userWr`). -/
theorem planReadCap_wrUA (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hb : b ∈ K.user) (hba : Aligned b)
    (v : U64) {sl : U64} (hsl : sl ∈ K.slots) (q : localinv.Plan) :
    localinv.Plan.read_cap st q (L.wr s b v) sl = localinv.Plan.read_cap st q s sl := by
  have h8 := P.lay.slot8 sl hsl
  have hf := P.lay.slotf sl hsl
  have e0 : core.num.U64.wrapping_add sl layout.cte.CAP0 = sl := by
    apply UScalar.eq_of_val_eq
    simp [core.num.U64.wrapping_add_val_eq, layout.cte.CAP0, U64.size_def, U64.numBits]
  have hv : (core.num.U64.wrapping_add sl layout.cte.CAP1).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, layout.cte.CAP1, U64.size_def, U64.numBits]; omega
  unfold localinv.Plan.read_cap
  simp only [lift, bind_ok]
  rw [e0, planRead_wrUA hb hba v h8 (P.slotW_nuUA hsl ⟨le_refl _, by omega⟩)]
  refine bind_guard_congr rfl (fun ⟨w0, q1⟩ _ => ?_)
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [planRead_wrUA hb hba v (by unfold Aligned; omega) (P.slotW_nuUA hsl ⟨by omega, by omega⟩)]

/-- The target lookup from a CNode cap of a closed walk set answers as at `s` after a user write (x86_64
`lts_userWr`). -/
theorem lts_wrUA (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64)
    {C : U64 → U64 → Prop}
    (hCs : ∀ p r m y, C p r → cspace.mask r = ok m → cnSlot p (y &&& m) ∈ K.slots)
    (hcl : WalkCl (st := st) s C) {cp cr cg cgb cptr depth : U64} (hc : C cp cr)
    {r : core.result.Result obj.Slot error.Exc}
    (h : cspace.lookup_target_slot st s (.CNode cp cr cg cgb) cptr depth = ok r) :
    cspace.lookup_target_slot st (L.wr s b v) (.CNode cp cr cg cgb) cptr depth = ok r := by
  unfold cspace.lookup_target_slot cspace.lookup_slot_for_cnode_op at h ⊢
  simp only [bind_ok, ↓reduceIte] at h ⊢
  by_cases d1 : depth < 1#u64
  · rw [if_pos d1] at h ⊢; exact h
  rw [if_neg d1] at h ⊢
  by_cases d2 : depth > cspace.WORD_BITS
  · rw [if_pos d2] at h ⊢; exact h
  rw [if_neg d2] at h ⊢
  obtain ⟨res, eres, hl⟩ := bind_eq_ok h
  unfold cspace.resolve_address_bits at eres ⊢
  rw [rab_loop_congr2 st C (fun p r hp m hm y => P.cap_wrUA hb hba v (hCs p r m y hp hm)) hcl 66 _ depth 65#u64
    res (by simp) (fun p r gs g e => by cases e; exact hc) eres]
  simp only [bind_ok]
  exact hl

end wr

section wrK
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {s : S} {b : U64} {Cs Ω Sg Ac : Set U64}

/-- The current thread and SC are kept by a user write at an `IoPre` state (`S1b.cur_wrU` with `UserLayA`). -/
theorem cur_wrUA (U : UserLayA st K)
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hb : b ∈ K.user) (v : U64) : L.curW (L.wr s b v) = L.curW s ∧ L.cscW (L.wr s b v) = L.cscW s := by
  have u := U.usr b hb s P.kb.symm
  have hc : L.cpu s ∈ ({c : U64 | c.val < 128} : Set U64) := Nat.lt_of_lt_of_le P.nc U.nc
  refine ⟨?_, ?_⟩
  · show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [nodeAt_wr, L.cpu_wr]
    exact usr_node u P.np hc (by rw [curth_val]; omega) (by rw [curth_val]) v
  · show L.mem _ (L.nodeA _ _) = _
    rw [nodeA_wr]
    exact usr_node u P.np hc (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) v

/-- An SC's `CORE` word is kept by a user write (`S1b.usr_scCore` with the object facts at any `Ω` / `Sg`). -/
theorem scCore_wrUA {Ω' Sg' Rp Nt : Set U64} {X : S} {c : U64}
    (u : UsrW st K.heap.tcbs {c : U64 | c.val < 128} K.heap K.heap.frame K.heap.scs K.heap.scBits X b)
    (hO : ObjsOK st Ω' Sg' Rp K.heap.scs Nt K.heap.scBits X) (hc : c ∈ K.heap.scs) (v : U64) :
    L.mem (L.wr X b v) (scCoreA c) = L.mem X (scCoreA c) := by
  obtain ⟨hP, hz⟩ := hO.sc _ hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CORE) (by simp [layout.sc.CORE])
  have hcv : layout.sc.CORE.val = 16 := by simp [layout.sc.CORE]
  refine mem_wr_ne' u.out.1 (by unfold Aligned scCoreA; rw [hv, hcv]; omega) fun e => u.sc c hc ?_
  rw [e]
  exact ⟨by unfold scCoreA; rw [hv]; omega, by unfold scCoreA; rw [hv, hcv]; omega⟩

/-- **`IoPre` is kept by an aligned user write** (x86_64 VX5's `ioPre_wrL` with `UserLayA` for `UserLayX`; the index's
cores below 128, [P] `cs`): `BXI` by `bxi_wrUA`, the node, TCB and SC words by `UsrW`, the slot words by
`IoPre.cap_wrUA`. -/
theorem ioPre_wrUA (U : UserLayA st K) (hcs : ∀ c ∈ Cs, c.val < 128)
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hb : b ∈ K.user) (v : U64) :
    IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac (L.wr s b v) := by
  have hk : L.ksb s = K.ksb := P.kb.symm
  have u := U.usr b hb s hk
  have hba : Aligned b := u.out.1
  have hT := P.tp
  have hc : L.cpu s ∈ ({c : U64 | c.val < 128} : Set U64) := Nat.lt_of_lt_of_le P.nc U.nc
  have eT : ∀ t ∈ K.heap.tcbs, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem (L.wr s b v) (core.num.U64.wrapping_add t o) = L.mem s (core.num.U64.wrapping_add t o) :=
    fun t ht o ho h8 => usr_tcb u hT ht ho h8 v
  obtain ⟨ecur, ecsc⟩ := cur_wrUA U P hb v
  have etm : L.mem (L.wr s b v) (tmA (L := L) (L.wr s b v)) = L.mem s (tmA (L := L) s) := by
    show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [nodeAt_wr, L.cpu_wr]
    exact usr_node u P.np hc (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) v
  have ek : L.ksb (L.wr s b v) = L.ksb s := L.ksb_wr _ _ _
  have hcT := P.cT
  have hcH : K.heap (L.curW s) = some .tcb := P.cT
  have hcS : L.curW s ∈ K.slots :=
    (P.lay.tslot _ hcH _ _ (tcb_slot_ctable (L.curW s)) (by simp [layout.tcb.SLOT_CTABLE])).1
  have ecapR : L.mem (L.wr s b v) (regA (L.curW s) layout.reg.CAP) = L.mem s (regA (L.curW s) layout.reg.CAP) :=
    tcbReg_wrUA P hb hba v (by simp [layout.reg.CAP])
  obtain ⟨C, hroot, hcl, hsl⟩ := P.walk
  have hB := bxi_wrUA U hcs P.bxi hk hb v
  have hO := P.bxi.2.2.1.1
  have hXI := P.bxi.2.2.1
  refine
  { bxi := hB
    csc := by rw [ecsc]; exact P.csc
    hcsc := ?_
    run := ?_
    lay := P.lay
    kb := by rw [ek]; exact P.kb
    nc := by rw [L.cpu_wr]; exact P.nc
    hT := P.hT
    hSc := P.hSc
    curAff := ?_
    cscCore := ?_
    affSc := ?_
    tmc := ?_
    walk := ⟨C, fun p r gs g h => hroot p r gs g (by rw [ecur, P.cap_wrUA hb hba v hcS] at h; exact h),
      fun p r m y p' r' gs' g' hC hm h =>
        hcl p r m y p' r' gs' g' hC hm (by rw [P.cap_wrUA hb hba v (hsl p r m y hC hm).1] at h; exact h),
      fun p r m y hC hm => ⟨(hsl p r m y hC hm).1, (hsl p r m y hC hm).2.1.ksb ek, (hsl p r m y hC hm).2.2.ksb ek⟩⟩
    fin := fun x hx => by
      rw [ecur, ecapR] at hx
      have hx' := lookup_slot_back (tcb_slot_ctable (L.curW s)) (P.cap_wrUA hb hba v hcS)
        (fun p r m y hC hm => P.cap_wrUA hb hba v (hsl p r m y hC hm).1) hcl hroot hx
      obtain ⟨h1, h2, h3⟩ := P.fin x hx'
      exact ⟨h1, h2.ksb ek, h3.ksb ek⟩ }
  · have e : L.mem (L.wr s b v) (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
      eT _ hcT 3464#u64 (by simp) (by simp)
    rw [ecur, ecsc, e]; exact P.hcsc
  · have e : L.mem (L.wr s b v) (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
      rw [stA_eq]; exact eT _ hcT 3328#u64 (by simp) (by simp)
    rw [ecur, e]; exact P.run
  · have e : L.mem (L.wr s b v) (affA (L.curW s)) = L.mem s (affA (L.curW s)) :=
      eT _ hcT 3520#u64 (by simp) (by simp)
    rw [ecur, L.cpu_wr, e]; exact P.curAff
  · rw [ecsc, L.cpu_wr, scCore_wrUA u hO P.cscS v]; exact P.cscCore
  · intro t ht h0
    have es : L.mem (L.wr s b v) (scA t) = L.mem s (scA t) := eT t ht 3464#u64 (by simp) (by simp)
    rw [es] at h0 ⊢
    have hsc := (hXI.2.2.bound t ht h0).1
    have ea : L.mem (L.wr s b v) (affA t) = L.mem s (affA t) := eT t ht 3520#u64 (by simp) (by simp)
    rw [scCore_wrUA u hO hsc v, ea]; exact P.affSc t ht h0
  · intro h0
    rw [etm] at h0 ⊢
    have hcC : L.cpu s ∈ Cs := P.bxi.1.choose_spec.choose_spec.cur
    have hm : L.mem s (tmA (L := L) s) ∈ K.heap.tcbs := (hXI.2.2.tm.min _ hcC).resolve_left h0
    have ed : L.mem (L.wr s b v) (tdA (L.mem s (tmA (L := L) s))) = L.mem s (tdA (L.mem s (tmA (L := L) s))) :=
      eT _ hm 3528#u64 (by simp) (by simp)
    have eh : L.mem (L.wr s b v) (thA (L.mem s (tmA (L := L) s))) = L.mem s (thA (L.mem s (tmA (L := L) s))) :=
      eT _ hm 3568#u64 (by simp) (by simp)
    rw [ed, eh, L.cpu_wr]; exact P.tmc h0

/-- **`IoQ` is kept by an aligned user write** (x86_64 `ioQ_wrX`): `ioPre_wrUA`; the affinity words are TCB words. -/
theorem ioQ_wrUA {m : U64 → U64} (U : UserLayA st K) (hcs : ∀ c ∈ Cs, c.val < 128) (q : IoQ st Cs Ω Sg Ac K m s)
    (hb : b ∈ K.user) (v : U64) : IoQ st Cs Ω Sg Ac K m (L.wr s b v) :=
  ⟨ioPre_wrUA U hcs q.1 hb v, fun d hd => by
    rw [show L.mem (L.wr s b v) (fld d oAFFINITY) = L.mem s (fld d oAFFINITY) from
      usr_tcb (U.usr b hb s q.1.kb.symm) q.1.tp hd (o := oAFFINITY) (by simp [oAFFINITY]) (by simp [oAFFINITY]) v]
    exact q.2 d hd⟩

/-- **The plan's lookup is kept by a user write** (x86_64 `invLk_wrX`). -/
theorem invLk_wrUA (U : UserLayA st K)
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    {p : localinv.Plan} (hl : InvLk st p s) (hb : b ∈ K.user) (v : U64) : InvLk st p (L.wr s b v) := by
  obtain ⟨x, hx, ex⟩ := hl
  have hba : Aligned b := (U.usr b hb s P.kb.symm).out.1
  have hT : K.heap (L.curW s) = some .tcb := P.cT
  have ecur := (cur_wrUA U P hb v).1
  have ecap := tcbReg_wrUA P hb hba v (r := layout.reg.CAP) (by simp [layout.reg.CAP])
  obtain ⟨C, hroot, hcl, hC⟩ := P.walk
  obtain ⟨res, hres, -⟩ := spec_ex_fd (P0.cspace.lookup_slot.p0 st (L.wr s b v) (L.curW s)
    (L.mem s (regA (L.curW s) layout.reg.CAP)) L.total)
  have back := lookup_slot_back (tcb_slot_ctable (L.curW s))
    (P.cap_wrUA hb hba v (P.lay.tslot _ hT _ _ (tcb_slot_ctable (L.curW s)) (by simp [layout.tcb.SLOT_CTABLE])).1)
    (fun p r m y hp hm => P.cap_wrUA hb hba v (hC p r m y hp hm).1) hcl hroot hres
  rw [hx] at back
  have e := ok_inj_ff back
  subst e
  refine ⟨x, ?_, ex⟩
  rw [ecur, ecap]
  exact hres

set_option maxHeartbeats 4000000 in
/-- **`plan_with` at `CNodeDelete` answers alike after a user write** (x86_64 `planDel_userWrX`; the
`small_page_entry` of every ASID / address kept, `espe`). -/
theorem planDel_wrUA
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hb : b ∈ K.user) (hba : Aligned b) (v : U64) {sl : obj.Slot} (hsl : sl ∈ K.slots)
    {cp cr cg cgb : U64} (hcap : obj.Slot.cap st sl s = ok (.CNode cp cr cg cgb)) {C : U64 → U64 → Prop}
    (hC : C cp cr) (hcl : WalkCl (st := st) s C)
    (hCs : ∀ p r m y, C p r → cspace.mask r = ok m → cnSlot p (y &&& m) ∈ K.slots)
    (espe : ∀ asid va, localinv.small_page_entry st (L.wr s b v) asid va = localinv.small_page_entry st s asid va)
    (ex : Array obj.Slot 3#usize) :
    localinv.plan_with st (L.wr s b v) (L.curW s) fl4_abi.label.CNodeDelete sl ex =
      localinv.plan_with st s (L.curW s) fl4_abi.label.CNodeDelete sl ex := by
  have e2 := tcbReg_wrUA P hb hba v (r := layout.reg.X2) (by simp [layout.reg.X2])
  have e3 := tcbReg_wrUA P hb hba v (r := layout.reg.X3) (by simp [layout.reg.X3])
  have er0 : localinv.reg_arg st (L.wr s b v) (L.curW s) 0#u64 = localinv.reg_arg st s (L.curW s) 0#u64 := by
    unfold localinv.reg_arg; rw [sarg0_reg, sarg0_reg, reg_ok, reg_ok, e2]
  have er1 : localinv.reg_arg st (L.wr s b v) (L.curW s) 1#u64 = localinv.reg_arg st s (L.curW s) 1#u64 := by
    unfold localinv.reg_arg; rw [sarg1_reg, sarg1_reg, reg_ok, reg_ok, e3]
  have elts : ∀ cptr depth, cspace.lookup_target_slot st (L.wr s b v) (.CNode cp cr cg cgb) cptr depth =
      cspace.lookup_target_slot st s (.CNode cp cr cg cgb) cptr depth := by
    intro cptr depth
    obtain ⟨r, hr, -⟩ := spec_ex_fd (P0.cspace.lookup_target_slot.p0 st s (.CNode cp cr cg cgb) cptr depth L.total)
    rw [hr, lts_wrUA P hb hba v hCs hcl hC hr]
  unfold localinv.plan_with
  rw [P.cap_wrUA hb hba v hsl, hcap]
  simp only [bind_ok, localinv.Plan.new, if_neg lbl_del_ne_copy, if_neg lbl_del_ne_mint, ↓reduceIte, er0, er1,
    elts]
  have hi : localinv.reg_arg st s (L.curW s) 0#u64 = ok (L.mem s (regA (L.curW s) layout.reg.X2)) := by
    unfold localinv.reg_arg; rw [sarg0_reg, reg_ok]
  have hi1 : localinv.reg_arg st s (L.curW s) 1#u64 = ok (L.mem s (regA (L.curW s) layout.reg.X3)) := by
    unfold localinv.reg_arg; rw [sarg1_reg, reg_ok]
  rw [hi, hi1]
  simp only [bind_ok]
  obtain ⟨r, hr, -⟩ := spec_ex_fd (P0.cspace.lookup_target_slot.p0 st s (.CNode cp cr cg cgb)
    (L.mem s (regA (L.curW s) layout.reg.X2)) (L.mem s (regA (L.curW s) layout.reg.X3)) L.total)
  rw [hr]
  simp only [bind_ok]
  cases r with
  | Err e =>
    simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  | Ok dest =>
    obtain ⟨q, rq, m, y, hq, hm, rfl⟩ := lts_cn (fun p r gs g e => by cases e; exact hC) hcl hr
    have hdK := hCs q rq m y hq hm
    have h8 := P.lay.slot8 _ hdK
    have hf := P.lay.slotf _ hdK
    have hvP : (core.num.U64.wrapping_add (cnSlot q (y &&& m)) layout.cte.PREV).val =
        (cnSlot q (y &&& m)).val + 16 := by
      generalize cnSlot q (y &&& m) = d at hf ⊢
      simp [core.num.U64.wrapping_add_val_eq, layout.cte.PREV, U64.size_def, U64.numBits]; omega
    have hvN : (core.num.U64.wrapping_add (cnSlot q (y &&& m)) layout.cte.NEXT).val =
        (cnSlot q (y &&& m)).val + 24 := by
      generalize cnSlot q (y &&& m) = d at hf ⊢
      simp [core.num.U64.wrapping_add_val_eq, layout.cte.NEXT, U64.size_def, U64.numBits]; omega
    have ePr := planRead_wrUA (st := st) (s := s) hb hba v
      (a := core.num.U64.wrapping_add (cnSlot q (y &&& m)) layout.cte.PREV)
      (by unfold Aligned; omega) (P.slotW_nuUA hdK ⟨by omega, by omega⟩)
    have eNx := planRead_wrUA (st := st) (s := s) hb hba v
      (a := core.num.U64.wrapping_add (cnSlot q (y &&& m)) layout.cte.NEXT)
      (by unfold Aligned; omega) (P.slotW_nuUA hdK ⟨by omega, by omega⟩)
    simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift,
      planReadCap_wrUA P hb hba v hdK, ePr, eNx, espe]

set_option maxHeartbeats 4000000 in
/-- **`plan_with` at `ARMPageMap` answers alike after a user write** (x86_64 `planMap_userWrX`): the invoked slot's
cap, the X2 / X4 registers, the first extra cap's PML4 cap and its root's walk are kept. -/
theorem planMap_wrUA
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hb : b ∈ K.user) (hba : Aligned b) (v : U64) {sl : obj.Slot} (hsl : sl ∈ K.slots)
    {ex : Array obj.Slot 3#usize} {x : obj.Slot} (hx : Array.index_usize ex 0#usize = ok x) (hxK : x ∈ K.slots)
    {root rasid : U64} (hcx : obj.Slot.cap st x s = ok (.Pml4 root true rasid))
    (efind : ∀ asid, vspace.find_vspace_for_asid st (L.wr s b v) asid = vspace.find_vspace_for_asid st s asid)
    (hpe : ∀ va, localinv.page_entry st (L.wr s b v) root va = localinv.page_entry st s root va) :
    localinv.plan_with st (L.wr s b v) (L.curW s) fl4_abi.label.ARMPageMap sl ex =
      localinv.plan_with st s (L.curW s) fl4_abi.label.ARMPageMap sl ex := by
  have e2 := tcbReg_wrUA P hb hba v (r := layout.reg.X2) (by simp [layout.reg.X2])
  have e4 := tcbReg_wrUA P hb hba v (r := layout.reg.X4) (by simp [layout.reg.X4])
  have er0 : localinv.reg_arg st (L.wr s b v) (L.curW s) 0#u64 = localinv.reg_arg st s (L.curW s) 0#u64 := by
    unfold localinv.reg_arg; rw [sarg0_reg, sarg0_reg, reg_ok, reg_ok, e2]
  have er2 : localinv.reg_arg st (L.wr s b v) (L.curW s) 2#u64 = localinv.reg_arg st s (L.curW s) 2#u64 := by
    unfold localinv.reg_arg; rw [sarg2_reg, sarg2_reg, reg_ok, reg_ok, e4]
  have ecx := P.cap_wrUA hb hba v hxK
  unfold localinv.plan_with
  rw [P.cap_wrUA hb hba v hsl]
  simp only [bind_ok, if_neg lbl_map_ne_copy, if_neg lbl_map_ne_mint, if_neg lbl_map_ne_del, er0, er2,
    planReadCap_wrUA P hb hba v hsl, hx, ecx, hcx, hpe, efind]

end wrK

/-! ## The locks from the read-locality [P] -/

section lk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {K : KLayout} {Locks : S → U64 → Prop}

/-- **The locks are determined off the user words** from [P] `rd` (`LkKernelReadsA`) at a layout with
`UserLayA` (`kd_of_kernelReads_Ub` with `UserLayA.om` / `.ksU` for `LayIxb`). -/
theorem kd_of_kernelReadsU (U : UserLayA st K) (h : LkKernelReadsA (L := L) K Locks) :
    ∀ s, KernDetA (L := L) K.user Locks s :=
  let ⟨_, hR, hRa, hRk⟩ := h
  kernelDetA_of_reads hR hRa fun x hx hu => (hRk x hx).elim (fun h => h (U.om x hu)) fun ⟨h1, h2⟩ => by
    have h1' : K.ksb.val ≤ x.val := h1
    have h2' : x.val < K.ksb.val + 788736 := h2
    rcases U.ksU x hu with e | e <;> omega

end lk

end

end Fl4ProofsA64.P2.PathObl

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-! ## The walk, the plan and the PageMap start facts across a user write -/

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutP} {Pp Tb : Set U64} {Lv : U64 → Nat} {m1 : U64 → U64} {s : S} {b : U64}

/-- **The walk is kept by a user write** at a `VsLayA` state with the walk-word agreement (`pm_walkTrQ`,
`del_walkTrQ` at `Q = True`: the walk reads only `VsW` words, no user word): `find_vspace_for_asid`, `page_entry`
from a found root, and every `small_page_entry`. -/
theorem walk_wrUA (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (he : K.ptes = ptesR K m1)
    (hb : b ∈ K.user) (hba : Aligned b) (v : U64) :
    (∀ asid, vspace.find_vspace_for_asid st (L.wr s b v) asid = vspace.find_vspace_for_asid st s asid) ∧
    (∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      localinv.page_entry st (L.wr s b v) root va = localinv.page_entry st s root va) ∧
    ∀ asid va, localinv.small_page_entry st (L.wr s b v) asid va = localinv.small_page_entry st s asid va := by
  have hr : ∀ a, VsW K.toKLayout a → a ∉ K.ptes → True → st.read (L.wr s b v) a = st.read s a :=
    fun a ha _ _ => by rw [L.read_eq, L.read_eq, mem_wr_ne' hba ha.1 (fun e => ha.2.2 (e ▸ hb))]
  have hk : st.ks_base (L.wr s b v) = st.ks_base s := by rw [L.ks_base_eq, L.ks_base_eq, L.ksb_wr]
  have T := pm_walkTrQ hV hag he (Q := fun _ => True) (fun _ _ => trivial) (fun _ => trivial) hr hk
  have D := del_walkTrQ hV hag he (Q := fun _ => True) (fun _ _ => trivial) (fun _ => trivial) hr hk
  refine ⟨T.1, fun asid root va hf => ?_, fun asid va => ?_⟩
  · unfold localinv.page_entry
    by_cases hu : va > fl4_abi.consts.USER_TOP
    · rw [if_pos hu, if_pos hu]
    · rw [if_neg hu, if_neg hu]
      unfold vspace.small_page_entry
      rw [T.2 asid root va hf]
  · unfold localinv.small_page_entry
    rw [D.1 asid]
    refine bind_guard_congr rfl (fun o ho => ?_)
    cases o with
    | none => simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    | some y =>
      obtain ⟨root, hi⟩ := y
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
      show vspace.small_page_entry st (L.wr s b v) root va = vspace.small_page_entry st s root va
      unfold vspace.small_page_entry
      rw [D.2 asid root hi va ho]

variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {μ : U64 → U64}

/-- **`PmEx` is kept by a user write** (x86_64 `pmEx_wrX`). -/
theorem pmEx_wrUA (U : UserLayA st K.toKLayout)
    (P : IoPre st K.toKLayout K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hl : PmEx st p s) (hb : b ∈ K.user) (v : U64) : PmEx st p (L.wr s b v) := by
  obtain ⟨x, hx, c, r1, hr1, hs⟩ := hl
  have hba : Aligned b := (U.usr b hb s P.kb.symm).out.1
  have hT : K.heap (L.curW s) = some .tcb := P.cT
  have ecur := (cur_wrUA U P hb v).1
  obtain ⟨C, hroot, hcl, hC⟩ := P.walk
  obtain ⟨res, hres, -⟩ := spec_ex_fd (P0.cspace.lookup_slot.p0 st (L.wr s b v) (L.curW s) c L.total)
  have back := lookup_slot_back (tcb_slot_ctable (L.curW s))
    (P.cap_wrUA hb hba v (P.lay.tslot _ hT _ _ (tcb_slot_ctable (L.curW s)) (by simp [layout.tcb.SLOT_CTABLE])).1)
    (fun p r m y hp hm => P.cap_wrUA hb hba v (hC p r m y hp hm).1) hcl hroot hres
  rw [hr1] at back
  have e := ok_inj_ff back
  subst e
  exact ⟨x, hx, c, r1, by rw [ecur]; exact hres, hs⟩

/-- **`PmRoot` is kept by a user write** (x86_64 `pmRoot_wrX`), the ASID lookup kept (`walk_wrUA`). -/
theorem pmRoot_wrUA
    (P : IoPre st K.toKLayout K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hx : PmEx st p s) (hr : PmRoot st p s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64)
    (efind : ∀ asid, vspace.find_vspace_for_asid st (L.wr s b v) asid = vspace.find_vspace_for_asid st s asid) :
    PmRoot st p (L.wr s b v) := by
  intro x root rasid hx' hc
  obtain ⟨x0, hx0, hxK⟩ := pmEx_slots P hx
  rw [hx0] at hx'
  have e := ok_inj_ff hx'
  subst e
  rw [P.cap_wrUA hb hba v hxK] at hc
  rw [efind]
  exact hr x0 root rasid hx0 hc

/-- **The PageMap plan survives a user write** (x86_64 `pm_pdwGX`; gen 13's `pdw` at `PmPreG`). -/
theorem invPlanD_mapUA (U : UserLayA st K.toKLayout) (hq : PmQF st Cs Ω Sg Ac Locks p K μ s) (hEx : PmEx st p s)
    (hb : b ∈ K.user) (hba : Aligned b) (v : U64)
    (efind : ∀ asid, vspace.find_vspace_for_asid st (L.wr s b v) asid = vspace.find_vspace_for_asid st s asid)
    (epe : ∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      localinv.page_entry st (L.wr s b v) root va = localinv.page_entry st s root va) :
    InvPlanD st p (L.wr s b v) := by
  obtain ⟨-, -, -, -, -, -, hsK, -, -, -⟩ := pm_core hq
  obtain ⟨⟨hio, ⟨t, info, ex, ht, hi, hpw⟩, harm, -⟩, -⟩ := hq
  have P := hio.1
  have et : t = L.curW s := by rw [cur_thread_ok] at ht; exact (ok_inj_ff ht).symm
  subst et
  have hlbl := (harm _ info (cur_thread_ok s) hi).1
  rw [hlbl] at hpw
  obtain ⟨_x, hxK0⟩ := pmEx_slots P hEx
  have hkp := plan_with_kp hpw
  obtain ⟨x0, root, rasid, hx0, hcx, hf⟩ := plan_with_mapR hpw
  rw [← hkp.2, hxK0.1] at hx0
  obtain rfl := ok_inj_ff hx0
  refine ⟨L.curW s, info, ex, ?_, ?_, ?_⟩
  · rw [cur_thread_ok, (cur_wrUA U P hb v).1]
  · rw [msgInfo_wrUA P hb hba v]; exact hi
  · rw [hlbl, planMap_wrUA P hb hba v hsK (by rw [← hkp.2]; exact hxK0.1) hxK0.2 hcx efind
      (fun va => epe rasid root va hf)]
    exact hpw

/-- **The Delete-with-PTE plan survives a user write** (x86_64 `invPlanD_wrPX`; every `small_page_entry` kept). -/
theorem invPlanD_delUA (U : UserLayA st K.toKLayout) (hqf : InvQFP st Cs Ω Sg Ac Locks p K.toKLayout μ s)
    (hb : b ∈ K.user) (hba : Aligned b) (v : U64)
    (espe : ∀ asid va, localinv.small_page_entry st (L.wr s b v) asid va = localinv.small_page_entry st s asid va) :
    InvPlanD st p (L.wr s b v) := by
  obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, C, hcap, hsK, -, -, hC, hcl, hCs, -⟩ := del_coreP hqf
  obtain ⟨⟨hio, ⟨t, info, ex, ht, hi, hpw⟩, harm, -⟩, -⟩ := hqf
  have P := hio.1
  have et : t = L.curW s := by rw [cur_thread_ok] at ht; exact (ok_inj_ff ht).symm
  subst et
  have hlbl := (harm _ info (cur_thread_ok s) hi).1
  rw [hlbl] at hpw
  refine ⟨L.curW s, info, ex, ?_, ?_, ?_⟩
  · rw [cur_thread_ok, (cur_wrUA U P hb v).1]
  · rw [msgInfo_wrUA P hb hba v]; exact hi
  · rw [hlbl, planDel_wrUA P hb hba v hsK hcap hC hcl (fun p r m y hp hm => (hCs p r m y hp hm).1) espe ex]
    exact hpw

/-- **`ownP` reads no user word** (`ownDepP`). -/
theorem ownP_wrUA (hK : RegionOKP K) (hU : UserOKP K) (hb : b ∈ K.user) (hba : Aligned b) (v : U64) :
    ownP K (L.mem (L.wr s b v)) = ownP K (L.mem s) :=
  ownDepP hK hU _ _ fun _x hx hxu => mem_wr_ne' hba hx (fun e => hxu (e ▸ hb))

end walk

end

end Fl4ProofsA64.P2.E2EP
