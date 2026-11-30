/-
# P2 (AArch64, A64-P3 gen 5, stage S1b): the user-write frames

The A64 local paths' premise records ask that their entry facts survive an aligned write of a user word at
**every** entry state of the index (`StPremA.eu`, `IrqPremA.eu`, `VmFPremA.uf`; P2-A64X's `VcUF` / `SlNUK` users
likewise). x86_64 proves them from P3's bundle (`P2/E2EPW11J5.lean`'s `stEnt_wr`, `bxi_userJ`). Here they follow
from one P1 fact about the written word: P1's **`UsrW`** (`P1/QueueSignal.lean`: outside every TCB and node of the
sets, apart from the endpoints and notifications, off `Sg`, the first `223488` bytes of the kernel-state block and
the SC objects). No layout is needed for P1's facts; the layout enters only through `StLay` / `IrqLay`, which
read the state through its kernel base and core (kept by a write) and through the ASID-table words (no user words).

* **`bxi_wrU`**: `BXI` is kept (P1's `BXI.userWr`, restated here at the frame's argument order).
* **`runVcpuInv_wrU`**: P1's `RunVcpuInv` (`VmPre.rv`) is kept (TCB words only).
* **`stLay_wrU`**, **`stPre_wrU`**, **`stEnt_wrU`**: `StEnt` (the `TCB_SetTimer` path's `Pre`) is kept.
* **`irqLay_wrU`**, **`asidOff_wrU`**, **`irqEnt_wrU`**: `IrqEnt` (the timer interrupt's `Pre`) is kept, given that
  the written word is a user word of the layout (`IrqLay.tabU` keeps the ASID-table words apart from it).
* **`slNUK_wrU`**: P2-A64S's `SlNUK` is kept (its `pool` field reads the ASID-table words).
* Where the `UsrW` comes from: **`usrW_mono`** (fewer cores), **`usrW_of_P1`** (the S1a interface's user words `U`
  at any state with the entry's kernel base: P1's `UserOK.usrW`), **`usrW_of_vcTy`** (P1's VCPU typing's user-frame
  words `Ub`: `VcTy.usr`, the form stage 2 needs), **`ksb_of_stLayA`** (an `StLay` state has the layout's kernel
  base).

`VcU` (P2-A64 cut line) is state-free (`K.user` and `Vc` only): no frame. `VcUF` (P2-A64X's `VcEnt` / `VcOut` at
user-written states) is not in this module (the stage-2 records; deferred with `serializable_fl4_localVXS`).

Premises: none. Every theorem takes its facts as hypotheses; no existing statement changed.
-/
import Fl4ProofsA64.P2.S1bIrq
import Fl4ProofsA64.P2.FootTimerSetObl
import Fl4ProofsA64.P2.FootTimerIrqObl
import Fl4ProofsA64.P2.SlNUA
import Fl4ProofsA64.P1.QueueUserWr
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout region InNode)
open Fl4ProofsA64.P2.PathObl (AsidOff SlNUK)
open Fl4ProofsA64.P2 (StLay StEnt StPre IrqLay IrqEnt)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}

/-! ## Reads the write leaves alone -/

/-- A TCB word of `T` is not the written `UsrW` word. -/
theorem usr_tcb {X : S} {b t : U64} (hU : UsrW st T Cs H Sg Scs Z X b) (hT : TcbPlaced T) (ht : t ∈ T)
    {o : U64} (ho : o.val < 4096) (h8 : o.val % 8 = 0) (v : U64) :
    L.mem (L.wr X b v) (core.num.U64.wrapping_add t o) = L.mem X (core.num.U64.wrapping_add t o) :=
  mem_wr_ne' hU.out.1 (field_aligned (hT t ht) ho h8) fun e => out_ne_field hU.out ht (hT t ht) ho (by rw [e])

/-- A node word of a core of `Cs` is not the written `UsrW` word. -/
theorem usr_node {X : S} {b c : U64} (hU : UsrW st T Cs H Sg Scs Z X b) (hN : NodePlaced st T X c) (hc : c ∈ Cs)
    {o : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0) (v : U64) :
    L.mem (L.wr X b v) (L.nodeAt X c o) = L.mem X (L.nodeAt X c o) := by
  refine mem_wr_ne' hU.out.1 (nodeAt_aligned hN ho h8) fun e => ?_
  have hv := nodeAt_val hN ho
  have ho' := hU.out.2.2 c hc
  rw [← e] at hv
  omega

/-- The `CORE` word of an SC of `Scs` is not the written `UsrW` word. -/
theorem usr_scCore {X : S} {b c : U64} (hU : UsrW st T Cs H Sg Scs Z X b) (hO : ObjsOK st Ω Sg Rp Scs Nt Z X)
    (hc : c ∈ Scs) (v : U64) : L.mem (L.wr X b v) (scCoreA c) = L.mem X (scCoreA c) := by
  obtain ⟨hP, hz⟩ := hO.sc _ hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CORE) (by simp [layout.sc.CORE])
  have hcv : layout.sc.CORE.val = 16 := by simp [layout.sc.CORE]
  refine mem_wr_ne' hU.out.1 (by unfold Aligned scCoreA; rw [hv, hcv]; omega) fun e => hU.sc c hc ?_
  rw [e]
  exact ⟨by unfold scCoreA; rw [hv]; omega, by unfold scCoreA; rw [hv, hcv]; omega⟩

/-! ## P1's invariants -/

/-- **`BXI` across a write of a `UsrW` word** (P1's `BXI.userWr`). -/
theorem bxi_wrU {X : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hU : UsrW st T Cs H Sg Scs Z X b)
    (v : U64) : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac (L.wr X b v) :=
  BXI.userWr h hU v

/-- **`RunVcpuInv` across a write of a `UsrW` word** (it reads `STATE` / `RUN_VCPU`, TCB words). -/
theorem runVcpuInv_wrU {X : S} {b : U64} (h : RunVcpuInv st T X) (hT : TcbPlaced T)
    (hU : UsrW st T Cs H Sg Scs Z X b) (v : U64) : RunVcpuInv st T (L.wr X b v) :=
  h.keep (fun y hy => by rw [stA_eq]; exact usr_tcb hU hT hy (o := 3328#u64) (by simp) (by simp) v)
    (fun y hy => usr_tcb hU hT hy (o := 3672#u64) (by simp) (by simp) v)

/-! ## The `TCB_SetTimer` entry -/

/-- **`StLay` across a write** (it reads the kernel base and the core only). -/
theorem stLay_wrU {Kl : KLayout} {X : S} (h : StLay Kl st T Scs Z X) (b v : U64) : StLay Kl st T Scs Z (L.wr X b v) :=
  ⟨fun o ho => by rw [nodeAt_wr, L.cpu_wr]; exact h.nd o ho, h.tcb, h.sc,
    by rw [L.ksb_wr]; exact h.dom, by rw [L.ksb_wr]; exact h.dtm, by rw [L.ksb_wr]; exact h.domA,
    by rw [L.ksb_wr]; exact h.dtmA, h.user, by rw [L.ksb_wr]; exact h.domU, by rw [L.ksb_wr]; exact h.dtmU⟩

/-- The current thread and the current SC across a write of a `UsrW` word (node words). -/
theorem cur_wrU {X : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hU : UsrW st T Cs H Sg Scs Z X b)
    (v : U64) : L.curW (L.wr X b v) = L.curW X ∧ L.cscW (L.wr X b v) = L.cscW X := by
  have h0 := h.1.choose_spec.choose_spec
  have hN := h0.nodes _ h0.cur
  refine ⟨?_, ?_⟩
  · show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [nodeAt_wr, L.cpu_wr]
    exact usr_node hU hN h0.cur (by rw [curth_val]; omega) (by rw [curth_val]) v
  · show L.mem _ (L.nodeA _ _) = _
    rw [nodeA_wr]
    exact usr_node hU hN h0.cur (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) v

/-- **`StPre` and the affinity fact across a write of a `UsrW` word.** -/
theorem stPre_wrU {X : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hU : UsrW st T Cs H Sg Scs Z X b)
    (hP : StPre st Scs X)
    (hA : ∀ t ∈ T, L.mem X (scA t) ≠ 0#u64 → L.mem X (scCoreA (L.mem X (scA t))) = L.mem X (affA t)) (v : U64) :
    StPre st Scs (L.wr X b v) ∧ ∀ t ∈ T, L.mem (L.wr X b v) (scA t) ≠ 0#u64 →
      L.mem (L.wr X b v) (scCoreA (L.mem (L.wr X b v) (scA t))) = L.mem (L.wr X b v) (affA t) := by
  have h0 := h.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hO := h.2.2.1.1
  obtain ⟨ec, es⟩ := cur_wrU h hU v
  have eA : ∀ t ∈ T, L.mem (L.wr X b v) (affA t) = L.mem X (affA t) := fun t ht =>
    usr_tcb hU hT ht (o := 3520#u64) (by simp) (by simp) v
  have eS : ∀ t ∈ T, L.mem (L.wr X b v) (scA t) = L.mem X (scA t) := fun t ht =>
    usr_tcb hU hT ht (o := 3464#u64) (by simp) (by simp) v
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun t ht h1 => ?_⟩
  · rw [ec, L.cpu_wr, eA (L.curW X) h0.curT]; exact hP.aff
  · rw [ec, stA_eq, usr_tcb (t := L.curW X) hU hT h0.curT (o := 3328#u64) (by simp) (by simp) v, ← stA_eq]; exact hP.nq
  · rw [ec, es, eS (L.curW X) h0.curT]; exact hP.sct
  · rw [es]; exact hP.csc
  · rw [es, L.cpu_wr, usr_scCore hU hO hP.csc v]; exact hP.core
  · rw [eS t ht] at h1 ⊢
    rw [usr_scCore hU hO (h.2.2.1.2.2.bound t ht h1).1 v, eA t ht]
    exact hA t ht h1

/-- **`StEnt` across a write of a `UsrW` word** (module docstring). -/
theorem stEnt_wrU {target : U64} {X : S} {b : U64} (hE : StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target X)
    (hU : UsrW st T Cs H Sg Scs Z X b) (v : U64) : StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr X b v) :=
  ⟨bxi_wrU hE.inv hU v, stLay_wrU hE.lay b v, (stPre_wrU hE.inv hU hE.pre hE.aff v).1,
    (stPre_wrU hE.inv hU hE.pre hE.aff v).2, hE.tg⟩

/-! ## The timer-interrupt entry -/

/-- The ASID-table words keep their values across a write of a user word of the layout (`IrqLay.tab` /
`tabU`). -/
theorem irqTab_wrU {irq : U64} {X : S} {b : U64} (hY : IrqLay K st Nt irq X) (hb : b ∈ K.user) (hba : Aligned b)
    (v : U64) (hi : U64) (hhi : hi.val < 128) :
    L.mem (L.wr X b v) (atAF (L.ksb X) hi) = L.mem X (atAF (L.ksb X) hi) :=
  mem_wr_ne' hba (hY.tab hi hhi).1.1 fun e => (hY.tabU hi hhi).1 (e ▸ hb)

/-- **`IrqLay` across a write of a `UsrW` user word.** -/
theorem irqLay_wrU {irq : U64} {X : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X)
    (hU : UsrW st T Cs H Sg Scs Z X b) (hb : b ∈ K.user) (hY : IrqLay K st Nt irq X) (v : U64) :
    IrqLay K st Nt irq (L.wr X b v) := by
  have h0 := h.1.choose_spec.choose_spec
  have ec := (cur_wrU h hU v).1
  have et := irqTab_wrU hY hb hU.out.1 v
  have ek : krA (L := L) (L.wr X b v) = krA (L := L) X := by unfold krA; rw [L.ksb_wr]
  refine ⟨?_, ?_, fun hi hhi => ?_, hY.ntw, ?_, ?_, ?_, ?_, ?_, fun hi hhi => ?_⟩
  · rw [L.ksb_wr]; exact hY.iq
  · rw [ek]; exact hY.kr
  · rw [L.ksb_wr, et hi hhi]; exact hY.tab hi hhi
  · rw [ec]; exact hY.cs
  · rw [ec]; exact hY.hv
  · rw [ec]; exact (usr_tcb (t := L.curW X) hU h0.tcbs h0.curT (o := 3672#u64) (by simp) (by simp) v).trans hY.rv
  · rw [L.ksb_wr]; exact hY.iqU
  · rw [ek]; exact hY.krU
  · rw [L.ksb_wr, et hi hhi]; exact hY.tabU hi hhi

/-- **`AsidOff` across a write of a user word of the layout** (at an `IrqLay` state). -/
theorem asidOff_wrU {irq : U64} {X : S} {b : U64} (hY : IrqLay K st Nt irq X) (hb : b ∈ K.user) (hba : Aligned b)
    (h : AsidOff (L := L) Ω Sg X) (v : U64) : AsidOff (L := L) Ω Sg (L.wr X b v) := fun hi hhi => by
  rw [L.ksb_wr, irqTab_wrU hY hb hba v hi hhi]; exact h hi hhi

/-- **`IrqEnt` across a write of a `UsrW` user word** (module docstring). -/
theorem irqEnt_wrU {irq : U64} {X : S} {b : U64} (hE : IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq X)
    (hU : UsrW st T Cs H Sg Scs Z X b) (hb : b ∈ K.user) (v : U64) :
    IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr X b v) := by
  have hA := hE.aff
  refine ⟨bxi_wrU hE.inv hU v, stLay_wrU hE.lay b v, irqLay_wrU hE.inv hU hb hE.ly v,
    asidOff_wrU hE.ly hb hU.out.1 hE.asid v, fun t ht h1 => ?_, hE.nth⟩
  have h0 := hE.inv.1.choose_spec.choose_spec
  have hS := usr_tcb hU h0.tcbs ht (o := 3464#u64) (by simp) (by simp) v
  have hS' : L.mem (L.wr X b v) (scA t) = L.mem X (scA t) := hS
  rw [hS'] at h1 ⊢
  rw [usr_scCore hU hE.inv.2.2.1.1 (hE.inv.2.2.1.2.2.bound t ht h1).1 v,
    show L.mem (L.wr X b v) (affA t) = L.mem X (affA t) from
      usr_tcb hU h0.tcbs ht (o := 3520#u64) (by simp) (by simp) v]
  exact hA t ht h1

/-! ## `SlNUK` -/

/-- **`SlNUK` across a write of a user word** (its `pool` field reads the ASID-table words, no user words). -/
theorem slNUK_wrU {X : S} {b : U64} (h : SlNUK (L := L) K X) (hb : b ∈ K.user) (hba : Aligned b)
    (hka : ∀ hi : U64, hi.val < 128 → Aligned (atAF K.ksb hi)) (v : U64) : SlNUK (L := L) K (L.wr X b v) := by
  have e : ∀ hi : U64, hi.val < 128 → L.mem (L.wr X b v) (atAF K.ksb hi) = L.mem X (atAF K.ksb hi) :=
    fun hi hhi => mem_wr_ne' hba (hka hi hhi) fun e => h.tab hi hhi (e ▸ hb)
  exact ⟨h.ks, h.tab, fun hi hhi => by rw [e hi hhi]; exact h.pool hi hhi⟩

/-! ## Where the `UsrW` of a user word comes from -/

/-- `UsrW` over fewer cores. -/
theorem usrW_mono {Cs' : Set U64} {X : S} {b : U64} (h : UsrW st T Cs H Sg Scs Z X b) (hC : ∀ c ∈ Cs', c ∈ Cs) :
    UsrW st T Cs' H Sg Scs Z X b :=
  ⟨⟨h.out.1, h.out.2.1, fun c hc => h.out.2.2 c (hC c hc)⟩, h.eps, h.sg, h.ks, h.sc⟩

/-- A word of the region `.node c` lies in node `c`. -/
theorem inNode_of_regA {Kl : KLayout} {c b : U64} (h : region Kl b = .node c) : InNode Kl c b := by
  unfold region at h
  by_cases hx : ∃ c, InNode Kl c b
  · rw [dif_pos hx] at h
    cases h
    exact Classical.choose_spec hx
  · rw [dif_neg hx] at h
    split_ifs at h <;> cases h

/-- An `StLay` state's kernel base is the layout's. -/
theorem ksb_of_stLayA {Kl : KLayout} {T' : Set U64} {X : S} (hL : StLay Kl st T Scs Z X)
    (hN : NodePlaced st T' X (L.cpu X)) : L.ksb X = Kl.ksb := by
  have nd : ∀ o : U64, o.val < 4288 → InNode Kl (L.cpu X) (L.nodeAt X (L.cpu X) o) := fun o ho =>
    inNode_of_regA (hL.nd o ho)
  have a := (nd 0#u64 (by simp)).2.1
  have z := (nd 4287#u64 (by simp)).2.2
  rw [nodeAt_val hN (off := 0#u64) (by simp)] at a
  rw [nodeAt_val hN (off := 4287#u64) (by simp)] at z
  simp only [LawfulStore.nodeBase] at a z
  have e0 : (0#u64 : U64).val = 0 := rfl
  have e1 : (4287#u64 : U64).val = 4287 := rfl
  rw [e0] at a
  rw [e1] at z
  exact UScalar.eq_of_val_eq (by omega)

variable {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {σ : S}

/-- **The S1a interface's user words are `UsrW` words** at any state with the entry's kernel base, over P1's
sets (any core set inside the entry's). -/
theorem usrW_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) {X : S} (hk : L.ksb X = L.ksb σ) {Cs' : Set U64}
    (hC : ∀ c ∈ Cs', c ∈ Cs) {b : U64} (hb : b ∈ U) : UsrW st H.tcbs Cs' H H.frame H.scs H.scBits X b :=
  usrW_mono ((Fl4ProofsA64.P1.UserOK.usrW E.user (BXI.blk E.bxi) b hb).ksb hk) hC

open Fl4ProofsA64.P1.W7.R.ST (VcTy) in
/-- **P1's user-frame words `Ub` are `UsrW` words** (`VcTy.usr`) at any state with the typing state's kernel base. -/
theorem usrW_of_vcTy {Vc Ub : Set U64} (hV : VcTy st T Cs Ω H Sg Scs Z Vc Ub σ) {X : S} (hk : L.ksb X = L.ksb σ)
    {b : U64} (hb : b ∈ Ub) : UsrW st T Cs H Sg Scs Z X b :=
  (hV.usr b hb).ksb hk

end

end

end Fl4ProofsA64.P2.S1b
