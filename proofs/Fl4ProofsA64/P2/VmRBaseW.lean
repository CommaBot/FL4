/-
# P2 (AArch64): `VmBase`'s write classes and `set_vm_root`'s words (P2-A64S)

On top of the generated `P2/AccessVmPre.lean` (x86_64's `VmBase` over AArch64's `VmLayA` / `VmRS` / `VmWS`):

* `SCW`, `sc_word_in`, `tcb_slot_eq`, `bxi_headOut`: an SC word below 128 is an aligned word of its SC, a TCB
  slot's address, the head refill index lies outside the TCBs and nodes (x86_64 `P2/FootVm.lean` /
  `P2/AccessVmAcc.lean`'s);
* `VmBase.wdNode` / `wdTcb` / `wdReg` / `wdEp` / `wdRp` / `wdSc`, `VmBase.scaccW`: the words of each region that
  are AArch64 `VmWd` words (`P2/AccessVmAcc.lean`: they decide no owner), x86_64 `P2/AccessVmAcc.lean`'s for
  `VmBase`; `VmBase.rsAcc` (x86_64 `P2/AccessVmTail.lean`'s): the release head's SC is accessed as an SC on this
  core;
* **`VmBase.vmRootR`**: AArch64's `set_vm_root d` (`VmRootR`, `P2/AccessVmRoot.lean`) reads only `VmRS` words at
  the entry state, for a thread `d` of `T` homed here that runs no VCPU, given the ASID words readable (`TabRd`);
  the counterpart of x86_64's `RdVm` bundle (AArch64's `set_vm_root` also reads the Stage-2 and high VSpace roots;
  as the VM-fault line's `VmPre.tailAcc`).

No premises.
-/
import Fl4ProofsA64.P2.AccessVmPre
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region GateField TimerField GField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop}

/-- The aligned words of SC `c`. -/
def SCW (Z : U64 → Nat) (c : U64) : Set U64 := {b | Aligned b ∧ InSC c (Z c) b}

theorem sc_word_in {c o : U64} (hO : ObjsOK st Ω Sg Rp Scs Nt Z s) (hc : c ∈ Scs) (ho : o.val < 128)
    (h8 : o.val % 8 = 0) : core.num.U64.wrapping_add c o ∈ SCW Z c := by
  obtain ⟨hP, hz⟩ := hO.sc c hc
  obtain ⟨c8, c128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz ho
  exact ⟨by unfold Aligned; rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega⟩

theorem tcb_slot_eq (y i : U64) :
    obj.Tcb.slot y i = ok (core.num.U64.wrapping_add y (core.num.U64.wrapping_mul i layout.cte.SIZE)) := by
  simp only [obj.Tcb.slot, lift, bind_ok]

theorem bxi_headOut (B : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64} (hc : c ∈ Scs) :
    OutsideObjs st T Cs s (headA c) := by
  obtain ⟨⟨Q, Rq, hq⟩, -, ⟨hO, -, -⟩, -, hS⟩ := B
  obtain ⟨hP, hz⟩ := hO.sc _ hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hh := headA_val' hP hz
  exact hq.omega _ (hS.sub _ ((hS.all _ hc).2.2 _ (by unfold Aligned; omega) ⟨by omega, by omega⟩))

section
variable (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
include P

theorem VmBase.wdNode {o : U64} (ho : o.val < 4288) : VmWd K (L.nodeAt s (L.cpu s) o) :=
  Or.inl ⟨_, P.lay.node _ _ (P.inNode o ho)⟩

theorem VmBase.wdTcb {y off : U64} (hy : y ∈ T) (h1 : 224 ≤ off.val) (h2 : off.val < 4096)
    (hne : off.val ≠ 3520 ∧ off.val ≠ 3328 ∧ off.val ≠ 3336 ∧ off.val ≠ 3528 ∧ off.val ≠ 3568) :
    VmWd K (fld y off) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hne
  have e : (fld y off).val - y.val = off.val := by unfold fld; rw [tcb_wadd_val (P.tp y hy) h2]; omega
  refine Or.inr (Or.inr (Or.inl ⟨y, P.lay.tcbw y (P.hT y hy) off h1 h2, ?_, ?_, ?_, ?_, ?_⟩)) <;> rw [e] <;> omega

theorem VmBase.wdReg {y r : U64} (hy : y ∈ T) (hr : r.val < 384) : VmWd K (regA y r) := by
  obtain ⟨k, hk, e⟩ := regA_eq (P.tp y hy) hr
  rw [e]
  exact P.wdTcb (off := k) hy (by omega) (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem VmBase.wdEp {p b : U64} (hp : K.heap p = some .ep) (hb : InW p 16 b) : VmWd K b :=
  Or.inr (Or.inl ⟨p, P.lay.epw p hp b hb⟩)

theorem VmBase.wdRp {p b : U64} (hp : K.heap p = some .reply) (hb : InW p 32 b) : VmWd K b :=
  Or.inr (Or.inl ⟨p, P.lay.rpw p hp b hb⟩)

theorem VmBase.wdSc {c b : U64} (hc : c ∈ Scs) (hb : InW c (2 ^ Z c) b) (hne : b.val ≠ c.val + 16) : VmWd K b :=
  Or.inr (Or.inr (Or.inr ⟨c, P.lay.scw c (Z c) (P.hSc c hc) b hb, hne⟩))

/-- An SC's `ScAcc` for any write set `W` holding the `VmWd` words of `VmWS`. -/
theorem VmBase.scaccW {W : U64 → Prop} (hW : ∀ b, VmWd K b → VmWS (st := st) K Locks s b → W b) {c : U64}
    (hc : c ∈ Scs) (h : ScAcc (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s) c (Z c)) :
    ScAcc (VmRS (st := st) K Locks s) W c (Z c) where
  rd := h.rd
  wr b ha hb := hW b (P.wdSc hc hb.inSC (by have := hb.1; omega)) (h.wr b ha hb)
  cons := by
    obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc _ hc
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    exact hW _ (P.wdSc hc ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩ (by rw [hv, hcv]; omega)) h.cons

/-- The release head's SC (when there is one) is an SC of `Scs` accessed as one on this core. -/
theorem VmBase.rsAcc (h0 : L.mem s (rhA (L := L) s) ≠ 0#u64) :
    L.mem s (scA (L.mem s (rhA (L := L) s))) ∈ Scs ∧
      ScAcc (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s) (L.mem s (scA (L.mem s (rhA (L := L) s))))
        (Z (L.mem s (scA (L.mem s (rhA (L := L) s))))) := by
  obtain ⟨hT, hsc, -⟩ := bxi_rh P.bxi h0
  obtain ⟨⟨Q, Rq, hq⟩, hb, -, -, -⟩ := P.bxi
  have hrel := hq.release _ hq.cur
  have hd : L.mem s (rhA (L := L) s) = (Rq (L.cpu s)).headD 0#u64 := hrel.head
  have hm : L.mem s (rhA (L := L) s) ∈ Rq (L.cpu s) := by
    cases hl : Rq (L.cpu s) with
    | nil => rw [hl] at hd; exact absurd hd h0
    | cons r rs => rw [hl] at hd; rw [hd]; simp
  have haff := hq.inR _ hq.cur _ hm
  have hne := hb.r _ hT ((hq.released _ hT).2 (by rw [haff]; exact hm))
  exact ⟨hsc, P.scacc hsc ((P.affSc _ hT hne).trans haff)⟩

/-- **`set_vm_root d`'s words are `VmRS` words at the entry state** (`VmRootR`), for a thread `d` of `T` homed on
this core that runs no VCPU, the ASID words readable (`TabRd`) and P1's `AsidOff` at the entry. -/
theorem VmBase.vmRootR (hTab : TabRd (L := L) (VmRS (st := st) K Locks s) s) (hAs : AsidOff (L := L) Ω Sg s)
    {d : U64} (hdT : d ∈ T) (haff : L.mem s (affA d) = L.cpu s) (hrv : L.mem s (runVcpuA d) = 0#u64) :
    VmRootR (L := L) (VmRS (st := st) K Locks s) s d := by
  have hN := P.np
  have hdA := P.tp d hdT
  obtain ⟨⟨Q, Rq, hSQ⟩, -, -, hSg, -⟩ := P.bxi
  have hΩ := hSQ.omega
  have hcC := hSQ.cur
  have hH : ∀ off : U64, 224 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val → VmRS (st := st) K Locks s (fld d off) :=
    fun off h1 h2 h8 hg htm hG => (P.homeOf hdT haff h1 h2 h8 hg htm hG).1
  have hkr : core.num.U64.wrapping_add (L.ksb s) layout.ks.KERNEL_ROOT ∈ Ω :=
    hSg.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
  have hct : (layout.node.CUR_TIME).val < 4288 := by simp [layout.node.CUR_TIME]
  have fT : ∀ off : U64, off.val < 4096 → VmRS (st := st) K Locks s (fld d off) →
      Aligned (fld d off) ∧ VmRS (st := st) K Locks s (fld d off) ∧
        ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ fld d off :=
    fun off h2 hr => ⟨hr.1, hr, fun o ho => node_ne_field hN ho hdT hdA h2⟩
  have fΩ : ∀ b ∈ Ω, VmRS (st := st) K Locks s b →
      Aligned b ∧ VmRS (st := st) K Locks s b ∧ ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b :=
    fun b hb hr => ⟨hr.1, hr, fun o ho e => out_ne_node (hΩ b hb) hcC hN ho (congrArg UScalar.val e)⟩
  have hRd : ∀ b, VmRdW (L := L) s d b → Aligned b ∧ VmRS (st := st) K Locks s b ∧
      (∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b) := by
    have hv8 : core.num.U64.wrapping_add (vtA d) 8#u64 = fld d 40#u64 := by
      rw [vtA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
    have hh8 : core.num.U64.wrapping_add (hvA d) 8#u64 = fld d 200#u64 := by
      rw [hvA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
    have hvt := P.tslot hdT (Locks := Locks) (slot_vt d) (by simp [layout.tcb.SLOT_VTABLE])
    -- (224 ruling) slot 6 (`SLOT_HIGH_VSPACE`, TCB offsets 192–223) is a capability slot, read as `VTABLE`'s
    have hhv := P.tslot hdT (Locks := Locks) (slot_hv d) (by simp [layout.tcb.SLOT_HIGH_VSPACE])
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact fT 3664#u64 (by simp) (P.gate (off := 3664#u64) hdT (by simp) (by simp) (by simp) (by simp [GateField]))
    · have h1 := hvt.1
      rw [vtA_eq] at h1 ⊢
      exact fT 32#u64 (by simp) h1
    · have h1 := hvt.2
      rw [hv8] at h1 ⊢
      exact fT 40#u64 (by simp) h1
    · have h1 := hhv.1
      rw [hvA_eq] at h1 ⊢
      exact fT 192#u64 (by simp) h1
    · have h1 := hhv.2
      rw [hh8] at h1 ⊢
      exact fT 200#u64 (by simp) h1
    · unfold krA
      exact fΩ _ hkr (P.ksw (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT]))
    · rw [stA_eq]
      exact fT 3328#u64 (by simp) (hH 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) (by simp [GField]))
    · exact fT 3672#u64 (by simp) (hH 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) (by simp [GField]))
    · exact fΩ _ (hAs hi hhi).1 (hTab hi hhi).1
    · exact fΩ _ ((hAs hi hhi).2.2 hne0 lo hlo).1 ((hTab hi hhi).2 lo hlo hne0)
  exact vmRootR_of hrv ⟨nodeAt_aligned hN hct (by simp [layout.node.CUR_TIME]),
    fun b hb => (hRd b hb).2.2 _ hct⟩ fun b hb => ⟨(hRd b hb).1, (hRd b hb).2.1⟩

end

end

end Fl4ProofsA64.P2.PathObl
