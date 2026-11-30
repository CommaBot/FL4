-- GENERATED from Fl4Proofs/P2/InvPmDec.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 11): `pr`, `dec`, `ra`, `ro` of the PageMap slot, proved

The PageMap slot family (`P2/InvPmLP.lean`) took the pruning fact `pr` [J] and the decline obligations `dec`, `ra`,
`ro` [W] at `Pre := SlJAt ∧ PmQ ∧ GateEp`. Here they are theorems, at the start fact narrowed by the plan's lookup:

* **`PmQF`** `= PmQ ∧ InvLk` (the plan's slot is the slot the `CAP` register names, as invj's / stpost's
  `InvQF`): the glue's `localinv.plan` supplies it (`pmQF_of_plan`, from stpost's `planD_of_plan` /
  `invLk_of_plan`), so the narrowing is satisfiable at every planned entry; `PmPreF` = `SlJAt ∧ PmQF ∧ GateEp`.
  Without the lookup `p.slot ∈ K.slots` is not known, and the cap words at `p.slot` need not be readable.
* **The layout device `KLayoutP.ptU K`**: `K`'s base layout with the PTE words added to its user set (as gen 4's
  `KLayoutP.pteU`). `region` / `own` / `cls` / `ko` do not read `user`, so `IoPre` carries over (`IoPre.ptU`; the
  user clause of `IoLay` holds for the PTE words by the reachability convention's filters, `GateEp.pte`), and
  `IoRS (ptU K) s ⊆ PmRS K s` (`pmRS_of_ptU`, with `K.vcpus = ∅`). An alternative over `PmRS` is one over
  `IoRS (ptU K)` (`alt_ptU`). So the CNode-arm lemmas (stpost / hpzg: `inv_alt_not_acc`, `inv_ra_dec`,
  `inv_dec_guardRS`, `IoPre.lockSlot`, …) apply at `ptU K` unchanged: the words they read are no PTE words.
* `pm_core`: the arm's facts at the entry (the Frame cap at `p.slot`, `p.slot ∈ K.slots`, the label, the slot's
  lock, the seen words `MapW p.slot`); `pm_seen` (the seen words are in `IoRS (ptU K)`, the slot locked:
  `slJAt_slot0`, no premise);
* `invTailPm_eq`, `hil_eq_Pm`: the body is `invBodyPmG` when the label is `ARMPageMap` and the cap read at
  `p.slot` after the prefix is a Frame cap;
* **`pm_prune`** (`PmPrune`, was [J] `pr`), **`pm_isProgOn`**, **`pm_dec`** (`PmDecW`, was [W] `dec`), **`pm_ra`**
  (`PmRaW`, was [W] `ra`), **`pm_ro`** (`PmRoW` of `R.invBodyPmG`, was [W] `ro`).

Premises: `hA` (P0 Arch totality) only. No existing statement changes.

AArch64 copy (P2-A64I gen 5, `xtask/scripts/port_p2_a64.py`): `SlJAt` is the P2 structure `InvJA` ([J], `P2/InvJA.lean`),
`IoLay` AArch64's `VmLayA`; rule 8 (a bound guest's registers are its VCPU's lock's) makes x86_64's
`pmRS_of_ptU` / `alt_ptU` false for another bound thread's registers, so `pmRS_of_ptUS` adds `¬ Special` and
**`pm_prune`** reads the alternative only on node / slot words and the caller's `MSG_INFO` (`P2/InvPmUb.lean`;
the caller unbound by `GateEp`'s [P] `CurUnbound`). `alt_ptU`, `pm_dec`, `pm_ra`, `pm_ro` are not ported (they use the whole
alternative at `IoRS (ptU K)`): `PmDecW` / `PmRaW` / `PmRoW` stay [W] on AArch64. Other deltas are marked `-- a64:`.
Gen 12 (Architect 05:53Z, in place): `GateEp` carries no `K.vcpus = ∅` (`GateEp.nv` is not ported); `pm_prune` /
`pm_isProgOn` take [J] `hK` (the node / slot / `MSG_INFO` words are no `Special` words at `nsK_of hK.base`).

AArch64 copy (P2-A64I gen 4 rules): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvPmLP
import Fl4ProofsA64.P2.InvSeen  -- a64: x86_64 P2.InvHuf
import Fl4ProofsA64.P2.InvDelEntB  -- a64: x86_64 P2.InvOnce
import Fl4ProofsA64.P2.InvPrune  -- a64: `slot_cap_nar` (x86_64 via InvOnce)
import Fl4ProofsA64.P2.InvBlk  -- a64: `wadd_zero` (x86_64 via InvOnce)
import Fl4ProofsA64.P2.AccessIoDecl  -- a64: `prefix_slot` (x86_64 via InvOnce)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.OwnMap (KLayout InW region own GateField TimerField)
open Fl4ProofsA64.P2.E2E (Once ReadOnce StartAt SP)

noncomputable section

/-! ## The narrowed start fact -/

section q
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The PageMap entry facts with the plan's lookup**: `PmQ ∧ InvLk` (module docstring). -/
def PmQF (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64)
    (s : S) : Prop :=
  PmQ st Cs Ω Sg Ac Locks p K m s ∧ InvLk st p s

/-- The PageMap path's narrowed `Pre`. -/
def PmPreF (st : machine.Store S) [L : LawfulStore st] (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop)
    (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64) (s : S) : Prop :=
  InvJA (L := L) K.toKLayout s ∧ PmQF st Cs Ω Sg Ac Locks p K m s ∧ GateEp st K s

/-- **`PmQF` from the glue's plan** (satisfiability of the narrowing): what `localinv.plan` returned at the entry
gives `InvPlanD` and `InvLk`. -/
theorem pmQF_of_plan {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} {s : S} {n : I64} (hp : localinv.plan st s n = ok (some p))
    (hI : IoQ st Cs Ω Sg Ac K.toKLayout m s) (harm : PmArm st s)
    (hlk : ∀ (i : Nat) (x : U64), i < p.n.val → p.locks.val[i]? = some x → Locks s x) :
    PmQF st Cs Ω Sg Ac Locks p K m s :=
  ⟨⟨hI, planD_of_plan hp, harm, hlk⟩, invLk_of_plan hp⟩

end q

/-! ## The layout device: the PTE words as user words -/

/-- `K`'s base layout with the PTE words added to the user set (module docstring). -/
def _root_.Fl4ProofsA64.P2.OwnMapP.KLayoutP.ptU (K : KLayoutP) : KLayout :=
  { K.toKLayout with user := K.user ∪ K.ptes }

section dev
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutP}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {s s' : S}

theorem own_ptU : own K.ptU = own K.toKLayout := rfl
theorem cls_ptU : OwnMap.cls K.ptU = OwnMap.cls K.toKLayout := rfl
theorem ko_ptU : OwnMap.ko K.ptU = OwnMap.ko K.toKLayout := rfl

/-- What the reachability convention says of a PTE word. -/
theorem GateEp.pte (h : GateEp st K s) {e : U64} (he : e ∈ K.ptes) :
    region K.toKLayout e = .none ∧ Aligned e ∧ e ∉ K.user ∧
      ∀ o : U64, o.val < 223488 → e ≠ core.num.U64.wrapping_add K.ksb o := by
  obtain ⟨-, m1, hp, -⟩ := h  -- a64: `CurUnbound` first; no `K.vcpus = ∅` (gen 12)
  rw [hp] at he
  exact ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.2⟩

-- a64: not ported: GateEp.nv (gen 12: `GateEp` carries no `K.vcpus = ∅`)

/-- `IoLay` carries over to `ptU K`. -/
theorem ioLay_ptU (hL : VmLayA K.toKLayout) (h : GateEp st K s) : VmLayA K.ptU where  -- a64: `VmLayA`
  node := hL.node
  tcbw := hL.tcbw
  epw := hL.epw
  rpw := hL.rpw
  slot8 := hL.slot8
  tcbA := hL.tcbA
  slotw := hL.slotw
  slotf := hL.slotf
  tslot := hL.tslot
  ks := hL.ks
  ksf := hL.ksf
  scw := hL.scw
  user := by
    intro b hb
    rcases hb with hb | hb
    · exact hL.user b hb
    · obtain ⟨hr, -, -, hk⟩ := h.pte hb
      refine ⟨hr, ?_⟩
      rintro ⟨h1, h2⟩
      change K.ksb.val ≤ b.val at h1
      change b.val < K.ksb.val + 223488 at h2
      have kf := hL.ksf.2
      change K.ksb.val + 223488 ≤ 2 ^ 64 at kf
      have hbb : b.val < 2 ^ 64 := b.hBounds
      have hkb : K.ksb.val < 2 ^ 64 := K.ksb.hBounds
      have e1 : (core.num.U64.wrapping_sub b K.ksb).val = b.val - K.ksb.val := by
        rw [core.num.U64.wrapping_sub_val_eq]; simp [U64.size, U64.numBits] <;> omega
      refine hk _ (by rw [e1]; omega) (UScalar.eq_of_val_eq ?_)
      rw [core.num.U64.wrapping_add_val_eq, e1]; simp [U64.size, U64.numBits] <;> omega

/-- **`IoPre` carries over to `ptU K`.** -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.ptU (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (h : GateEp st K s) :
    IoPre st K.ptU T Cs Ω H Sg Rp Scs Nt Z Ac s :=
  ⟨P.bxi, P.csc, P.hcsc, P.run, ioLay_ptU P.lay h, P.kb, P.nc, P.hT, P.hSc, P.curAff, P.cscCore, P.affSc,
    P.tmc, P.walk, P.fin⟩

/-- (a64) **`IoRS (ptU K) ⊆ PmRS K` off the `Special` words** (x86_64 `pmRS_of_ptU`: rule 7 only, void at
`K.vcpus = ∅`; AArch64's rule 8 owns a bound guest's registers by its VCPU's lock). -/
theorem pmRS_of_ptUS {x : U64} (hx : IoRS (st := st) K.ptU Locks s x) (hns : ¬ OwnMapV.Special K.toKLayoutV x) :
    PmRS st K Locks s x := by
  obtain ⟨ha, hu, hr⟩ := hx
  rw [own_ptU] at hr
  exact ⟨ha, fun h' => hu (Or.inl h'), rpermP_of_V (fun hp => hu (Or.inr hp)) (rpermV_of_own hns hr)⟩

-- a64: not ported: alt_ptU (the whole alternative at `IoRS (ptU K)`, false under rule 8)

end dev

/-! ## The arm's facts at the entry -/

section core
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
  {s : S}

/-- **The PageMap arm's facts at the entry** from `PmQF`. -/
theorem pm_core (hq : PmQF st Cs Ω Sg Ac Locks p K μ s) :
    ∃ (fp rt asid va : U64) (mp : Bool),
      obj.Slot.cap st p.slot s = ok (.Frame fp .Small rt false mp false asid va) ∧ p.slot ∈ K.slots ∧
      (∀ info, msg.msg_info st s (L.curW s) = ok info →
        info.label = fl4_abi.label.ARMPageMap ∧ ¬ info.length < 3#u64) ∧
      (p.slot ≠ 0#u64 → Locks s p.slot) ∧ (∀ x, SeenW p x → MapW p.slot x) := by
  obtain ⟨⟨⟨PE, -⟩, ⟨t, info, ex, et, ei, hpw⟩, harm, hlk⟩, ⟨x, hx, hxs⟩⟩ := hq
  have ht : t = L.curW s := ok_inj_ff (et.symm.trans (cur_thread_ok s))
  subst ht
  obtain ⟨hlbl, -⟩ := harm _ _ (cur_thread_ok s) ei
  rw [hlbl] at hpw
  obtain ⟨fp, rt, asid0, va, root, rasid, mp, x0, e, hcap, -, -, -, -, hHd, -, hSn⟩ := plan_with_mapF hpw
  obtain ⟨C, hroot, hcl, hC⟩ := PE.walk
  obtain ⟨q0, r0, m0, y0, hq0, hm0, hs0⟩ := lookup_slot_cn hroot hcl hx
  refine ⟨fp, rt, asid0, va, mp, hcap, ?_, fun info' hi => harm _ info' (cur_thread_ok s) hi,
    fun hd => (fun ⟨j, hj, hy⟩ => hlk j _ hj hy) (hHd hd), ?_⟩
  · rw [← hxs, hs0]; exact (hC q0 r0 m0 y0 hq0 hm0).1
  · intro w ⟨i, q, hi, hiM, hidx, hq⟩
    have hM : localinv.MAX_LOCKS.val = 4 := maxLocks_val
    have hiv : i.val < 4 := by have : i.val < localinv.MAX_LOCKS.val := hiM; omega
    have hlen : p.seen.val.length = 4 := by simp
    have hl : i.val < p.seen.length := by simp only [Aeneas.Std.Array.length]; omega
    rw [eq_of_spec_fd (Aeneas.Std.Array.index_usize_spec p.seen i hl)] at hidx
    have e := ok_inj_ff hidx
    subst e hq
    exact hSn i.val (by omega) hi

variable {T Rp Scs Nt : Set U64} {H : Heap} {Z : U64 → Nat}

/-- **The plan's slot words are readable at `ptU K`**: the slot is a capability slot locked by the glue. -/
theorem pm_slotRS (hJ : InvJA (L := L) K.toKLayout s) (hq : PmQF st Cs Ω Sg Ac Locks p K μ s)
    (P : IoPre st K.ptU T Cs Ω H Sg Rp Scs Nt Z Ac s) {o : U64} (ho : o.val < 32) (h8 : o.val % 8 = 0) :
    IoRS (st := st) K.ptU Locks s (core.num.U64.wrapping_add p.slot o) := by
  obtain ⟨-, -, -, -, -, -, hsl, -, hlk, -⟩ := pm_core hq
  have h0 : p.slot ≠ 0#u64 := fun e => hJ.slots0 (e ▸ hsl)  -- a64: `InvJA.slots0`
  exact (P.lockSlot (p := p.slot) hsl (hlk h0) ho h8).1

/-- **The plan's seen words are readable at `ptU K`** (no premise). -/
theorem pm_seen (hJ : InvJA (L := L) K.toKLayout s) (hq : PmQF st Cs Ω Sg Ac Locks p K μ s)
    (P : IoPre st K.ptU T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    ∀ x, SeenW p x → IoRS (st := st) K.ptU Locks s x := by
  intro x hx
  obtain ⟨-, -, -, -, -, -, -, -, -, hSn⟩ := pm_core hq
  rcases hSn x hx with rfl | rfl
  · exact pm_slotRS hJ hq P (by simp [layout.cte.CAP0]) (by simp [layout.cte.CAP0])
  · exact pm_slotRS hJ hq P (by simp [layout.cte.CAP1]) (by simp [layout.cte.CAP1])

end core

/-! ## The body is the pruned one (`pr`) -/

section eqs
variable {S : Type}

/-- **`invTail` is `invTailPmG`** when the label is `ARMPageMap` and every cap read at the plan's slot after the
prefix is a Frame cap. -/
theorem invTailPm_eq {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (t : U64)
    (info : msginfo.MessageInfo) (p : localinv.Plan) (hlbl : info.label = fl4_abi.label.ARMPageMap)
    (hcap : ∀ i2 s1 s2 a1 c, obj.Tcb.set_reg m t s layout.reg.FAULT_IP i2 = ok s1 →
      sched.update_timestamp m ar s1 a = ok (s2, a1) → obj.Slot.cap m p.slot s2 = ok c →
      ∃ x1 x2 x3 x4 x5 x6 x7 x8, c = .Frame x1 x2 x3 x4 x5 x6 x7 x8) :
    invTail m ar s a t info p = invTailPmG m ar s a t info p := by
  unfold invTail invTailPmG
  refine bind_guard_congr rfl fun b _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine bind_guard_congr rfl fun next _ => ?_
  refine bind_guard_congr rfl fun i2 _ => ?_
  refine bind_guard_congr rfl fun s1 hs1 => ?_
  refine bind_guard_congr rfl fun ⟨s2, a1⟩ hu => ?_
  refine bind_guard_congr rfl fun csc _ => ?_
  refine bind_guard_congr rfl fun i3 _ => ?_
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine bind_guard_congr rfl fun i4 _ => ?_
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine bind_guard_congr rfl fun i5 _ => ?_
  refine bind_guard_congr rfl fun b1 _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine bind_guard_congr rfl fun b2 _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine bind_guard_congr rfl fun b3 _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine bind_guard_congr rfl fun buf _ => ?_
  refine bind_guard_congr rfl fun len _ => ?_
  refine bind_guard_congr rfl fun cap hc => ?_
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := hcap i2 s1 s2 a1 cap hs1 hu hc
  rw [hlbl, decInv_eq_Pm]
  rfl

/-- **The body is `invBodyPmG`** when the label read is `ARMPageMap` and every cap read at the plan's slot after
the prefix is a Frame cap. -/
theorem hil_eq_Pm {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (number : I64)
    (p : localinv.Plan)
    (hlbl : ∀ t info, sched.cur_thread m s = ok t → msg.msg_info m s t = ok info →
      info.label = fl4_abi.label.ARMPageMap)
    (hcap : ∀ t i2 s1 s2 a1 c, sched.cur_thread m s = ok t →
      obj.Tcb.set_reg m t s layout.reg.FAULT_IP i2 = ok s1 →
      sched.update_timestamp m ar s1 a = ok (s2, a1) → obj.Slot.cap m p.slot s2 = ok c →
      ∃ x1 x2 x3 x4 x5 x6 x7 x8, c = .Frame x1 x2 x3 x4 x5 x6 x7 x8) :
    syscall.handle_invocation_local m ar s a number p = invBodyPmG m ar s a number p := by
  rw [handle_invocation_local_eq]
  unfold invBodyPmG
  refine bind_guard_congr rfl fun t ht => ?_
  refine bind_guard_congr rfl fun info hi => ?_
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine bind_guard_congr rfl fun i _ => ?_
  refine bind_guard_congr rfl fun i1 _ => ?_
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact invTailPm_eq m ar s a t info p (hlbl t info ht hi) (hcap t · · · · · ht)

end eqs

section nar
variable {S : Type} {st m : machine.Store S}

/-- On a store narrowing `st`, the message info reads as on `st` or fails. -/
theorem msg_info_nar (N : Narrow st m) (s : S) (t : U64) :
    Nar (msg.msg_info m s t) (msg.msg_info st s t) := by
  unfold msg.msg_info obj.Tcb.reg
  nar_walk N

end nar

section prune
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **`pr` of the PageMap slot**: on every store narrowing `st`, from every `PmPreF` state and every alternative of
one, the body is `invBodyPmG` (no premise beyond `hA`). -/
theorem pm_prune (hA : P0.ArchTotal ar) (hK : RegionOKP K) (number : I64) :  -- a64: [J] `hK`
    PmPrune st ar number p K Locks μ (PmPreF st Cs Ω Sg Ac Locks p K μ) := by
  intro m N s' hG a
  obtain ⟨s, ⟨hJ, hq, hE⟩, Al0⟩ := hG
  have P := hq.1.1.1.ptU hE
  have P0' := hq.1.1.1
  -- a64: rule 8: the alternative is read only off the `Special` words (x86_64 `alt_ptU`)
  have hrd : ∀ x, IoRS (st := st) K.ptU Locks s x → ¬ OwnMapV.Special K.toKLayoutV x → L.mem s' x = L.mem s x :=
    fun x hx hns => Al0.read x (pmRS_of_ptUS hx hns)
  obtain ⟨x1, x2, x3, x4, x5, hcs, hsl, harm, -, -⟩ := pm_core hq
  have G : Ag st (fun x => IoRS (st := st) K.ptU Locks s x ∧ ¬ OwnMapV.Special K.toKLayoutV x) s s' :=
    ⟨Al0.ksb, Al0.cpu, fun x hx => hrd x hx.1 hx.2⟩
  have nC := (P.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD])).1
  have nC' := P0'.node_nsN (nsK_of hK.base) (o := layout.node.CUR_THREAD) (by simp [layout.node.CUR_THREAD])  -- a64
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]; exact G.m _ ⟨nC, nC'⟩
  have hN' : NodePlaced st K.toKLayout.heap.tcbs s' (L.cpu s') := by rw [Al0.cpu]; exact P.np.ksb Al0.ksb
  have hcT' : L.curW s' ∈ K.toKLayout.heap.tcbs := by rw [hcur]; exact P.cT
  -- the cap words at `p.slot` are readable, so the cap at the alternative is the entry's Frame cap
  have h8 := P.lay.slot8 _ hsl
  have hf := P.lay.slotf _ hsl  -- a64: `VmLayA` splits x86_64 `slot8`
  have r0 : IoRS (st := st) K.ptU Locks s p.slot := by
    have := pm_slotRS hJ hq P (o := 0#u64) (by simp) (by simp)
    rwa [wadd_zero hf] at this
  have r8 := pm_slotRS hJ hq P (o := 8#u64) (by simp) (by simp)
  have hv8 : (core.num.U64.wrapping_add p.slot 8#u64).val = p.slot.val + 8 := by  -- a64: for `slot_ns`
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hcs' : obj.Slot.cap st p.slot s' = ok (.Frame x1 .Small x2 false x5 false x3 x4) := by
    rw [← hcs]
    unfold obj.Slot.cap
    rw [L.read_pair_eq, L.read_pair_eq,
      hrd _ r0 (P0'.slot_nsN (nsK_of hK.base) hsl ⟨le_refl _, by omega⟩),
      hrd _ r8 (P0'.slot_nsN (nsK_of hK.base) hsl ⟨by omega, by omega⟩)]  -- a64: off the `Special` words
  have hv : (core.num.U64.wrapping_add p.slot 8#u64).val = p.slot.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have et : ∀ t, sched.cur_thread m s' = ok t → t = L.curW s' := fun t ht => by
    have := (cur_thread_nar N s').ok_eq ht
    rw [cur_thread_ok] at this
    exact (ok_inj_ff this).symm
  refine hil_eq_Pm m ar s' a number p (fun t info ht hi => ?_) fun t i2 s1 s2 a1 c ht hs1 hu hc => ?_
  · obtain rfl := et t ht
    have hi' := (msg_info_nar N s' _).ok_eq hi
    have emi : msg.msg_info st s (L.curW s) = ok info := by
      unfold msg.msg_info at hi' ⊢
      rw [reg_ok] at hi' ⊢
      rw [hcur, G.m _ ⟨(P.reg (Locks := Locks) (by simp [layout.reg.MSG_INFO])).1,
        P0'.reg_nsN (nsK_of hK.base) hE.ub (by simp [layout.reg.MSG_INFO])⟩] at hi'  -- a64: the caller is unbound
      exact hi'
    exact (harm info emi).1
  obtain rfl := et t ht
  have es1 := (set_reg_nar N _ s' _ i2).ok_eq hs1
  have eu := (update_timestamp_nar N ar s1 a).ok_eq hu
  have ec := (slot_cap_nar N _ s2).ok_eq hc
  have w := prefix_writes ar hA P.tp hN' hcT' es1 eu
  have np : ∀ b, InW p.slot 32 b → Aligned b → L.mem s2 b = L.mem s' b := by
    intro b hb ha
    obtain ⟨p1, p2, p3⟩ := prefix_slot P hsl hb
    refine w.2.2 _ ha ?_
    rintro (⟨K', hK', e⟩ | e | e)
    · obtain ⟨k, hk, e2⟩ := regA_eq P.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
      have ek : K' = k := UScalar.eq_of_val_eq (by rw [hK', hk]; simp [layout.reg.FAULT_IP])
      exact p1 (by rw [e2, e, hcur, ek])
    · exact p2 (e.trans (G.node _))
    · exact p3 (e.trans (G.node _))
  have sk : obj.Slot.cap st p.slot s2 = obj.Slot.cap st p.slot s' := by
    unfold obj.Slot.cap
    rw [L.read_pair_eq, L.read_pair_eq, np p.slot ⟨le_refl _, by omega⟩ h8,
      np _ ⟨by omega, by omega⟩ (by unfold Aligned; omega)]
  rw [sk, hcs'] at ec
  exact ⟨_, _, _, _, _, _, _, _, (ok_inj_ff ec).symm⟩

/-- **The relativised program premise of the PageMap path**: the tree `R.invBodyPmG` (no premise beyond `hA`). -/
theorem pm_isProgOn (hA : P0.ArchTotal ar) (hK : RegionOKP K) (number : I64) :  -- a64: [J] `hK`
    IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st (PmPreF st Cs Ω Sg Ac Locks p K μ) (PmRS st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout μ) (· ∈ K.user)) (R.invBodyPmG number p) :=
  fun m N s' hG a => (pm_prune hA hK number m N s' hG a).trans
    (congrFun (congrFun (pm_isProg S number p A ar m) s') a)

/-! ## The declines (`dec`, `ra`, `ro`) -/

-- a64: not ported: pm_dec (the whole alternative at `IoRS (ptU K)`, false under rule 8)

-- a64: not ported: pm_ra (the whole alternative at `IoRS (ptU K)`, false under rule 8)

-- a64: not ported: pm_ro (the whole alternative at `IoRS (ptU K)`, false under rule 8)

end prune

end
end Fl4ProofsA64.P2.E2EP
