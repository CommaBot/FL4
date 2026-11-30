-- GENERATED from Fl4Proofs/P2/InvPmDec.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line P2-A64I, generation 6): `dec`, `ra`, `ro` of the AArch64 PageMap slot (x86_64 pte gen 11)

Generated from x86_64's `P2/InvPmDec.lean` (`alt_ptU`, `pm_dec`, `pm_ra`, `pm_ro`; the rest of that module is AArch64
`P2/InvPmDec.lean`). x86_64 reads the declining run's alternative through the whole `IoRS (ptU K)` (`alt_ptU`), which
AArch64's rule 8 breaks (another bound thread's registers are `own`-readable but owned by its VCPU's lock under
`ownV`). Here the declines go through the region-tagged read set with the rule-8 tag (`P2/InvDelPteIoR.lean`,
`P2/IoRSRA.lean`): the declining path reads the caller's registers only (unbound: `GateEp`'s [P] `CurUnbound`), other
TCBs' non-register fields, node, kernel-global, SC and slot words, and no VCPU word.

* **`pmRS_of_ptUR`**: `IoRSR (ptU K) s ⊆ PmRS K s` at a `GateEp` state (`notSpecial_of_noGuestO`, `pmRS_of_ptUS`);
* **`alt_ptUR`**: an alternative over `PmRS K` is one over `IoRSR (ptU K)`;
* `pm_seenR`: the plan's seen words are in `IoRSR (ptU K)` (`IoPre.lockSlotR`);
* **`pm_dec`** (`PmDecW`), **`pm_ra`** (`PmRaW`), **`pm_ro`** (`PmRoW` of `R.invBodyPmG`): x86_64's proofs over
  `inv_alt_not_accR`, `inv_ra_decR`, `inv_dec_guardRSR` (`P2/InvDelPteDecR.lean`, `P2/InvDelPteRaR.lean`). `pm_dec`
  takes [J] `hK : RegionOKP K`: its `mguard` conjunct lifts the declined prefix writes to `ownV` by
  `stepOKV_of_stepOK` at `hK.base` (x86_64 used `regionOKV_of_empty`, i.e. `K.vcpus = ∅`; VCPUs stay allowed here).

Premises: `hA`; `pm_dec` also [J] `hK`. AArch64 copy (`xtask/scripts/port_p2_a64.py`): other deltas are marked
`-- a64:`. Gen 12 (Architect 05:53Z, in place): `pmRS_of_ptUR` holds with VCPUs (no `K.vcpus = ∅`) at [J] `hK`
(a VCPU word is region `.none`) and [J] `hks : VcKsA` (no VCPU word among the kernel globals), so `alt_ptUR`,
`pm_dec`, `pm_ra`, `pm_ro` take `hK` and `hks`.
-/
import Fl4ProofsA64.P2.InvPmDec
import Fl4ProofsA64.P2.InvDelPteRaR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.OwnMap (KLayout InW region own GateField TimerField)
open Fl4ProofsA64.P2.E2E (Once ReadOnce StartAt SP)

noncomputable section

/-! ## The narrowed start fact -/

section q
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: in P2/InvPmDec.lean: PmQF

-- a64: in P2/InvPmDec.lean: PmPreF

-- a64: in P2/InvPmDec.lean: pmQF_of_plan

end q

/-! ## The layout device: the PTE words as user words -/

-- a64: in P2/InvPmDec.lean: _root_.Fl4ProofsA64.P2.OwnMapP.KLayoutP.ptU

section dev
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutP}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {s s' : S}

-- a64: in P2/InvPmDec.lean: own_ptU, cls_ptU, ko_ptU

-- a64: in P2/InvPmDec.lean: GateEp.pte

-- a64: not ported: GateEp.nv (gen 12: `GateEp` carries no `K.vcpus = ∅`)

-- a64: in P2/InvPmDec.lean: ioLay_ptU

-- a64: in P2/InvPmDec.lean: _root_.Fl4ProofsA64.P2.PathObl.IoPre.ptU

-- a64: not ported pmRS_of_ptU (false under rule 8: `pmRS_of_ptUS`, `pmRS_of_ptUR`)

/-- (a64) **`IoRSR (ptU K) ⊆ PmRS K`** at a state with the epoch data: a tagged word is no `Special` word for the
unbound caller (x86_64 `pmRS_of_ptU` over `IoRS`); gen 12: with VCPUs, at the rule-7 layout ([J] `hK`: a VCPU word is
region `.none`) and the [J] `VcKsA` (no VCPU word among the kernel globals). -/
theorem pmRS_of_ptUR (hK : RegionOKP K) (hks : VcKsA K.toKLayoutV) (h : GateEp st K s) {x : U64}
    (hx : IoRSR st K.ptU Locks s x) : PmRS st K Locks s x := by
  refine pmRS_of_ptUS hx.1 (notSpecial_of_noGuestO ?_ h.ub hx.2.2)
  rcases hx.2.1 with hr | ⟨o, ho, ex⟩
  · exact fun ⟨v, hv⟩ => hr (hK.base.none v x hv)
  · exact hks.ks_not hx.1.1 ho ex

/-- **An alternative over `PmRS K` is one over `IoRSR (ptU K)`** (a64: x86_64 `alt_ptU` over `IoRS`). -/
theorem alt_ptUR (hK : RegionOKP K) (hks : VcKsA K.toKLayoutV) (h : GateEp st K s)
    (Al : Alt st (PmRS st K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) s s') :
    Alt st (IoRSR st K.ptU Locks s) (OwnMap.cls K.ptU) (OwnMap.ko K.ptU m0) (· ∈ K.ptU.user) s s' := by
  refine ⟨Al.cpu, Al.ksb, Al.masks, fun x hx => Al.read x (pmRS_of_ptUR hK hks h hx), fun x _ hu hk => ?_⟩
  rw [cls_ptU]
  by_cases hp : PmRS st K Locks s x
  · rw [Al.read x hp]
  · rw [ko_ptU] at hk
    exact Al.clsEq x hp (fun h' => hu (Or.inl h')) hk

end dev

/-! ## The arm's facts at the entry -/

section core
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
  {s : S}

-- a64: in P2/InvPmDec.lean: pm_core

variable {T Rp Scs Nt : Set U64} {H : Heap} {Z : U64 → Nat}

-- a64: in P2/InvPmDec.lean: pm_slotRS

-- a64: in P2/InvPmDec.lean: pm_seen

/-- (a64) **The plan's seen words are in `IoRSR (ptU K)`** (`pm_seen` over the tagged read set; no premise). -/
theorem pm_seenR (hJ : InvJA (L := L) K.toKLayout s) (hq : PmQF st Cs Ω Sg Ac Locks p K μ s)
    (P : IoPre st K.ptU T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    ∀ x, SeenW p x → IoRSR st K.ptU Locks s x := by
  intro x hx
  obtain ⟨-, -, -, -, -, -, hsl, -, hlk, hSn⟩ := pm_core hq
  have h0 : p.slot ≠ 0#u64 := fun e => hJ.slots0 (e ▸ hsl)
  rcases hSn x hx with rfl | rfl
  · exact P.lockSlotR hsl (hlk h0) (by simp [layout.cte.CAP0]) (by simp [layout.cte.CAP0])
  · exact P.lockSlotR hsl (hlk h0) (by simp [layout.cte.CAP1]) (by simp [layout.cte.CAP1])

end core

/-! ## The body is the pruned one (`pr`) -/

section eqs
variable {S : Type}

-- a64: in P2/InvPmDec.lean: invTailPm_eq

-- a64: in P2/InvPmDec.lean: hil_eq_Pm

end eqs

section nar
variable {S : Type} {st m : machine.Store S}

-- a64: in P2/InvPmDec.lean: msg_info_nar

end nar

section prune
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

-- a64: in P2/InvPmDec.lean: pm_prune

-- a64: in P2/InvPmDec.lean: pm_isProgOn

/-! ## The declines (`dec`, `ra`, `ro`) -/

/-- **`dec` of the PageMap slot** (`PmDecW`; a64: [J] `hK`, the layout facts of `mguard`'s lift). -/
theorem pm_dec (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hks : VcKsA K.toKLayoutV) (number : I64) :  -- a64: [J] `hK`, `hks`
    PmDecW st ar number p K Locks μ (PmPreF st Cs Ω Sg Ac Locks p K μ) := by
  intro s a r hE h hr s' r' Al0 h'
  obtain ⟨hJ, hq, hG⟩ := hE
  have P0' := hq.1.1.1
  have P := P0'.ptU hG
  have Al := alt_ptUR hK hks hG Al0
  have hSeen := pm_seenR hJ hq P
  have G : Ag st (IoRSR st K.ptU Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have nC := (P.ndR (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD])).1
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]; exact G.m _ nC
  have hpre : ∀ b, (b = regA (L.curW s') layout.reg.FAULT_IP ∨
      b = L.nodeAt s' (L.cpu s') layout.node.CUR_TIME ∨ b = L.nodeAt s' (L.cpu s') layout.node.CONSUMED) →
      IoDS (st := st) s b := by
    intro b hb
    rw [hcur, G.node, G.node] at hb
    exact hb
  have hn : r'.1 ≠ true := by
    obtain ⟨b, z, c⟩ := r'
    intro hb
    change b = true at hb
    subst hb
    exact inv_alt_not_accR hA P hSeen Al h hr h'
  refine ⟨hn, ?_, ?_⟩
  · exact handle_inv_dec_m ⟨fun _ _ => guard_read trivial, fun _ _ => guard_read_pair trivial trivial,
      fun _ => rfl, fun _ => rfl⟩ (fun y b v hb _ _ => guard_write (hpre b hb)) h' hn
  · have hR : RdEq st (mguard st (fun x y => StepOK (ownP K) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout μ) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hKV : OwnMapV.RegionOKV K.toKLayoutV := hK.base  -- a64: x86_64 `regionOKV_of_empty` (`K.vcpus = ∅`)
    have hW : PreOK st (mguard st (fun x y => StepOK (ownP K) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout μ) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) s' (L.curW s') := by
      intro y b v hb _ _
      obtain ⟨ha, hs⟩ := IoDS.safe P0' (hpre b hb)
      rw [L.write_eq]
      exact mguard_write (L.write_eq y b v)
        (stepOKP_of_stepOKV (stepOKV_of_stepOK hKV (stepOK_safe (m0 := μ) hJ.regionOK hJ.ioLayA ha hs)))
    exact handle_inv_dec_m hR hW h' hn

/-- **`ra` of the PageMap slot** (`PmRaW`; no premise beyond `hA`). -/
theorem pm_ra (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hks : VcKsA K.toKLayoutV) (number : I64) :  -- a64: [J] `hK`, `hks`
    PmRaW st ar number p K Locks μ (PmPreF st Cs Ω Sg Ac Locks p K μ) := by
  intro s s' a r0 r hE Al0 h0 hr0 h
  obtain ⟨hJ, hq, hG⟩ := hE
  have P := hq.1.1.1.ptU hG
  exact inv_ra_decR hA P (pm_seenR hJ hq P) (alt_ptUR hK hks hG Al0) h0 hr0 h

/-- **`ro` of the PageMap slot** (`PmRoW` of the tree `R.invBodyPmG`; no premise beyond `hA`). -/
theorem pm_ro (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hks : VcKsA K.toKLayoutV) (number : I64) :  -- a64: [J] `hK`, `hks`
    PmRoW st ar number p K Locks μ (R.invBodyPmG number p) (PmPreF st Cs Ω Sg Ac Locks p K μ) := by
  intro s s' a r hE hac Al0 h
  have hp := pm_isProgOn (st := st) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (Locks := Locks) (p := p)
    (K := K) (μ := μ) hA hK number
  obtain ⟨r0, h0⟩ := inv_total (st := st) hA number p s a
  have hr0 : r0.1 ≠ true := by
    obtain ⟨b, z, c⟩ := r0
    intro e
    change b = true at e
    subst e
    exact hac ⟨z, c, h0⟩
  have h' : syscall.handle_invocation_local st ar s' a number p = ok r := by
    rw [inv_hp hp (Narrow.self st) ⟨s, hE, Al0⟩ a]; exact h
  obtain ⟨hJ, hq, hG⟩ := hE
  have P := hq.1.1.1.ptU hG
  have hg := inv_dec_guardRSR hA P (pm_seenR hJ hq P) (alt_ptUR hK hks hG Al0) h0 hr0 h'
  rw [inv_hp hp (Narrow.guard _ _ _) ⟨s, ⟨hJ, hq, hG⟩, Al0⟩ a] at hg
  have hg2 := interp_mono (fun x hx => pmRS_of_ptUR hK hks hG hx) (fun _ _ => trivial) _ (pm_noZero number p) s' a _ hg
  exact once_of_guardG (fun w hw => hw.2.1) _ (pm_noZero number p) ∅ ∅ s' a _ hg2

end prune

end
end Fl4ProofsA64.P2.E2EP
