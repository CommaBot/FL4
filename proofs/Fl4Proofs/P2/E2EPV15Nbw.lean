/-
# P2 (line P2-NBW, generation 3): V15 with a second slot family beside `nativePmKAD` (the thin sum)

`ExecCfg.nativePmKAD B` (P2/E2EPV15AD) has the index `IxV13Pm S`; NBWait has no index there, and adding one changes
`IxV13Pm` and the 21 files that case-split on it. As P2/E2EPV15Pm's `fl4LocV13 ⊕ pmPathsG`, the extension is a sum of
configurations instead:

* **`ExecCfg.sum c1 c2`**: index `ι ⊕ κ`, family `PathsP.sum c1.Fam c2.Fam`, `NoV` / `SF` by cases, `VcpuOK` and
  `AdStep` of `c1` (the layout convention and the walker's A/D step are the base configuration's).
* **`slotOblV15_sum`**: `SlotOblV15 c1 → SlotOblV15 c2 → SlotOblV15 (c1.sum c2)` (each field by cases; on `.inl`
  the field of `c1`, on `.inr` the field of `c2`, verbatim).
* **`insV15V_sum`**: the same for `InsV15V` (mmuAD's A/D-insensitivity of the armed program at every view start).
* **`insV15V_pmKAD_C`**: `InsV15V (nativePmKAD B)` at `P : LocPlatCR`: InsV15Pm's `insV15V_holds` chain on the
  re-based platform (`insV15V_of_NOV_C`, `insV15NOV48V_of_49_C`, `insV15NOV49_of_49S_C`, `insV15NOV49S_of_50`,
  `insV15NOV50_of_51`, `insV15NOV51_of_52_C`, `insV15NOV52_holds`), every lemma used verbatim.
* **`serializable_fl4_V15_pmKADN_C`** (the extended top, beside InsV15Pm's `serializable_fl4_V15_pmKADZ_C`, whose
  statement is untouched): for any second configuration `c2` with `SlotOblV15 c2`, `InsV15V c2` and the base's
  `VcpuOK` / `AdStep`, every `ExecV15C (nativePmKAD B ⊕ c2)` execution that ends with no local run left is
  serializable up to a permutation (`serializable_fl4_V15_adV_C` at the sum; `.inl` by `slotOblV13PmKAD_C` and
  `insV15V_pmKAD_C`).

The NBWait summand (`c2 :=` the NBWait slot) is the hypothesis pair `O2` / `I2`: the NBWait family as a `PathsP`
(AccessNbwLP's `nbw_localPath` lifted to `ownP` through `userV`, as E2EPVX4's I/O port slot), its start fact (with
SlJNbwPre's `nbwPre_of_slJAt` inputs), and its `SlotOblV15` / `InsV15V` (the I/O port slot's `vSafe_ioC` /
`insAP_io_view_C` route) are not yet written (handoff `# P2-NBW gen 3`, remaining list).

Premises: the stated hypotheses only (`O2`, `I2` are hypotheses on the second configuration); no named premise.
New module; no existing statement changed.
-/
import Fl4Proofs.P2.InsV15Pm
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.E2EP
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1 Fl4Proofs.P2 Fl4Proofs.P2.PathObl Fl4Proofs.P2.OwnMapV
  Fl4Proofs.P2.OwnMapP
open Fl4Proofs.P2.E2EV
open Fl4Proofs.P2.E2E (StartAt SP SerStep LocalPath tr masksOf)
open Fl4Proofs.P2.Serial (Owner Cfg Init ArmInv NoLoc RunAll Step PureGlue hwCfg NextH VEq Safe narrowSP)

noncomputable section
open Classical

/-! ## The sum of two configurations -/

/-- (P2-NBW gen 3) **Two configurations side by side** (module docstring). -/
def ExecCfg.sum {S ι κ : Type} (c1 : ExecCfg S ι) (c2 : ExecCfg S κ) : ExecCfg S (ι ⊕ κ) where
  Fam := PathsP.sum c1.Fam c2.Fam
  NoV := Sum.elim c1.NoV c2.NoV
  SF := fun Ch K m hK hU c hs q => Sum.elim (c1.SF Ch K m hK hU c hs q) (c2.SF Ch K m hK hU c hs q)
  VcpuOK := c1.VcpuOK
  AdStep := c1.AdStep

section sum
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] [Fl4Proofs.P1.PlainStore st]
variable {A3 : Type} {arI : machine.Arch A3} {AR : A3 → Fl4Spec.Cr3 → Prop} {MR : A3 → Fl4Spec.MachineState → Prop}
variable {ι κ : Type}

/-- (P2-NBW gen 3) **`SlotOblV15` of a sum** (module docstring). -/
theorem slotOblV15_sum {c1 : ExecCfg S ι} {c2 : ExecCfg S κ} (O1 : SlotOblV15 (L := L) arI AR MR c1)
    (O2 : SlotOblV15 (L := L) arI AR MR c2) : SlotOblV15 (L := L) arI AR MR (c1.sum c2) where
  sf := by
    intro Ch K s hK hU c hs q i hC hE hsf
    rcases i with i | j
    · exact O1.sf Ch K s hK hU c hs q i hC hE hsf
    · exact O2.sf Ch K s hK hU c hs q j hC hE hsf
  vs := by
    intro s K hK hU c k ρ i hM hV hn
    rcases i with i | j
    · exact O1.vs s K hK hU c k ρ i hM hV hn
    · exact O2.vs s K hK hU c k ρ j hM hV hn
  fh := by
    intro Ch s K hK hU c k ρ i hC hE hsf hM hV hn
    rcases i with i | j
    · exact O1.fh Ch s K hK hU c k ρ i hC hE hsf hM hV hn
    · exact O2.fh Ch s K hK hU c k ρ j hC hE hsf hM hV hn

/-- (P2-NBW gen 3) **`InsV15V` of a sum** (module docstring). -/
theorem insV15V_sum {c1 : ExecCfg S ι} {c2 : ExecCfg S κ} (I1 : InsV15V (L := L) arI AR MR c1)
    (I2 : InsV15V (L := L) arI AR MR c2) : InsV15V (L := L) arI AR MR (c1.sum c2) := by
  intro Ch s K E hK hU c k k0 ρ i nv hC J hM hVq hi hk
  rcases i with i | j
  · exact I1 Ch s K E hK hU c k k0 ρ i nv hC J hM hVq hi hk
  · exact I2 Ch s K E hK hU c k k0 ρ j nv hC J hM hVq hi hk

end sum

/-! ## The extended top -/

section top
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] [Fl4Proofs.P1.PlainStore st]
variable {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar) (a0 : A)
variable {A3 : Type} {arI : machine.Arch A3} {AR : A3 → Fl4Spec.Cr3 → Prop} {MR : A3 → Fl4Spec.MachineState → Prop}
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}

/-- (P2-NBW gen 3) **`InsV15V` of `nativePmKAD B` on the re-based platform** (InsV15Pm's `insV15V_holds` chain with
the `_C` steps; module docstring). -/
theorem insV15V_pmKAD_C (P : LocPlatCR st arI AR MR) (B : PmObl7 st Cs Ω Sg Ac Locks) :
    InsV15V (L := L) arI AR MR (ExecCfg.nativePmKAD st ar hA a0 arI AR MR B) :=
  insV15V_of_NOV_C st ar hA a0 P B (insV15NOV48V_of_49_C st ar hA a0 P B (insV15NOV49_of_49S_C st ar hA a0 P B
    (insV15NOV49S_of_50 st ar hA a0 B (insV15NOV50_of_51 st ar hA a0 B (insV15NOV51_of_52_C st ar hA a0 P.run B
      (insV15NOV52_holds st ar hA a0 B))))))

/-- (P2-NBW gen 3) **The V15 top with a second slot family beside `nativePmKAD B`** (module docstring). -/
theorem serializable_fl4_V15_pmKADN_C {κ : Type} (P : LocPlatCR st arI AR MR) (B : PmObl7 st Cs Ω Sg Ac Locks)
    (c2 : ExecCfg S κ) (O2 : SlotOblV15 (L := L) arI AR MR c2) (I2 : InsV15V (L := L) arI AR MR c2)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} {Ch0 Ch : U64 → S → Prop} {E : U64 → U64} (h0 : Init s0)
    (hA0 : ArmInv s0) (hB : ∀ e, SerExitC P.toC K0.toKLayoutV (Ch0 e))
    (hc0 : K0.vcpus = ∅ ∧ K0.ptes = ptesR K0 s0.mem) (hM0 : MapsP K0 s0)
    (h : ExecV15C ((ExecCfg.nativePmKAD st ar hA a0 arI AR MR B).sum c2) P.toC s0 K0 Ch0 s K Ch E)
    (hq : NoLoc s) :
    ∃ ℓ : List SP, ℓ.Perm s.log ∧ RunAll ℓ s0.mem s.mem :=
  serializable_fl4_V15_adV_C (slotOblV15_sum (slotOblV13PmKAD_C st ar hA a0 P B) O2)
    (insV15V_sum (insV15V_pmKAD_C st ar hA a0 P B) I2) (fun _ _ _ _ _ h => h) (fun _ _ h => h) P.toC h0 hA0 hB hc0
    hM0 h hq

end top

end
end Fl4Proofs.P2.E2EP
