# S4b handoff (1): the shift-uniqueness bridge `lvUniq_of_entry`

Branch: `CommaBot/FL4:par/p4-s4b` (base `p4-int-w4`@`33ea214fd` + S4a + S4b so far). New file `proofs/Fl4ProofsA64/P4/AcVsLevel.lean`
(add `import Fl4ProofsA64.P4.AcVsLevel` to `proofs/Fl4ProofsA64.lean`). Build: `lake build Fl4ProofsA64.P4.AcVsLevel` (afkprover: `MODE=mod MODS=...`).

## Statement (exact)
```lean
theorem lvUniq_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :           -- [P], the only premise; makes s2Geom.topMask = 1023
    ∀ {q : ObjRef} {sh sh' : Nat}, VsReach σ q sh → VsReach σ q sh' → sh = sh'
```
(`VsReach`: `P4/AcVsDefs.lean`). Consumer: S4b's frame/PT map assembly (`MapPre.edges` needs it: `MapPre aag σ Q e` has
`edges : ∀ sh x, VsReach σ Q sh → x ∈ PteEdge e sh → …`, `P4/AcVsMap.lean`). It is needed only for tables `Q` that are
Stage-1 page tables found by `ptLookupSlot` (so a weaker statement for those suffices if easier:
`∀ q' ∈ Z.S1, VsReach σ (specPtr q') sh → sh = 39 - 9 * Z.Lv q'`).

## Plan (induction on `VsReach σ q sh`, carrying the concrete side)
Invariant `VsNode q sh` (disjunction; define in the new file):
1. pool: `∃ p ∈ Z.Pp, ActivePoolA mem ksb p ∧ q = specPtr p ∧ sh = 0`
2. Stage-1 node: `∃ t tag, VsPathA Z.Pp Z.S1 Z.Y mem ksb tag sh t ∧ q = specPtr t ∧ t ∈ Z.S1`
3. high window object: `∃ y ∈ Z.Y, ActiveHighRootA … y ∧ q = specPtr y ∧ sh = highGeom.topShift (= 30)`
4. Stage-2 root: `∃ r, ActiveS2RootA Z.Pp Z.X σ r ∧ q = specPtr r ∧ sh = s2Geom.topShift`
5. Stage-2 table: `∃ t ∈ Z.T2, S2ReachA … t ∧ q = specPtr t ∧ sh = Z.Sh2 t`
Steps: `.pool` → (1) from `VsRelA.table/tmem` (see `P4/AcVsBridge.lean`, `rootAligned_of_entry` does the same index/`ActivePoolA` plumbing);
`.root` → (1) is forced (other disjuncts have a non-pool spec object: `VsRelA.pt/high`, `Stage2CoreA.obj`, `ExtVsRelA.s2pt`); entry `r`
from `VsRelA.pool/kind` (tag 0 → (2) via `VsPathA.native`; tag 1 → (4); tag 2 → (3) via `VsPathA.high`, shift `rootShift` = `s2Geom.topShift`/30);
`.child` → case on the parent: (2) `VsRelA.pt` + `PteRelA` (`dTabA w ∈ Tb`, `Lv = k+1`, `pptrFromPte_tabA` in `P3/VsWalkA`) + `VsPathA.child`;
(3) `VsRelA.high` (`PteRelA … 1`) + `VsPathA.child` on `wa y 4096`; (4) `ExtVsRelA.s2root` (`DescRelE (G2E T2 Sh2)`) + `S2ReachA.stepRoot`;
(5) `ExtVsRelA.goodE` (`GoodTabE (G2ReachE …)`) + `S2ReachA.stepPt`; (1) impossible (`PteIn` of a pool is `False`).
Conclusion: for a Stage-1 node, `VsRelA.path_props` gives `sh = 39 - 9 * Lv q`; Stage-1 vs Stage-2/pool/high nodes are disjoint by the spec
object kind (`VsRelA.pt/high`, `Stage2CoreA.obj`) and `ExtVsRelA.pgd` (`T2` ∌ `Tb`); `specPtr` is injective.

## Notes / pitfalls
* `s2Geom.topMask = 1023` needs `hI` (`s2GeomOf`: `ipaBits ≤ 42 → ⟨30, 1023, 3⟩`); without it the Stage-2 root's entries ≥ `topMask+1`
  are unconstrained by P3 (that is why `hI` is a [P] premise; a `PteIn` restriction to `i ≤ topMask` was tried and reverted: it breaks S4c's
  `AcVsExtWalk.entry_pteIn`).
* `JStage3EntryA` fields: `X.j.1.vs : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y …`, `X.j.1.ext : ExtVsRelA …`, `X.j.2.2.1 : Stage2CoreA`, `X.j.2.2.2 : HighVSpaceCoreA`,
  `X.tabInj`. Index plumbing: `rootAligned_of_entry` in `P4/AcVsBridge.lean`.
* Every `ptApply`/`PteIn` conversion helper: `P4/AcVsBridge3.lean` (`ptApply_invalid_pteIn`, `setWidth_ofNat_fin`).
* Budget: ≈300 lines; 0 sorry/admit/native_decide; P3 files untouched.
