# P4-S4 Step-0 (read-only): VSpace and Ext integrity, `state_vrefs`, `[W] ArchFinOk`

Base: `par/p4-s0delta3` @ `cc4c761a2` (A64 and x86 green). Sources read: l4v `AARCH64/{ArchAccess,ArchArch_AC,ArchFinalise_AC}.thy`
at `f44de69e`; FL4 `Fl4SpecA64/{AARCH64/VSpace,Arch,Structs}`, `Ext/{Stage2,ArmHighVSpace,ARMVCPURun,VSpace,Finalise,ArchTypes,Invocation}`;
P3 `VsRelA`/`ExtVsRelA`/`VsUniqA`/`JointA`/`Stage3A`; P4 `AcDefs`, `AcIntegrity`, `AcFinArms`, `AcDom`, `AcActivate2`, `AcIrqTop`.
Isabelle proofs were skimmed at statement level, not read line by line; line counts are from `wc`/grep, not exact.

## 1. Targets (what S4 must prove)

| # | Target | l4v source (lines) | FL4 spec object |
|---|---|---|---|
| T1 | `state_vrefs`, `vs_refs_aux`, `pas_refined_subseteq`, `pt_walk_is_subject`, frame lemmas | ArchArch_AC 60-430, 1005-1062 (~450) | `vsLookupTable`/`ptWalk` (Fl4SpecA64/AARCH64/VSpace:312, KHeap:781) |
| T2 | PTE store equations (`state_vrefs_store_NonPageTablePTE`, `_PageTablePTE`) | 98-310, 732-810 (~520) | `storePte`, `setPt` |
| T3 | PT map/unmap `pas_refined` + `respects` | 429-950, 1062-1117 (~560) | `performPtInvMap`/`Unmap`, `unmapPageTable` |
| T4 | Page map/unmap | 1117-1385 (~270) | `performPgInvMap`/`Unmap`, `unmapPage` |
| T5 | ASID control (MakePool) + ASID pool assign | 1386-1805 (~420) | `performAsidControlInvocation .makePool`, `performAsidPoolInvocation .assign` |
| T6 | Decode authorisation of VSpace / frame / PT / ASID / VCPU invocations | 2694-2930 (~240) | `decode*Invocation` + Ext decoders |
| T7 | Arch finalise: `delete_asid`, `delete_asid_pool`, unmap arms (`arch_finalise_cap_pas_refined` / `_respects`) | ArchFinalise_AC 15-135, 383-515 (~300; the FPU half 144-345 is already S2c `AcTcbFpu`) | `deleteAsid`, `deleteAsidPool`, `archFinaliseCap`, `fl4FinaliseCap` arch arms |
| T8 | Ext: Stage-2 / HighVSpace map, `pageUnmap`, `tableUnmap`, `assign`, `flush`, `invokeSetHighVSpace`, `DeriveSubframe` | no l4v counterpart | `performExtVSpace` (Ext/Stage2:532), `storeExtSlot` (:191), `extUnmapPage/Table` (:286), ArmHighVSpace:114-132, Ext/VSpace:216-256 |
| T9 | VCPU: `vcpu_proj` framing, `associate/dissociate/invoke_*`, **and FL4's run line** (`fl4PerformVcpuInv .run`, `fl4CompleteRun`, `fl4HandleVcpuRunExit`, `fl4VcpuEndRun`, `tcbRunVcpu`, `runCaller`); retires `Inv0`'s `tcbState ≠ .ext .runningVM` and `NoVirtNext` (AcIrqTop), and gives `hFlush` of `AcDom` | ArchArch_AC 1819-2615 (~800, mostly repetitive wp lemmas) | `ARMVCPURun` (709, 431, 768), `VCPU.lean:384` |
| T10 | `[W] ArchFinOk` assembly + `FinK` preservation | — | `AcFinArms:88` |

`integrity_mem` via mappings: **nothing to add from l4v.** AARCH64 has no memory-through-mapping clause; write authority to a frame comes only from the
policy edges `state_vrefs` generates, and `auth_ipc_buffers` reads the TCB's `tcb_ipcframe` cap, not the page tables. S0's `IntegrityMem` (incl.
`ipcBuf`, `replyBuf`) already matches. FL4-specific memory writes are in §2 (G-run).

## 2. Missing S0 clauses (all to be done in one S0 pass: "S4-0")

S0 today: `StateAsidsToPolicy` has only `asid` and `pool` (AcDefs:208, "without `sata_asid_lookup` (S4)"); `StateObjsToPolicy` has no vref edge; the P4 docstring lists S4 as
the owner of "page-table walk". Missing:

1. **`stateVrefs σ p : Set (ObjRef × Auth)`** (l4v `state_vrefs`) and the ctor `StateObjsToPolicy.vref p p' a` (l4v `sbta_vref`). FL4's `vsLookupTable` is in the
   `Lookup` monad with fuel (`ptWalkN`), so define the reachability as an **inductive predicate** (`VsReach σ asid vref lvl p`, one step per `ptWalk` level) and prove it
   agrees with `vsLookupTable` once; this avoids carrying fuel through every lemma. `vs_refs_aux` per object: ASID pool (entry ⇒ `(vspace root, control)`), PT (PTE ⇒ `pagePTE`: frame range with
   `vspaceCapRightsToAuth rights` (read, or exec ⇒ read), `pageTablePTE`: `(table, control)`).
2. **`StateAsidsToPolicy.lookup`** (`sata_asid_lookup`): `(asidAbs asid, a, objAbs root)` for `(root, low, pool, a) ∈ stateVrefs poolptr`. This is the edge that makes
   `pt_walk_is_subject` / `is_subject_asid` work: it turns "subject holds an ASID cap" into "subject owns the root".
3. **Ext roots in `stateVrefs`** (design clauses, no l4v source): `stage2Root` / `highVSpace` / Ext PTs contribute edges exactly like Stage-1 PTs; Stage-2 PTE attributes (`S2AttrE`)
   give read/write; the **root kind is not stored**, it is derived from the object the ASID pool entry names (`rootKindAt`, Stage2:93), so `VsReach` needs three root shapes (Stage-1, Stage-2, HighVSpace window with its L1 at `y+4096`,
   shift 30). `extLookupSlot` (Stage2:166) is the walk. Also: `findVspaceForAsid` has a gen-7 filter that rejects `.ext` roots; the P4 walk must model the same split.
4. **`ArchFinOk`-side clause**: none new in `IntegrityAtomic`: l4v needs no atom for PT writes (tro_lrefl at the owner label) because `pt_walk_is_subject` shows every table on a walk from a subject-controlled
   ASID is subject-owned. The same lemma has to be proved for the Ext walks (Stage-2, window) — it is T1/T8, not an S0 clause. `AsidPoolIntegrity` (S0) already matches `asid_pool_integrity`; `IntegritySubjects.asids` already matches `integrity_asids`.
5. **G-run (new, FL4 design gap — please confirm with the Architect before S4d)**: `fl4CompleteRun` (ARMVCPURun:431) is executed when the **guest** traps, i.e. in the guest thread's context, but it writes the **run caller's**
   TCB (user registers, message info, thread state) and the **caller's IPC-buffer frame** (found by `getCap (ct, tcbCnodeIndex 2)` + `stateWindow`) and clears `runCaller`/`tcbRunVcpu`. S0 has no `IntegrityAtomic` ctor for this
   (grep: no `runCaller`/`completeRun` atom in `AcIntegrity`), and `IntegrityMem` has no branch for a frame belonging to the run caller. Needed, in the style of `tcbSend`/`replyBuf`:
   - atom `tcbRunComplete t regs`: pre `.ext .runningVM`/blocked-on-VM-run of the caller, post `.running`, regs set; guard: the subject has `control` over the VCPU label (`runVcpu` edge) or the caller;
   - `IntegrityMem` branch `runBuf p'`: `p'` is the run caller (initial state `runCaller = some p'` of a VCPU the subject controls), `p ∈ authIpcBuffers p'`; transitivity hook like `hBackB`;
   - same for `fl4ReadStateToFrame` (VCPU state window, other direction: reads only, no clause).
6. **`ExtTcb`/TCB fields**: `tcbStage2`, `tcbHighVSpace` are cap slots 5, 6 (`fl4TcbSlotCount = 7`). `capsOfState` / `tcbCnodeMap` must range over 7 slots; `TcbSameNonCap`, `tcbSetField` (AcCsBase) are written for the l4v 5/6 slots — check they already cover slots 5-6 (`i < 7` in `CapSlotUpd` says yes). `invokeSetHighVSpace` is `fl4InstallTcbCap … slot 6`, covered by the existing `AcTcbFl4`-style cap-install lemma plus the new cap's `CapPolicyOk` (a `highVSpaceCap` confers `control` over its root).
7. **Record-extension churn (rule 4 of AGENTS.md)**: S4-0 adds ctors to two inductives (`StateObjsToPolicy.vref`, `StateAsidsToPolicy.lookup`) and no `PasRefined` field (`asids`/`objs` already quantify over them). Each of the ~28 `PasRefined`-construction sites (files listed by `git grep -l "replyCapLabel"`) has `cases hs with` arms and needs one arm per new ctor.
   The delta-2/3 rounds cost ~5 lines × 28 sites per extension. **Proposal: S4-0 first introduces `VsKeepA σ σ'`** (key: `(vspace-visible objects, armAsidTable)`; `ofKey`/`refl`/`trans`, per AGENTS.md rule 1) **and `StateObjsToPolicy.of_keep` / `StateAsidsToPolicy.of_keep`**,
   migrates the sites once (≈ 28 × 3 lines = ~90 lines, mechanical), and every later ctor then costs O(1) files. Expected churn without the refactor: 28 files; with it: 28 files once, then ≤ 3.

## 3. What the P3 VSpace record gives, and what it does not

All three records are relations between the **concrete store** `mem` (+ ghost sets `Pp`, `Tb`/`S1`, `X`, `Y`, `T2`, depth `Lv`, shift `Sh2`) and the abstract `σ`; there is **no pure `State Z` fact** in them.

Available through `JStage3EntryA` (bundle `JAtZAX`: `vs : VsRelA`, `ext : ExtVsRelA`, `vsu : VsUniqA`; `AcInvA.ofEntry`/`AcInvBridgeA` is the existing pattern for a bridge):
- `VsUniqA.forest` (`inj1`, `inj2`, `rootInj1`, `rootInj2`): unique parent slot per table, one ASID per root — the l4v `unique_table_refs` analogue. Concrete-slot statements.
- `VsUniqA.out`: an unmapped PT cap names a table not in `S1`/`T2` (never reachable). Together with `unmPt : UnmPtSpecA` (JStage3A) this is the l4v `valid_table_caps`-type fact needed for PT **map** (a freshly linked table has no reachable entries): **verify `UnmPtSpecA` also says "unmapped ⇒ all-invalid"** (the unmap arm writes `storePte invalid` over every slot, VsUnmapA/Arch:331; retype creates zeroed tables) — not checked.
- `VsRelA.path_props`, `pool`/`kind` (pool entry tags 0/1/2), `asid0`, `tabInj` (injective ASID table): the l4v `valid_asid_table`.
- `UnmapRelA`/`SpecOkA` (VsUnmapA:467): an unmap writes either nothing or one zero word at `peAF p i`, `p ∈ Tb`, with `KeepTbA` and `armAsidTable` unchanged — directly the "only entries shrink" shape `pas_refined_subseteq` wants (T3, T4); `ExtVsRelA.extE`/`unmap_*XGE` for the Ext side; `ept_unmap_table_zeroA`.
- Map shape: `page_map_shapeA`, `pt_map_jTA`, `page_map_jTA`; `VsUniqA.of_link`/`of_linkS2`/`of_assign`/`of_poolGrow`; clears: `of_clear*`; `FinVsA` (`fin_ptVA`, `fin_frameVA`).
- Cycle freedom is implicit (shift strictly drops by 9 per step, `Lv ≤ 3`); no acyclicity theorem, and `ExtVsHitA` says none is needed.

Missing (must be built in S4-0 as the "spec-only projection"): a `State Z`-only record **`SpecVsP σ`** with (a) tree/uniqueness of PT parents among `VsReach` slots, (b) pool entry ⇒ vspace root object kind, (c) unmapped-PT-cap ⇒ table empty, (d) `VsReach` ⇒ finite depth. Then `SpecVsP.ofEntry : JStage3EntryA … → SpecVsP σ` bridges (concrete `VsUniqA`/`VsRelA` slots ↦ spec `VsReach` slots via `WalkSlotA`, `PteRelA`).
This bridge is the single largest unknown (estimate 400 lines; could double if `PteRelA`↔spec-PTE correspondence for unreachable tables is needed). Alternative that avoids (a): prove the map lemmas by **monotonicity only** (`stateVrefs σ' ⊆ stateVrefs σ ∪ new edges` with `new edges ⊆` the policy by the cap's `CapPolicyOk`), which is how l4v's `pas_refined_subseteq` works for unmap; then only (c) is needed for map. Recommend this and keep (a) as fallback.
No P4 file currently names `VsRelA`/`ExtVsRelA`/`VsUniqA`; `AcInvA` carries no VSpace fact.

## 4. `[W] ArchFinOk` discharge plan

`ArchFinOk aag K := ∀ a (≠ vcpuCap), FinArm aag K fl4FinaliseCap (.archObjectCap a)`. Arms and tactics:

| Arm (`fl4FinaliseCap`, Ext/Finalise:69-111; `archFinaliseCap`, VSpace:381) | Writes | Plan |
|---|---|---|
| `frameCap`/`pageTableCap normal` with mapData, kind Stage-1 | one PT (`storePte invalid`) | `pas_refined_subseteq` (T1) + owned-write: walk-is-subject (cap's ASID ⇒ `pas_refined_Control_into_is_subject_asid` via new `lookup` edge) |
| same, kind `high` / `stage2FrameCap` / Ext PT final | one Ext PT or root slot (`storeExtSlot`) | Ext twin of the same two lemmas (T8) |
| `pageTableCap vsRoot` | `deleteAsid`: pool entry cleared, `armAsidMap`, `armVmidTable`, `setVmRoot` | `asid_pool_integrity` (S0) + `integrity_asids` + `state_vrefs_clear_asid_pool` (⊆) ; `setVmRoot` touches hardware only |
| `asidPoolCap` | `deleteAsidPool`: `armAsidTable[hi] := none` | `state_vrefs_clear_asid_table` (⊆) + `integrity_asids` (new entry `none`) |
| `.ext` root caps (`stage2VSpaceCap`, `highVSpaceCap`) with mapData | `deleteAsid` | as `vsRoot`; root-kind lookup unchanged by the clear |
| `vcpuCap` | `fl4VcpuEndRun`, `vcpuFinalise`/`dissociateVcpuTcb` | **excluded from `ArchFinOk`** (AcFinInvVcpu / `FinArm.vcpu`) — belongs to T9/S4d |

`FinK'` (the loop invariant with `FinK = AcInvQcapA + FrameNoWrapA`, now `FKV`-style `ObjKeep ∧ CapKeep`): all of these ops write only **PT / ASID pool / Ext root objects and `archState` tables**, never a cap slot or a non-VSpace object. Plan: one generic lemma `FKV.of_vsWrite : VsWrite σ σ' → ObjKeep σ σ' ∧ CapKeep σ σ'` (VsWrite = same everything except PT/pool/Ext objects and `armAsidTable`/`armAsidMap`/`armVmidTable`), then each arm is `FinArm.of_final`-style plus `VsWrite`. Caps in slots are not rewritten by the finalise arms (the unmap rewrites `ctSlot` caps only in the *perform* paths of T3/T4/T8, not here), so `FinK'` should be O(1) per arm — **needs a check that `FrameNoWrapA`/`AcInvQcapA` do not mention the mapData field of caps** (`acapAsid` is read by `CapPolicyOk.asid`).

## 5. Estimates and proposed cap (measured ratios: 1.6× for l4v ports, 2.5× for FL4-new/MCS-shaped work; cap = 1.25 × estimate, stop = 0.8 × cap)

| Sub-line | Content | Estimate | Cap | Stop |
|---|---|---|---|---|
| **S4-0** | §2 S0 pass (vrefs, ctors, Ext roots, G-run atoms, `VsKeepA` refactor) 450 + T1 toolkit 450×1.6=720 + `SpecVsP` bridge 400 | 1,570 | 2,000 | 1,600 |
| **S4a** | T2+T3+T4+T5 classic (770+270+420)×1.6 | 2,330 | 2,900 | 2,300 |
| **S4b** | T6 decode authorisation 240×2.5 (new Except-monad decoders) | 600 | 800 | 640 |
| **S4c** | T8 Ext (Stage-2, HighVSpace, `.assign`, `SetHighVSpace`, `DeriveSubframe`) | 1,350 | 1,700 | 1,350 |
| **S4d** | T9 VCPU: classic invocations ~700 + FL4 run line (≈ 700-line spec ×1.3) ~900 | 1,600 | 2,000 | 1,600 |
| **S4e** | T7 finalise 300×1.6 + T10 assembly/`FinK'` 350 | 830 | 1,000 | 800 |
| **Total** | | **8,280** | **10,400** | **8,290** |

Dependencies: S4-0 first (S0 clauses are shared; do it as one pass, A64 only — x86 has EPT/other roots and is out of S4's scope). Then S4a ∥ S4c ∥ S4d (S4d needs only the G-run S0 atoms). S4b after S4a/S4c shapes, S4e after S4a/S4c.
Risk ranking: (1) the `SpecVsP` bridge and the "unmapped ⇒ empty table" fact (§3); (2) G-run clause design (needs an Architect decision, §2.5); (3) Ext walk-is-subject with derived root kind; (4) the line counts for T9 (`vcpu_proj` framing is repetitive in l4v, FL4's explicit `fl4WriteStateFromFrame`/`CompleteRun` frames are not).

Open questions for the Architect: (a) G-run atom/`runBuf` design (§2.5); (b) accept monotonicity-only map lemmas (§3) — i.e. drop uniqueness (a); (c) `VsKeepA` refactor before S4a (§2.7); (d) whether DeriveSubframe's derived caps (mapData `none`, rights ⊆ source) go through the existing `AuthDerived` unchanged (expected yes: `refs`/`auth` shrink, `asid` ∅).
