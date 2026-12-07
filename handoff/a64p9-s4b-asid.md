# S4b handoff (2): ASID control (MakePool) and ASID pool (assign) — decode facts and assembly

Branch: `CommaBot/FL4:par/p4-s4b` (base `p4-int-w4` + S4a + S4b so far). New files `P4/AcVsDecAsid.lean` (decode facts) and `P4/AcVsAsidOk.lean`
(assembly), added to `proofs/Fl4ProofsA64.lean`.

## Target predicates (already in `P4/AcVsTop.lean`; `archPerformInvocation_vs_step` consumes them)
```lean
def AsidCtlInvOk (aag) (σ : State Z) : AsidControlInvocation → Prop
  | .makePool frame slot parent base => UtGeom frame pageBits ∧ (∀ x, frame.toNat ≤ x.toNat → x.toNat < frame.toNat + 2^pageBits → aag.objAbs x = aag.subject) ∧
      aag.objAbs parent.1 = aag.subject ∧ aag.objAbs slot.1 = aag.subject ∧ aag.subject ∈ aag.domainAbs σ.curDomain ∧
      (∀ s, CapPolicyOk aag s slot.1 (.archObjectCap (.asidPoolCap frame base))) ∧
      (∀ a, a ≠ 0 → asidHighBitsOf a = asidHighBitsOf base → aag.asidAbs a = aag.subject)
def AsidPoolInvOk (aag) (σ : State Z) : AsidPoolInvocation → Prop
  | .assign asid poolPtr ctSlot => ∃ acap, aag.objAbs ctSlot.1 = aag.subject ∧ capsOfState σ ctSlot = some (.archObjectCap acap) ∧
      acap.isPageTableCap = true ∧ CapPolicyOk aag σ ctSlot.1 (.archObjectCap (updateMapData acap (some (asid, 0)))) ∧
      PoolPre aag σ poolPtr asid acap.acapObj          -- PoolPre: P4/AcVsPool.lean
```
Goal theorems (state at `σp`; transport from `σ` by `Carry`/`VsKeepA` as in S4b's spec-arm instance):
`decodeAsidControl_ok` / `decodeAsidPool_ok`: from `(ok inv, s') ∈ decodeAsidControlInvocation label args cte cap ex σ` (resp. pool) with
`HeldAt aag σ cte (.archObjectCap cap)`, `∀ c ∈ ex, HeldAt aag σ c.2 c.1` (`HeldAt`: `AcPerformS3b`) and `X : JStage3EntryA …`, conclude `s' = σ` and `AsidCtlInvOk aag σ inv` / `AsidPoolInvOk`.

## Prerequisite on the S3b side (MakePool only)
`AcPerformS3b.ArchInvOk.arch` has no `σp.curDomain = σ.curDomain`, but `retypeRegionWith_step` (MakePool) needs `aag.subject ∈ aag.domainAbs σp.curDomain`; `pasCurDomain_of_entry` gives it at `σ`. `perform_arch` already receives such an equation where it calls `D.perf oper rfl s5 C hcd …`; add a hypothesis `(hcd : σp.curDomain = σ.curDomain)` to `ArchInvOk.arch` and pass it in `perform_arch` (one-line change in `AcPerformS3b.lean`). `Carry` itself has no `curDomain` field (and `FrameC` neither), so do not try to get it from `Carry`.

## Decode facts (peel with `bindE_ok`, `whenE_ok`, `unlessE_ok`, `returnOk_ok`, `liftE_ok` in `P4/AcVsDec1.lean`; pattern: `decodeFrInvMap_facts`)
* MakePool (`Decode.lean decodeAsidControlInvocation`): `ex[0] = (.untypedCap false p n _, parent)`, `n = pageBits`, `frame = p`, `base = ucast … <<< asidLowBits` (free ASID table entry),
  `slot = destSlot` from `lookupTargetSlot root (toBl index) depth` with `root = ex[1].1`.
* Assign (`decodeAsidPoolInvocation`): `cap = .asidPoolCap p base`; `ex[0] = (.archObjectCap (.pageTableCap _ .vsRootPtT none), ptCapSlot)`; `asidTable (high base) = some p`;
  `asid = ucast offset + base`, `offset ∉ dom pool`, `asid ≠ 0`.
## Derivations (all exist or are listed)
* MakePool: `UtGeom`: `utValid_of_entry` (`P4/AcInvUtA`) → `UtValid.nowrap`; `hreg`: `CapPolicyOk.of_slot` `untyped` clause of the held parent untyped cap + `hp.wf.1`; `parent` owned: `HeldAt.own`;
  `slot` owned: needs a `lookupTargetSlot` ownership lemma (look at `AcCsLookup`/`AcUtDecode`/`resolveAddressBits'_owned`; the retype decode uses the same call — reuse its lemma);
  `hdom`: `pasCurDomain_of_entry` (`P4/AcUtEntry`); `hrange`: the held ASID-control cap has `acapAsid .asidControlCap = Set.univ`, so `CapPolicyOk.asid` gives
  `(objAbs holder, control, asidAbs a) ∈ policy` for every `a`, then `hp.wf.1` (same argument as `cap_asid_owned` in `P4/AcVsOps.lean`); `hpol : ∀ s, CapPolicyOk …(asidPoolCap frame base)`:
  fields `objs` (`objAbs frame = subject` from `hreg`, `wf.2.1` reflexivity), `asid` (from `hrange`), the rest vacuous for an arch cap.
* Assign: `acap` = `ex[0]` cap (held ⇒ `HeldAt`), `isPageTableCap`; `CapPolicyOk` of `updateMapData acap (some (asid,0))`: refs/auth unchanged, `asid` clause from `asid ∈ acapAsid (asidPoolCap p base)` of the held pool cap
  (`high asid = high base`, `asid ≠ 0`) → `(subject, control, asidAbs asid)`; `PoolPre`: `own` (pool cap `objRefsAc`/`control` → `wf.1`), `edge` (`(subject, control, objAbs R)` from the held PT cap's `objs` clause),
  `lookup` (`JEntA.tabInj` ⇒ the only `a'` with `table (high a') = some pool` and the same low bits is `asid`), `root` (`unmCap_empty_of_entry` in `P4/AcVsBridge3.lean`, concrete `Pml4 … false`, via `X.unmPt.vs`).
## Existing building blocks
`P4/AcVsMake.lean` (`performAsidControlInvocation_makePool_step`, `asidTableSet_step`), `P4/AcVsPool.lean` (`PoolPre`, `performAsidPoolInvocation_assign_step`), `P4/AcVsBridge*.lean`, `P4/AcVsDec1.lean`.
Budget ≈ 450 lines; 0 sorry/admit/native_decide; P3 files untouched.
