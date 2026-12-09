/-
P3 (AArch64, A64 P6 guest-A A3): **`JStage3BA` (`JStage3TA` without `noSwitch` / `sact`) back to `JStage3A`**: the BA twins
`JStage3BA.toJA` and `utBA_extraA` of `JStage3TA.toJA` / `utTA_extraA`, so that the budget prefix at a state whose current
thread may be in `TS_RUNNING_VM` (`SActA.f2` excludes it) can be run over `JStage3BA` (`JStage3BA.timestampBA`,
`P3/Stage3PreemptTA`; `JStage3A.timestampVmA`, `P3/Stage3KEntryBudgetRecA`). No new premises. New module.
-/
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.Stage3SchedWrNTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- `JStage3BA` with `SysL` back. -/
theorem JStage3BA.toJA (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (sysl : SysL st H Z.Cs OS ia ie s) (vcSym1 : VcSym1A st Z.T s) (vcSym2 : VcSym2A st Z.V s)
    (heapWin : ∀ p k, H p = some k →
      layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z.Cs, c.val = k)
    (ptCapIn : PtCapInA Z (L.mem s)) (symL : SymL st H Z.Cs s)
    (fhOK : ∀ t ∈ Z.T, NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh : VfhA st Z.T s)
    (zwf : DelInvA st Z.th s) (schedValid : SchedValidA σ)
    (utWin : UtWinCapA st OS s) (devWin : DevWinCapA st OS s)
    (vcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (core.num.U64.wrapping_add (L.mem s v) 3664#u64) = v)
    (runBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (core.num.U64.wrapping_add (L.mem s (runVcpuA t)) 24#u64) = t)
    (vcSnap : VcpuStateSnapA Z.V (L.mem s) σ) (vcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (userFr : UserFrSpecA st H OS s σ) (frTh : FrThA st Z.th OS s) (bfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m where
  sys := ⟨J.ent, sysl⟩
  j := J.j
  tcbs := J.tcbs
  scs := J.scs
  sq := J.sq
  ap := J.ap
  pp := J.pp
  s1 := J.s1
  ko := J.ko
  ptH := J.ptH
  tabInj := J.tabInj
  poolOff := J.poolOff
  objAlloc := J.objAlloc
  idleAnchor := J.idleAnchor
  vsVc := J.vsVc
  sr := J.sr
  scCov := J.scCov
  scSize := J.scSize
  ep := J.ep
  ntfn := J.ntfn
  reply := J.reply
  bufCover := J.bufCover
  bufNative := J.bufNative
  iplaced := J.iplaced
  ipcPlace := J.ipcPlace
  idleNoFault := J.idleNoFault
  mcp := J.mcp
  yieldRel := J.yieldRel
  sinv := J.sinv
  setsInH := J.setsInH
  utIpc := J.utIpc
  ipcTh := J.ipcTh
  deadExt := J.deadExt
  specFree := J.specFree
  utBlk := J.utBlk
  unmPt := J.unmPt
  tabS1 := J.tabS1
  tabExt := J.tabExt
  specZero := J.specZero
  origLive := J.origLive
  nullOrig := J.nullOrig
  thPos := J.thPos
  frBase := J.frBase
  devFr := J.devFr
  finCov := J.finCov
  idleAll := J.idleAll
  ipcHeapCov := J.ipcHeapCov
  zombieNoVcpu := J.zombieNoVcpu
  zombieTcb := J.zombieTcb
  bufOff := J.bufOff
  vsOk := J.vsOk
  bufAl := J.bufAl
  zombieBnd := J.zombieBnd
  devUtOff := J.devUtOff
  sidle := J.sidle
  capTy := J.capTy
  scCpu := J.scCpu
  scNZ := J.scNZ
  vcRun := J.vcRun
  vcSym1 := vcSym1
  runVcpu := J.runVcpu
  vcSym2 := vcSym2
  blkQ := J.blkQ
  heapWin := heapWin
  coresAll := coresAll
  ptCapIn := ptCapIn
  symL := symL
  fhOK := fhOK
  vfh := vfh
  zwf := zwf
  schedValid := schedValid
  utWin := utWin
  devWin := devWin
  vcBack := vcBack
  runBack := runBack
  vcSnap := vcSnap
  vcOS := vcOS
  userFr := userFr
  frTh := frTh
  bfSpec := bfSpec
  curVcpuNone := J.curVcpuNone
  ipcSorted := J.ipcSorted
  activeReplyScs := J.activeReplyScs
  bufVs := J.bufVs
  domOK := J.domOK
  ipiZero := J.ipiZero
  j5 := J.j5
  j7 := J.j7


/-- **The clauses `JStage3BA` does not carry** (record edit #4: `vcSym1`, `vcSym2`, `blkQ`) after a step that keeps
the spec heap: the record before and after tie the same spec fields to the same words. -/
theorem utBA_extraA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ σ' : State Unit} {m m' : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (J' : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s' a' σ' m')
    (kh : σ'.kheap = σ.kheap) :
    VcSym1A st Z.T s' ∧ VcSym2A st Z.V s' ∧ BlkQueuedA Z.T E N (L.mem s') σ' := by
  have inj : ∀ x y : U64, optRefA x = optRefA y → x = y := by
    intro x y h
    unfold optRefA at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact specPtr_inj (Option.some.inj h)
  have same : ∀ q o o', σ.kheap q = some o → σ'.kheap q = some o' → o = o' := by
    intro q o o' h h'
    rw [kh, h] at h'
    exact Option.some.inj h'
  have vobj : ∀ v ∈ Z.V, L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64) := by
    intro v hv
    obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.obj v hv
    obtain ⟨y, hy, g1, g2⟩ := J'.j.2.1.obj v hv
    have e := same _ _ _ hx hy
    injection e with e
    injection e with e
    subst e
    exact ⟨inj _ _ (g1.symm.trans h1), inj _ _ (g2.symm.trans h2)⟩
  have tobj : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
      L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := by
    intro t ht
    obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.tcb t ht
    obtain ⟨y, hy, g1, g2⟩ := J'.j.2.1.tcb t ht
    have e := same _ _ _ hx hy
    injection e with e
    subst e
    exact ⟨inj _ _ (g1.symm.trans h1), inj _ _ (g2.symm.trans h2)⟩
  refine ⟨J.vcSym1.keepA J.vcRun (fun t ht => (tobj t ht).1) (fun v hv => (vobj v hv).1),
    J.vcSym2.keepA J.vcRun (fun v hv => (vobj v hv).2) (fun t ht => (tobj t ht).2), ?_, ?_⟩
  · intro t ht x hx e hb
    have hx0 : σ.kheap (specPtr t) = some (.tcb x) := by rw [← kh]; exact hx
    obtain ⟨a0, y, hy, mem⟩ := J.blkQ.ep t ht x hx0 e hb
    obtain ⟨x1, h1, r1⟩ := J.ep.tcb t ht
    obtain ⟨x2, h2, r2⟩ := J'.ep.tcb t ht
    rw [hx0] at h1
    rw [hx] at h2
    injection h1 with h1
    injection h1 with h1
    injection h2 with h2
    injection h2 with h2
    subst h1 h2
    have bw : L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) :=
      specPtr_inj ((r2.blk e hb).trans (r1.blk e hb).symm)
    exact ⟨by rw [bw]; exact a0, y, by rw [kh]; exact hy, mem⟩
  · intro t ht x hx q hb
    have hx0 : σ.kheap (specPtr t) = some (.tcb x) := by rw [← kh]; exact hx
    obtain ⟨a0, y, l, hy, ho, mem⟩ := J.blkQ.ntfn t ht x hx0 q hb
    obtain ⟨x1, h1, r1⟩ := J.ntfn.tcb t ht
    obtain ⟨x2, h2, r2⟩ := J'.ntfn.tcb t ht
    rw [hx0] at h1
    rw [hx] at h2
    injection h1 with h1
    injection h1 with h1
    injection h2 with h2
    injection h2 with h2
    subst h1 h2
    have bw : L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) :=
      specPtr_inj ((r2.blk q hb).trans (r1.blk q hb).symm)
    exact ⟨by rw [bw]; exact a0, y, l, by rw [kh]; exact hy, ho, mem⟩

end

end

end Fl4ProofsA64.P3
