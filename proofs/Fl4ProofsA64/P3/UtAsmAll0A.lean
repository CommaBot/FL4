/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the record after a creation, with the decode-state record
over other sets than the creation-start record** (the reset path: A64 P1's creation top is over the record's sets at
the decode, the creation starts from the record on the dropped sets).

* `UtAsmSys0InA`: `UtAsmSysInA` with the grown record's pools and Stage-1 tables given directly (`pp : Z'.Pp = Pp'`,
  `s1 : Z'.S1 ⊆ Tb'`) instead of through the decode-state record (a reset drops pools and tables).
* `utRt_sys0A`: the bundle of the non-reset path is one (`Pp' = Pp`).
* `utRt_asmSys0A`: the entry-invariant side of the grown record from it; the decode-state record gives only the
  kernel-state block bound and `PoolOff`.
* **`utRt_asmAll0A`**: `JStage3A` after a creation from the decode-state record `Jd` (any sets) for the
  entry-invariant bundle and the creation-start record `J` for the other five.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtApRec6A
import Fl4ProofsA64.P3.UtApRec5A
import Fl4ProofsA64.P3.UtAsmAllA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- The creation's side of the entry-invariant fields, with the grown record's pools and Stage-1 tables given. -/
structure UtAsmSys0InA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (nA : U64)
    (Z Z' : XSetsA) (H H' : Heap) (OS OS' Vn U Pp' Tb' : Set U64) (Lv' : U64 → Nat) (ia ie : Nat) (s s' : S)
    (σ' : State Unit) (m' : McState) (slot p sb nt us aligned : U64) (win : Nat) : Prop where
  /- A64 P1's creation top -/
  arm : ArmQIVAt st H Z.Cs OS ia ie s H' OS' Vn s'
  ko : HeapKsOff H' (L.ksb s)
  j7at : ∀ (Z'' : XSetsA) (σ'' : State Unit) (m'' : McState),
    UtJ7SplitA st Z Z'' OS' s s' slot p sb nt us aligned win → J7A st (J7R2A st ar nA) Z'' H' OS' s' σ'' m''
  split : UtJ7SplitA st Z Z' OS' s s' slot p sb nt us aligned win
  ksb : L.ksb s' = L.ksb s
  /- the rest of the entry invariant -/
  heapOK : HeapOK H'
  os : OSOK H'.tcbs H'.omega H'.frame OS'
  user : Fl4ProofsA64.P1.UserOK st H'.tcbs Z'.Cs H'.omega H' U s'
  vs : VsTyR st (L.ksb s') (PoolSet st Pp' s') ∅ Tb' Lv' s'
  /- the grown sets -/
  cs : Z'.Cs = Z.Cs
  tcbs : H'.tcbs = Z'.T
  scs : H'.scs = Z'.C
  pp : Z'.Pp = Pp'
  s1 : Z'.S1 ⊆ Tb'
  core : SchedCoreA st H'.tcbs Z'.Cs s' Z'.Q Z'.R
  /- slot apartness -/
  sca : ScApart H'.scs H'.scBits OS'
  irqSt : IrqStApart OS' (L.ksb s')
  vcAl : ∀ v ∈ Z'.V, Aligned v
  vc : ∀ v ∈ Z'.V, ∀ b, (b = v ∨ b = wa v 24#u64) → ¬ InOS OS' b ∧ ¬ W7.TLow H'.tcbs b
  vsAp : ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s') b → ¬ InOS OS' b ∧ ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val
  ext : ∀ b, ExtFootE Z'.X Z'.Y Z'.T2 b → ¬ InOS OS' b ∧ ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val

variable {AR : A → HwRootA → Prop} {Z Z' Zd : XSetsA} {H H' Hd : Heap}
  {OS OS' OSd Vn U U' Ud Ac Acd Pp Ppd Tb Tb' Tbd : Set U64} {Lv Lv' Lvd : U64 → Nat} {ia ie : Nat}
  {N E Rp Nd Ed Rpd Nn En Rn Tn Cn : Set U64} {Bf Bfd : Set (U64 × Fl4SpecA64.Word)}
  {stack stackd : U64 → List U64} {κ κd : U64 → U64} {n : Nat} {nA : U64} {J5 J5d J7 : JSlotA S} {s0 s s' : S}
  {a0 a a' : A} {σ0 σ σ' : State Unit} {m0 m m' : McState} {x p sb fi nfi nt us aligned : U64} {win : Nat}
  {slot0 p0 sb0 nt0 us0 aligned0 : U64} {win0 : Nat} {th' : TypedHeapA} {Q : U64 → Prop}
  {P : ObjRef → Prop} {d : KernelObject}

/-- **The non-reset bundle is one** (module docstring). -/
theorem utRt_sys0A
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (K : UtAsmSysInA st ar nA Z Z' H H' OS OS' Vn U' Pp Tb' Lv' ia ie s s' σ' m' slot0 p0 sb0 nt0 us0 aligned0 win0
      (Tb := Tb)) :
    UtAsmSys0InA st ar nA Z Z' H H' OS OS' Vn U' Pp Tb' Lv' ia ie s s' σ' m' slot0 p0 sb0 nt0 us0 aligned0 win0 where
  arm := K.arm
  ko := K.ko
  j7at := K.j7at
  split := K.split
  ksb := K.ksb
  heapOK := K.heapOK
  os := K.os
  user := K.user
  vs := K.vs
  cs := K.cs
  tcbs := K.tcbs
  scs := K.scs
  pp := K.pp.trans J.pp
  s1 := fun x hx => by
    rcases K.split.s1 x hx with ⟨old, -⟩ | new
    · exact K.tb (J.s1 old)
    · exact K.s1New x hx new
  core := K.core
  sca := K.sca
  irqSt := K.irqSt
  vcAl := K.vcAl
  vc := K.vc
  vsAp := K.vsAp
  ext := K.ext

/-- **The entry-invariant side of the grown record** (module docstring). -/
theorem utRt_asmSys0A
    (Jd : JStage3A st AR Zd Hd OSd Ud Acd Ppd Tbd Lvd ia ie Nd Ed Rpd Bfd stackd κd n J5d J7 s0 a0 σ0 m0)
    (K : UtAsmSys0InA st ar nA Zd Z' Hd H' OSd OS' Vn U Pp' Tb' Lv' ia ie s0 s' σ' m' slot0 p0 sb0 nt0 us0
      aligned0 win0) :
    ∃ Ac', UtAsmSysOutA st ar nA Z' H' OS' U Ac' Pp' Tb' Lv' ia ie s' σ' m' := by
  obtain ⟨sysl, symL, ⟨Ac', blk⟩, -, -, poolOff, -⟩ := K.arm
  obtain ⟨⟨Q0, R0, h0⟩, bound, xinv, scsok, sg⟩ := blk
  have j7 := K.j7at Z' σ' m' K.split
  have sq : SchedQueuesInv st H'.tcbs Z'.Cs H'.omega H' s' Z'.Q Z'.R := by
    rw [← K.cs] at h0
    exact utRt_sqA K.core h0
  refine ⟨Ac', ?_⟩
  exact
    { sys :=
        { ent := ⟨K.heapOK, ⟨⟨_, _, sq⟩, bound, K.cs.symm ▸ xinv, sg, scsok⟩, K.os, K.user, K.vs,
            K.ksb.symm ▸ Jd.sys.ent.ksw⟩
          sysl := K.cs.symm ▸ sysl }
      symL := K.cs.symm ▸ symL
      poolOff := K.cs.symm ▸ poolOff Jd.poolOff
      sq := sq
      tcbs := K.tcbs
      scs := K.scs
      ap := ⟨K.sca, K.irqSt, K.vcAl, K.vc, K.vsAp, K.ext⟩
      pp := K.pp
      s1 := K.s1
      ko := K.ksb.symm ▸ K.ko
      j7 := j7
      vsOk := utVsOk_of_J7A j7 K.vs }

set_option maxHeartbeats 2000000 in
/-- **The record after a creation, decode-state record over any sets** (module docstring). -/
theorem utRt_asmAll0A
    (Jd : JStage3A st AR Zd Hd OSd Ud Acd Ppd Tbd Lvd ia ie Nd Ed Rpd Bfd stackd κd n J5d (J7A st (J7R2A st ar nA))
      s0 a0 σ0 m0)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (IC : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (KSp : UtAsmSpecInA st Z Z' OS s s' σ σ' m m' nt us aligned win)
    (KI : UtAsmIpcInA st Z th' H H' N E Rp Bf Nn En Rn Tn Cn Q s s' σ σ' m m' P d)
    (KH : UtAsmHeapInA st Z Z' H H' OS OS' Rp Nn En Rn Bf stack (fun c => if c ∈ Cn then [] else stack c) s s'
      σ σ' m m' x p sb fi nt us aligned win)
    (KSc : UtAsmSchedInA st Z Z' s s' σ σ' m m' Tn Cn P d n)
    (KS : UtAsmSys0InA st ar nA Zd Z' Hd H' OSd OS' Vn U' Pp' Tb' Lv' ia ie s0 s' σ' m' slot0 p0 sb0 nt0 us0
      aligned0 win0)
    (hth : th' = Z'.th)
    (K : JAtZAX (L := L) AR Z' s' a' σ' m')
    (j5 : J5A st Z' H' OS' s' σ' m')
    (R5 : UtRec5OutA st Z' H' s' σ')
    -- the spec's `vcpu::init` step and the record-edit-#6 fields
    {τ : State Unit} (Hτ : UtVcStepA σ' τ) (R6 : UtRec6OutA st Z' H' OS' s' σ')
    (vcS : VcpuStateSnapA Z'.V (L.mem s') τ)
    (hdom : Sched.NdOKA (st := st) s' τ) (hipi : Sched.SilentScheduleIpiA (st := st) s')
    (hbv : ∀ b, Endp.BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp' Tb' Lv' s') b) :
    ∃ Ac', JStage3A st AR Z' H' OS' U' Ac' Pp' Tb' Lv' ia ie (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) Bf
      (fun c => if c ∈ Cn then [] else stack c) (fun c => if c ∈ Cn then 0#u64 else κ c) n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a' τ m' := by
  obtain ⟨Ac', SO⟩ := utRt_asmSys0A Jd KS
  have CO := utRt_asmCapsA J IC
  have SpO := utRt_asmSpecA J IC KSp
  have IO := utRt_asmIpcA J KI
  have HO := utRt_asmHeapA J IC KH
  obtain ⟨ScO, blk⟩ := utRt_asmSchedA (En := En) (Nn := Nn) J KSc
  rw [← KSc.eT, ← KSc.eC, hth] at IO
  refine ⟨Ac', ?_⟩
  exact
    { sys := SO.sys
      j := utVc_jatA Hτ K
      tcbs := SO.tcbs
      scs := SO.scs
      sq := SO.sq
      ap := SO.ap
      pp := SO.pp
      s1 := SO.s1
      ko := SO.ko
      ptH := HO.ptH
      tabInj := by rw [Hτ.arch]; exact SpO.tabInj
      poolOff := SO.poolOff
      objAlloc := CO.objAlloc
      idleAnchor := CO.idleAnchor
      vsVc := HO.vsVc
      sr := utVc_schedSRA Hτ ScO.sr
      scCov := utVc_scCovA Hτ IO.scCov
      scSize := utVc_scSizeA Hτ HO.scSize
      ep := utVc_epA Hτ IO.ep IO.iplaced.e
      ntfn := utVc_ntfnA Hτ IO.ntfn IO.iplaced.n
      reply := utVc_replyA Hτ IO.reply
      bufCover := utVc_bufCoverA Hτ IO.bufCover
      bufNative := IO.bufNative
      iplaced := IO.iplaced
      ipcPlace := IO.ipcPlace
      idleNoFault := utVc_idleNoFaultA Hτ IO.idleNoFault
      mcp := utVc_mcpA Hτ IO.mcp
      yieldRel := utVc_yieldA Hτ IO.yieldRel
      sinv := utVc_sinvA Hτ IO.sinv
      setsInH := HO.setsInH
      utIpc := HO.utIpc
      ipcTh := IO.ipcTh
      deadExt := utVc_deadExtA Hτ HO.deadExt
      specFree := utVc_specFreeA Hτ SpO.specFree
      utBlk := CO.utBlk
      unmPt := utVc_unmPtA Hτ HO.unmPt
      tabS1 := HO.tabS1
      tabExt := HO.tabExt
      specZero := utVc_specZeroA Hτ SpO.specZero
      origLive := utVc_origLiveA Hτ SpO.origLive
      nullOrig := utVc_nullOrigA Hτ SpO.nullOrig
      thPos := HO.thPos
      frBase := HO.frBase
      devFr := utVc_devFrA Hτ HO.devFr
      finCov := utVc_finCovA Hτ SpO.finCov
      idleAll := SpO.idleAll
      ipcHeapCov := IO.ipcHeapCov
      zombieNoVcpu := CO.zombieNoVcpu
      zombieTcb := CO.zombieTcb
      bufOff := HO.bufOff
      vsOk := SO.vsOk
      bufAl := utVc_bufAlA Hτ IO.bufAl
      zombieBnd := CO.zombieBnd
      devUtOff := CO.devUtOff
      sidle := utVc_sidleA Hτ ScO.sidle
      capTy := CO.capTy
      scCpu := ScO.scCpu
      scNZ := ScO.scNZ
      vcRun := ScO.vcRun
      vcSym1 := ScO.vcSym1
      runVcpu := ScO.runVcpu
      vcSym2 := ScO.vcSym2
      blkQ := utVc_blkQA Hτ blk
      heapWin := R5.heapWin
      coresAll := R5.coresAll
      ptCapIn := R5.ptCapIn
      symL := R5.symL
      fhOK := R5.fhOK
      vfh := R5.vfh
      zwf := R5.zwf
      schedValid := utVc_schedValidA Hτ R5.schedValid
      utWin := R6.utWin
      devWin := R6.devWin
      vcBack := R6.vcBack
      runBack := R6.runBack
      vcSnap := vcS
      vcOS := R6.vcOS
      userFr := utVc_userFrA Hτ R6.userFr
      frTh := R6.frTh
      bfSpec := J.bfSpec
      curVcpuNone := Hτ.vcur.trans (KSp.vcur.trans J.curVcpuNone)
      ipcSorted := IO.ipcSorted.of_q Hτ.qkeep
      activeReplyScs := IO.activeReplyScs.of_q Hτ.qkeep
      domOK := hdom
      ipiZero := hipi
      bufVs := hbv
      j5 := j5
      j7 := SO.j7 }

end

end

end Fl4ProofsA64.P3
