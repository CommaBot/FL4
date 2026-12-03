/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the whole record `JStage3A` after a creation**, from the
six input bundles (`UtAsmCapsInA`, `UtAsmSpecInA`, `UtAsmIpcInA`, `UtAsmHeapInA`, `UtAsmSchedInA`, `UtAsmSysInA`),
the creation's core post `JAtZAX` and `J5A` at the grown sets.

Every field of `JStage3A` (and of `JEntA`) is one of the six assemblies' outputs (`utRt_asm*A`), the core post or
`J5A`. The entry-invariant bundle is stated against the record at the decode's state (`Jd`, A64 P1's creation top is
there); the other five against the record at the creation start (`J`, after the caller's restart write). The two
records share every set; the grown record's IPC sets, reply stacks and SC cores are the IPC and scheduler bundles'.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtApRec5A
import Fl4ProofsA64.P3.UtAsmCapsA
import Fl4ProofsA64.P3.UtAsmSpecA
import Fl4ProofsA64.P3.UtAsmIpcA
import Fl4ProofsA64.P3.UtAsmHeapA
import Fl4ProofsA64.P3.UtAsmSchedA
import Fl4ProofsA64.P3.UtAsmSysA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H' : Heap} {OS OS' U U' Ac Pp Tb Tb' Vn : Set U64}
  {Lv Lv' : U64 → Nat} {ia ie : Nat} {N E Rp Nn En Rn Tn Cn : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {J5 J5' J7' : JSlotA S} {s0 s s' : S}
  {a0 a a' : A} {σ0 σ σ' : State Unit} {m0 m m' : McState} {x p sb fi nfi nt us aligned : U64} {win : Nat}
  {slot0 p0 sb0 nt0 us0 aligned0 : U64} {win0 : Nat} {th' : TypedHeapA} {Q : U64 → Prop}
  {P : ObjRef → Prop} {d : KernelObject}

set_option maxHeartbeats 2000000 in
/-- **The record after a creation** (module docstring). -/
theorem utRt_asmAllA
    (Jd : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s0 a0 σ0 m0)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5' J7' s a σ m)
    (IC : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (KSp : UtAsmSpecInA st Z Z' OS s s' σ σ' m m' nt us aligned win)
    (KI : UtAsmIpcInA st Z th' H H' N E Rp Bf Nn En Rn Tn Cn Q s s' σ σ' m m' P d)
    (KH : UtAsmHeapInA st Z Z' H H' OS OS' Rp Nn En Rn Bf stack (fun c => if c ∈ Cn then [] else stack c) s s'
      σ σ' m m' x p sb fi nt us aligned win)
    (KSc : UtAsmSchedInA st Z Z' s s' σ σ' m m' Tn Cn P d n)
    (KS : UtAsmSysInA st ar nA Z Z' H H' OS OS' Vn U' Pp Tb' Lv' ia ie s0 s' σ' m' slot0 p0 sb0 nt0 us0 aligned0
      win0 (Tb := Tb))
    (hth : th' = Z'.th)
    (K : JAtZAX (L := L) AR Z' s' a' σ' m')
    (j5 : J5A st Z' H' OS' s' σ' m')
    (R5 : UtRec5OutA st Z' H' s' σ') :
    ∃ Ac', JStage3A st AR Z' H' OS' U' Ac' Pp Tb' Lv' ia ie (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) Bf
      (fun c => if c ∈ Cn then [] else stack c) (fun c => if c ∈ Cn then 0#u64 else κ c) n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a' σ' m' := by
  obtain ⟨Ac', SO⟩ := utRt_asmSysA Jd KS
  have CO := utRt_asmCapsA J IC
  have SpO := utRt_asmSpecA J IC KSp
  have IO := utRt_asmIpcA J KI
  have HO := utRt_asmHeapA J IC KH
  obtain ⟨ScO, blk⟩ := utRt_asmSchedA (En := En) (Nn := Nn) J KSc
  rw [← KSc.eT, ← KSc.eC, hth] at IO
  refine ⟨Ac', ?_⟩
  exact
    { sys := SO.sys
      j := K
      tcbs := SO.tcbs
      scs := SO.scs
      sq := SO.sq
      ap := SO.ap
      pp := SO.pp
      s1 := SO.s1
      ko := SO.ko
      ptH := HO.ptH
      tabInj := SpO.tabInj
      poolOff := SO.poolOff
      objAlloc := CO.objAlloc
      idleAnchor := CO.idleAnchor
      vsVc := HO.vsVc
      sr := ScO.sr
      scCov := IO.scCov
      scSize := HO.scSize
      ep := IO.ep
      ntfn := IO.ntfn
      reply := IO.reply
      bufCover := IO.bufCover
      bufNative := IO.bufNative
      iplaced := IO.iplaced
      ipcPlace := IO.ipcPlace
      idleNoFault := IO.idleNoFault
      mcp := IO.mcp
      yieldRel := IO.yieldRel
      sinv := IO.sinv
      setsInH := HO.setsInH
      utIpc := HO.utIpc
      ipcTh := IO.ipcTh
      deadExt := HO.deadExt
      specFree := SpO.specFree
      utBlk := CO.utBlk
      unmPt := HO.unmPt
      tabS1 := HO.tabS1
      tabExt := HO.tabExt
      specZero := SpO.specZero
      origLive := SpO.origLive
      nullOrig := SpO.nullOrig
      thPos := HO.thPos
      frBase := HO.frBase
      devFr := HO.devFr
      finCov := SpO.finCov
      idleAll := SpO.idleAll
      ipcHeapCov := IO.ipcHeapCov
      zombieNoVcpu := CO.zombieNoVcpu
      zombieTcb := CO.zombieTcb
      bufOff := HO.bufOff
      vsOk := SO.vsOk
      bufAl := IO.bufAl
      zombieBnd := CO.zombieBnd
      devUtOff := CO.devUtOff
      sidle := ScO.sidle
      capTy := CO.capTy
      scCpu := ScO.scCpu
      scNZ := ScO.scNZ
      vcRun := ScO.vcRun
      vcSym1 := ScO.vcSym1
      runVcpu := ScO.runVcpu
      vcSym2 := ScO.vcSym2
      blkQ := blk
      heapWin := R5.heapWin
      coresAll := R5.coresAll
      ptCapIn := R5.ptCapIn
      symL := R5.symL
      fhOK := R5.fhOK
      zwf := R5.zwf
      schedValid := R5.schedValid
      j5 := j5
      j7 := SO.j7 }

end

end

end Fl4ProofsA64.P3
