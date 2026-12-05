/-
P3 (aarch64, A64-P3 Stage 3, s4w): **the VCPU dispatch group** (`Stage3DispBaseA`) over the unified VCPU decode
`JSyscallA.vcpuDecodeA` (labels 60–64, 67–69 on a VCPU cap).

`VcpuInA`: the data and premises of one VCPU invocation (all of `vcpuDecodeA`'s: the VCPU cap in the invoked slot, its
front-end pin, the user message words, the first extra cap, FL4's decode returning `Ok`). `VcpuOutA`: the spec outcome
(the caller's `Restart`, the VCPU perform, and for a reply the `replyFromKernel` and `Running`).

Constructors and selectors (the label is the selector; the invocation shape follows from it):
* `plain`: `ARMVCPUInjectIRQ` (61), `ReadReg` (62), `WriteReg` (63), `AckVPPI` (64), `ReadState` (67), `WriteState`
  (68): the label is neither `SetTCB` nor `Run`, and the perform is then a `DlA` step (`P3/Stage3VcpuKeepA`).
* `setTcb`: `ARMVCPUSetTCB` (60), the label equal to it; its perform is a `DcA` step (`P3/Stage3VcpuRunA`).
* `run`: `ARMVCPURun` (69), the label equal to it; the invocation's caller is the current thread, and its perform is a
  `DrA` step (`P3/Stage3VcpuRunA`: the caller ends `Running` or `runningVM`).

Named premises: [P] `VcpuPlatAgreeA`, `VcpuArchKeepsA`, `VcpuVmRootA`, `VcpuStage2RootA`; [S] `numNodes = 1`, `hCs`,
`hCsN`, `hNoS2` (the first extra cap is no Stage-2-mapped frame), `hAgreeWS` / `hAgreeRun` (`[scope limit]`:
`FrameInputAgreeA` on the 1 KiB input window when the mask is non-zero), and the decode returning `Ok` (a decode `Err`
of a VCPU cap is `DecErrSpecPA.vcpu`'s, not this group's). No new premise kind. New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3VcpuKeepA
import Fl4ProofsA64.P3.Stage3VcpuRunA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The spec outcome of a VCPU invocation** (module docstring). -/
def VcpuOutA (Z : XSetsA) (σ : Fl4SpecA64.State Unit) (call : Bool) (slot : U64)
    (P : Fl4VcpuInvocation → Prop) (rep : Prop) (σ3 : Fl4SpecA64.State Unit) : Prop :=
  ∃ (x : Fl4SpecA64.Tcb) (inv : Fl4VcpuInvocation),
    P inv ∧ σ.kheap σ.curThread = some (.tcb x) ∧
    VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu inv)) ∧
    Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
    (((.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
        (stUpdA σ σ.curThread x .restart)).1) ∨
     (rep ∧ ∃ σ2 ws,
        (.ok ws, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
          (stUpdA σ σ.curThread x .restart)).1 ∧
        ((), σ3) ∈ ((do
          Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, ws))
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1))

/-- **One VCPU invocation's data and premises** (module docstring): exactly `JSyscallA.vcpuDecodeA`'s. -/
structure VcpuInA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (n : Nat) (ar : machine.Arch A)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (label length slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) where
  vc : U64
  hP : VcpuPlatAgreeA ar
  hAK : VcpuArchKeepsA ar AR
  hVR : VcpuVmRootA st ar AR
  hS2R : VcpuStage2RootA st ar AR
  hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes
  hCsN : ∀ c ∈ Z.Cs, c.val < n
  h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1
  hslot : slot ∈ OS
  hcov : SlotCov st OS s slot
  hcap : capA st s slot = .Vcpu vc
  hvc : vc ∈ Z.V
  hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS
  hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x
  mi : MessageInfo
  sl : CslotPtr
  excaps : List (Fl4SpecA64.Cap × CslotPtr)
  buffer : Option ObjRef
  args : List U64
  hfp : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer (args.map UScalar.bv)
  hlbl : mi.miLabel = label.bv
  hlen : length.val = args.length
  hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x
  hex0 : ∀ s1, Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
    ∃ c0 sl0, excaps[0]? = some (c0, sl0) ∧ CapRelA (capA st s s1) c0
  hNoZomb : ∀ s1 ptr, Array.index_usize extra 0#usize = ok s1 → capA st s s1 = .Thread ptr →
    ∀ u ∈ OS, ∀ num, capA st s u ≠ .Zombie ptr capability.ZOMBIE_TCB num
  hNoS2 : ∀ s1 p sz r d mp ept asid va, Array.index_usize extra 0#usize = ok s1 →
    capA st s s1 = .Frame p sz r d mp ept asid va → ept = false
  hAgreeWS : ∀ s1 p sz r mp ept asid va offset mask,
    Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
    capA st s s1 = .Frame p sz r false mp ept asid va →
    args[0]? = some offset → args[1]? = some mask → mask ≠ 0#u64 →
    FrameInputAgreeA st s σ (wa p offset)
  hAgreeRun : ∀ ptr sz rights mp ept asid va offset in_mask,
    capA st s (sbWordA (L.curW s)) = .Frame ptr sz rights false mp ept asid va →
    args[0]? = some offset → args[1]? = some in_mask → in_mask ≠ 0#u64 →
    FrameInputAgreeA st s σ (wa ptr offset)
  s3 : S
  a3 : A
  hdec : syscall.decode_invocation st ar s a label length slot (.Vcpu vc) blk call don fp buf extra =
    ok (core.result.Result.Ok (), s3, a3)

/-- **The VCPU arms in scope** (module docstring).

Coverage of the VCPU surface (s4w):
* Labels 60-69, including `ARMVCPU_Run` (69), refine at the **body / dispatch level**: the three constructors give the
  decode's spec outcome and the body-end record (`A64RelS3`, with `BodyOKA` from the `DlA` / `DcA` / `DrA` frames).
* `runExit` and `runVppi` (the VM-exit entries) refine **end to end**: `P3/Stage3VcpuExitWireA` wires
  `JStage3A.vcpuRunExitA` / `vcpuRunVppiA` into `kernelEntry_recGA`.
* The `finish` after the body carries the ratified [S4] `hNative` (`kernelEntry_recGA`'s `hNat`: after `schedule` and
  `activate_thread` the current thread is not `runningVM`), so an `ARMVCPU_Run` whose caller stays current and resumes
  the guest is **outside** that top (a guest-resume `finish` variant is not provided).
* `vgic`, `vppi`, `vcpuExit` and `vcpuFault` (the other four `KGuestA` bodies) are **deferred** to the S4 guest-lifecycle
  follow-up: no record theorem exists for them yet. -/
inductive VcpuScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (n : Nat) (ar : machine.Arch A) (s : S)
    (a : A) (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | plain (label length slot : U64) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (I : VcpuInA st AR Z OS n ar s a σ label length slot blk call don fp buf extra)
      (h60 : label ≠ fl4_abi.label.ARMVCPUSetTCB) (h69 : label ≠ fl4_abi.label.ARMVCPURun) :
      VcpuScopeA AR Z OS n ar s a σ label length slot blk call don fp buf extra (VcpuOutA Z σ call slot VcpuPlainA True)
  | setTcb (label length slot : U64) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (I : VcpuInA st AR Z OS n ar s a σ label length slot blk call don fp buf extra)
      (hl : label = fl4_abi.label.ARMVCPUSetTCB) :
      VcpuScopeA AR Z OS n ar s a σ label length slot blk call don fp buf extra
        (VcpuOutA Z σ call slot (fun inv => ∃ v t, inv = .setTcb v t) False)
  | run (label length slot : U64) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (I : VcpuInA st AR Z OS n ar s a σ label length slot blk call don fp buf extra)
      (hl : label = fl4_abi.label.ARMVCPURun) :
      VcpuScopeA AR Z OS n ar s a σ label length slot blk call don fp buf extra
        (VcpuOutA Z σ call slot (fun inv => ∃ v fr o i p g, inv = .run v σ.curThread fr o i p g) False)

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The VCPU group is sound.** -/
theorem VcpuScopeA.sound (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : VcpuScopeA st AR Z OS n ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | plain I h60 h69 =>
    obtain ⟨x, inv, hw', Ac', σ3, hx, hpin, hst, hperf, J3, hshape, -, -⟩ :=
      J.vcpuDecodeA hA hM hPl hfm I.hP I.hAK I.hVR I.hS2R I.hCs I.hCsN I.h1
        J.toJStage3EntryA.curNotVmA I.hslot I.hcov I.hcap I.hvc I.hext I.hSC I.hfp I.hlbl I.hlen I.hargs I.hex0
        I.hNoZomb I.hNoS2 I.hAgreeWS I.hAgreeRun I.hdec
    have hpl := hshape h60 h69
    obtain ⟨hB, hcur⟩ := Sched.BodyOKA.ofVcpuPlain J hx hpl hperf
    refine ⟨core.result.Result.Ok (), I.s3, I.a3, σ3, by rw [I.hcap]; exact I.hdec,
      ⟨x, inv, hpl, hx, hpin, hst, hperf.imp_right fun h => ⟨trivial, h⟩⟩,
      Sched.curW_keptA J.toJStage3A J3 hcur, A64RelS3.ofJ J3 hB, fun h => nomatch h⟩
  | setTcb I hl =>
    obtain ⟨x, inv, hw', Ac', σ3, hx, hpin, hst, -, J3, -, hsh, -⟩ :=
      J.vcpuDecodeA hA hM hPl hfm I.hP I.hAK I.hVR I.hS2R I.hCs I.hCsN I.h1
        J.toJStage3EntryA.curNotVmA I.hslot I.hcov I.hcap I.hvc I.hext I.hSC I.hfp I.hlbl I.hlen I.hargs I.hex0
        I.hNoZomb I.hNoS2 I.hAgreeWS I.hAgreeRun I.hdec
    obtain ⟨⟨v, t, hinv⟩, hp⟩ := hsh hl
    subst hinv
    obtain ⟨hB, hcur⟩ := Sched.BodyOKA.ofVcpuSetTcb J hx hp
    refine ⟨core.result.Result.Ok (), I.s3, I.a3, σ3, by rw [I.hcap]; exact I.hdec,
      ⟨x, _, ⟨v, t, rfl⟩, hx, hpin, hst, Or.inl hp⟩,
      Sched.curW_keptA J.toJStage3A J3 hcur, A64RelS3.ofJ J3 hB, fun h => nomatch h⟩
  | run I hl =>
    obtain ⟨x, inv, hw', Ac', σ3, hx, hpin, hst, -, J3, -, -, hrn⟩ :=
      J.vcpuDecodeA hA hM hPl hfm I.hP I.hAK I.hVR I.hS2R I.hCs I.hCsN I.h1
        J.toJStage3EntryA.curNotVmA I.hslot I.hcov I.hcap I.hvc I.hext I.hSC I.hfp I.hlbl I.hlen I.hargs I.hex0
        I.hNoZomb I.hNoS2 I.hAgreeWS I.hAgreeRun I.hdec
    obtain ⟨⟨v, fr, o, i, p, g, hinv⟩, hp⟩ := hrn hl
    subst hinv
    have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    rw [← ct] at hp hpin
    obtain ⟨hB, hcur⟩ := Sched.BodyOKA.ofVcpuRun J hx hp
    refine ⟨core.result.Result.Ok (), I.s3, I.a3, σ3, by rw [I.hcap]; exact I.hdec,
      ⟨x, _, ⟨v, fr, o, i, p, g, rfl⟩, hx, hpin, hst, Or.inl hp⟩,
      Sched.curW_keptA J.toJStage3A J3 hcur, A64RelS3.ofJ J3 hB, fun h => nomatch h⟩

open Fl4Spec Fl4SpecA64 Classical in
/-- **`InvSpecA` from a pinned operation and a spec outcome** (`InvSpecA.ofPin` with any `PerfSpecA`). -/
theorem InvSpecA.ofPinPerfA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {σ σ1 σ' : State Unit} {slot : U64}
    {call blk don : Bool} {oper : Fl4Invocation} (pin : DecPinA call th σ slot oper)
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA th σ slot mi sl c excaps buffer args) (cptr : CapRef)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : PerfSpecA blk call don true oper σ.curThread σ1 σ') :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨mi0, sl0, c0, ex0, b0, a0, F0, hdec⟩ := pin
  have e1 := single_fstA (F0.hmi.symm.trans F.hmi)
  subst e1
  have e2 := cslotAddrA_inj hP F0.habs F.habs (F0.hslot.symm.trans F.hslot)
  subst e2
  have e3 := single_fstA (F0.hcap.symm.trans F.hcap)
  have e4 := single_fstA (F0.hbuf.symm.trans F.hbuf)
  subst e3 e4
  have e5 := Except.ok.inj (single_fstA (F0.hex.symm.trans F.hex))
  have e6 := single_fstA (F0.hargs.symm.trans F.hargs)
  subst e5 e6
  exact ⟨oper, σ1, hdec cptr, hset, hperf, fun h => by cases h⟩

/-- The VCPU front-end pin is the dispatch front-end pin. -/
theorem VcpuDecPinA.toDecPinA {call : Bool} {th : TypedHeapA} {σ : State Unit} {slot : U64} {oper : Fl4Invocation}
    (h : VcpuDecPinA call th σ slot oper) : DecPinA call th σ slot oper := by
  obtain ⟨mi, sl, c, ex, b, a, F, hd⟩ := h
  exact ⟨mi, sl, c, ex, b, a, ⟨F.hmi, F.hslot, F.habs, F.hcap, F.hbuf, F.hex, F.hargs⟩, hd⟩

theorem VcpuInA.done_true {ar : machine.Arch A} {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {n : Nat}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {label length slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : VcpuInA st AR Z OS n ar s a σ label length slot blk call don fp buf extra)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A}
    (hd : syscall.decode_invocation st ar s a label length slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a'))
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted)) :
    done = true := by
  rw [I.hcap] at hd
  have hr : r = core.result.Result.Ok () := (Prod.mk.inj (okinj (hd.symm.trans I.hdec))).1
  rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
  · exact h2
  · rw [hr] at h2; cases h2

open Fl4Spec Fl4SpecA64 Classical in
/-- **A VCPU invocation whose perform returns `[]`** (`InvSpecA`, the first `PerfSpecA` disjunct). -/
theorem VcpuInv.invSpec0 (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {call blk don : Bool} {slot : U64} {σ1 σ' : State Unit} {inv : Fl4VcpuInvocation}
    (hpin : VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu inv)))
    (hst : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hp : (.ok [], σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run σ1).1)
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject (.vcpu inv)) =
      fl4ArchPerformInvocation (.vcpu inv) := by
    cases blk <;> cases call <;> cases don <;> rfl
  refine InvSpecA.ofPinPerfA J.j.1.place hpin.toDecPinA F cptr hst ?_
  unfold PerfSpecA
  rw [if_pos rfl, run]
  exact ⟨[], Or.inl ⟨hp, fun _ _ _ => rfl⟩⟩

/-- **The VCPU group's `InvSpecA`** (the shape of `JSyscallA.invocationA`'s `hScope`). -/
theorem VcpuScopeA.invSpecA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : VcpuScopeA st AR Z OS n ar s a σ lbl len slot blk call don fp buf extra Out)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  cases h with
  | plain I h60 h69 =>
    have hdn := I.done_true hd hdone
    subst hdn
    obtain ⟨x, inv, hpl, hx, hpin, hst, hperf⟩ := hOut
    rcases hperf with hp | ⟨-, σ2, ws, hp, hrep⟩
    · exact VcpuInv.invSpec0 J hpin hst hp F cptr
    · have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject (.vcpu inv)) =
          fl4ArchPerformInvocation (.vcpu inv) := by
        cases blk <;> cases call <;> cases don <;> rfl
      obtain ⟨x2, hx2, hs2⟩ := vcpuPlain_restartAt hx hpl hp hrep
      have getSt : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) := by
        show threadGet (Z := Unit) Tcb.tcbState σ.curThread σ2 = _
        rw [threadGet_eqA Tcb.tcbState hx2, hs2]
      refine InvSpecA.ofPinPerfA J.j.1.place hpin.toDecPinA F cptr hst ?_
      unfold PerfSpecA
      rw [if_pos rfl, run]
      refine ⟨ws, Or.inr ⟨σ2, hp, ?_⟩⟩
      unfold epiSpecA
      rw [nd_bind_oneA getSt]
      exact hrep
  | setTcb I hl =>
    have hdn := I.done_true hd hdone
    subst hdn
    obtain ⟨x, inv, -, hx, hpin, hst, hperf⟩ := hOut
    rcases hperf with hp | ⟨h, -⟩
    · exact VcpuInv.invSpec0 J hpin hst hp F cptr
    · exact h.elim
  | run I hl =>
    have hdn := I.done_true hd hdone
    subst hdn
    obtain ⟨x, inv, -, hx, hpin, hst, hperf⟩ := hOut
    rcases hperf with hp | ⟨h, -⟩
    · exact VcpuInv.invSpec0 J hpin hst hp F cptr
    · exact h.elim

end

end

end Fl4ProofsA64.P3
