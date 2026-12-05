/-
P3 (aarch64, Stage 4 line vsx-A): **the Stage-2 frame map at a syscall entry** (twin of `Stage3T3ArmHiA`).

`decFrame_s2A`: `vspace::decode_frame` of an `ARMPageMap` with an `Ept` extra cap is `ept::map_frame` (after
`ept::root`), and `JSyscallA.frameMapS2A`: the invocation equation from the decode-site results.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `S2IpaE`; the arm's; `hinv` (decode site).
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmFrMapS2A
import Fl4ProofsA64.P3.Stage3T3DecEqA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

section
variable {ar : machine.Arch A} {s : S} {a : A} {length slot buf : U64} {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {x0 : U64}

/-- **A frame map with an `Ept` extra cap** is `ept::map_frame` at the root and ASID `ept::root` returned. -/
theorem decFrame_s2A {fp rt asid va : U64} {sz : capability.FrameSize} {dev mp e : Bool}
    (hx : vspace.extra extra 0#usize = ok (some x0)) (hlen : length ≥ 3#u64)
    {vaddr rmask attr vm : U64} (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok rmask)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok attr)
    {rr : capability.Rights} (hr : capability.Rights.from_word rmask = ok rr)
    (hvm : capability.mask_vm_rights rt rr = ok vm)
    {p1 asid1 va1 : U64} {mp1 : Bool} (hc : obj.Slot.cap st x0 s = ok (.Ept p1 0#u64 mp1 asid1 va1))
    (hrt : ept.root st s (.Ept p1 0#u64 mp1 asid1 va1) 1#u64 = ok (core.result.Result.Ok (p1, asid1)))
    (hg : asid ≠ 0#u64 → e = true) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length slot (.Frame fp sz rt dev mp e asid va) call buf
        extra =
      ept.map_frame st ar s a p1 asid1 vaddr vm attr fp sz rt dev asid va slot := by
  unfold vspace.decode_frame
  simp only [vspace.as_frame, cur_thread_ok, bind_ok, ↓reduceIte]
  unfold vspace.decode_page_map
  simp only [cur_thread_ok, bind_ok, hx, if_pos hlen, h0, h1, h2, hr, hvm, hc, hrt,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte, ite_self]
  by_cases hz : asid = 0#u64
  · subst hz
    simp
  · have := hg hz
    subst this
    simp [bne_iff_ne.2 hz]

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Frame map into a Stage-2 root**, at a syscall entry (the invocation equation from the decode-site results). -/
theorem JSyscallA.frameMapS2A
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {x0 : U64}
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    {dc : capability.Cap} {ex : Aeneas.Std.Array obj.Slot 3#usize} {s3 : S} {a3 : A} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) (hIpa : S2IpaE ar a)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (hCn : ∃ pc, cte.1 = specPtr pc ∧ Z.th pc = some (.cnode cte.2.length))
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (FP : FrPlA sz fp mp asid) (hemp : e = mp) (p1 asid1 va1 : U64) (mp1 : Bool) (h16 : asid1.val < 2 ^ 16)
    (hx0 : x0 ∈ OS) (hx0c : capA st s x0 = .Ept p1 0#u64 mp1 asid1 va1)
    (hrt : ept.root st s (.Ept p1 0#u64 mp1 asid1 va1) 1#u64 = ok (core.result.Result.Ok (p1, asid1)))
    (vaddr rightsMask vm attr : U64)
    (hvmRange : vm = capability.VM_KERNEL_ONLY ∨ vm = capability.VM_READ_ONLY ∨ vm = capability.VM_READ_WRITE)
    (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageMapAt (Z := Unit) cte (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va) (specPtr p1) (asidOfA asid1) vaddr.bv rightsMask.bv attr.bv)).run σ)
    (d : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s dc ex)
    (hres : ept.map_frame st ar s a p1 asid1 vaddr vm attr fp sz rt dev asid va (cslotAddrA cte) =
      ok (core.result.Result.Ok (), s3, a3))
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
    {callD : Bool} {lenD bufD : U64}
    (hx : vspace.extra ex 0#usize = ok (some x0)) (hlen : lenD ≥ 3#u64)
    (h0 : msg.syscall_arg st s (L.curW s) bufD 0#u64 = ok vaddr)
    (h1 : msg.syscall_arg st s (L.curW s) bufD 1#u64 = ok rightsMask)
    (h2 : msg.syscall_arg st s (L.curW s) bufD 2#u64 = ok attr)
    {rr : capability.Rights} (hr : capability.Rights.from_word rightsMask = ok rr)
    (hvm : capability.mask_vm_rights rt rr = ok vm) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D' : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len (cslotAddrA cte)
        (.Frame fp sz rt dev mp e asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov ((capAtA_eq (st := st) _ _).symm.trans hcap) hext hSC
      (lbl := fl4_abi.label.ARMPageMap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  have hg : asid ≠ 0#u64 → e = true := fun hz => hemp.trans (FP.mz.2 hz)
  have hinv : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap lenD (cslotAddrA cte)
      (.Frame fp sz rt dev mp e asid va) false callD false false bufD ex = ok (core.result.Result.Ok (), s3, a3) := by
    rw [decInv_frameA ar s a _ lenD _ fp sz rt dev mp e asid va false callD false false bufD ex,
      decFrame_s2A hx hlen h0 h1 h2 hr hvm (by rw [capA_eq, hx0c]) hrt hg]
    exact hres
  refine JStage3A.frameMapS2A (ar := ar) (J := J.toJStage3A) (RS := RS) (hA := hA) (hPl := hPl) (hIpa := hIpa)
    (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE)
    (cte := cte) (hab := hab) (hCn := hCn) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev)
    (mp := mp) (e := e) (hcap := hcap) (FP := FP) (hemp := hemp) (p1 := p1) (asid1 := asid1) (va1 := va1)
    (mp1 := mp1) (h16 := h16) (hx0 := hx0) (hx0c := hx0c) (hrt := hrt) (vaddr := vaddr) (rightsMask := rightsMask)
    (vm := vm) (attr := attr) (hvmRange := hvmRange) (hvmEq := hvmEq) (hD := hD) (d := d) (hres := hres)
    (fin := fun _ _ σ3 _ _ _ => D' hinv σ3)

end

end

end

end Fl4ProofsA64.P3
