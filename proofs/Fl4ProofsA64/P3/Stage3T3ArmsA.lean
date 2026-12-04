/-
P3 (aarch64, A64-P3 Stage 3, T3 step 2): **the cap-writing VSpace arms at a syscall entry**, their `fin` (or
`sysl` / `symL`) discharged by `JSyscallA.decodeFinA` and their `RsSiteA` built from the record
(`JStage3A.rsSiteA`). Each `JSyscallA.<arm>` is `JStage3A.<arm>` with the same conclusion, `J7R2A` at `hPl.ipa`.
What remains per arm is the decode site: the invoked slot's `SlotCov`, the extra slots (`hext` / `hSC`) and the arm's
own lookup facts.

Generated from the arm signatures (WS/handoff/tools/gen_t3arms.py).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; those of each arm.
-/
import Fl4ProofsA64.P3.Stage3ArmFrMapA
import Fl4ProofsA64.P3.Stage3ArmFrUnmMA
import Fl4ProofsA64.P3.Stage3ArmFrUnmXA
import Fl4ProofsA64.P3.Stage3ArmFrUnmZA
import Fl4ProofsA64.P3.Stage3ArmFrUnmA
import Fl4ProofsA64.P3.Stage3ArmPtMapA
import Fl4ProofsA64.P3.Stage3ArmPtUnmMA
import Fl4ProofsA64.P3.Stage3ArmPtUnmUA
import Fl4ProofsA64.P3.Stage3ArmPtUnmXA
import Fl4ProofsA64.P3.Stage3ArmAssignA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.VsArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Frame map, Stage 1**, at a syscall entry. -/
theorem JSyscallA.frameMapS1A
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s s3 : S}
    {a a3 : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {fp asid0 va0 rt : U64}
    {sz : capability.FrameSize}
    {dev mp : Bool}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0)
    (FP : FrPlA sz fp mp asid0)
    (slbl : Fl4SpecA64.Data)
    (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageMap)
    (length buf : U64)
    (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (call : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (x0 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
      (.Frame fp sz rt dev mp false asid0 va0) call buf extra = ok (core.result.Result.Ok (), s3, a3))
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (ivp : _) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ =
        ({(.ok (.invokePage ivp), σ)}, False) ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) ivp
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len (cslotAddrA cte) (.Frame fp sz rt dev mp false asid0 va0) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov ((capAtA_eq (st := st) _ _).symm.trans hcap) hext hSC (lbl := fl4_abi.label.ARMPageMap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameMapS1A (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (K := K) (hnvm := hnvm) (cte := cte) (hab := hab) (hcap := hcap) (FP := FP) (slbl := slbl) (hl := hl) (length := length) (buf := buf) (args := args) (hlen := hlen) (hargs := hargs) (call := call) (extra := extra) (x0 := x0) (hx0 := hx0) (exs := exs) (hex := hex) (hS1 := hS1) (hHi := hHi) (hdec := hdec)
    (fin := fun _ σ3 _ _ _ _ _ _ => D (bB := false) (bD := false) (bF := false)
      ((decInv_frameA ar s a _ length _ fp sz rt dev mp false asid0 va0 false call false false buf extra).trans hdec) σ3)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Frame unmap** (nonzero ASID), at a syscall entry. -/
theorem JSyscallA.frameUnmapS1A
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hK : Aligned (L.ksb s))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64)
    (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev : Bool)
    (h0 : asid ≠ 0#u64)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false asid va)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true false asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len (cslotAddrA cte) (.Frame fp sz rt dev true false asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameUnmapS1A (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (K := K) (hnvm := hnvm) (hTO := hTO) (hK := hK) (hT := hT) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (h0 := h0) (hcap := hcap) (hS1 := hS1)
    (fin := fun _ _ σ3 _ _ hd _ => D (bB := false) (bD := false) (bF := false)
      ((decInv_frameA ar s a _ length _ fp sz rt dev true false asid va false call false false buf ex).trans hd) σ3)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Frame unmap** (nonzero ASID), at a syscall entry. -/
theorem JSyscallA.frameUnmapXA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a)
    (length buf : U64)
    (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev isEpt : Bool)
    (h0 : asid ≠ 0#u64)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va)
    (k : Fl4SpecA64.ExtRootKind)
    (hkA : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
        (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len (cslotAddrA cte) (.Frame fp sz rt dev true isEpt asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameUnmapXA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hK := hK) (hT := hT) (hIpa := hIpa) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (h0 := h0) (hcap := hcap) (k := k) (hkA := hkA)
    (fin := fun _ _ σ3 _ _ hd _ => D (bB := false) (bD := false) (bF := false)
      ((decInv_frameA ar s a _ length _ fp sz rt dev true isEpt asid va false call false false buf ex).trans hd) σ3)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Frame unmap with ASID 0**, at a syscall entry. -/
theorem JSyscallA.frameUnmapZA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (length buf : U64)
    (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (fp rt va : U64)
    (sz : capability.FrameSize)
    (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false 0#u64 va)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true false 0#u64 va) call buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len (cslotAddrA cte) (.Frame fp sz rt dev true false 0#u64 va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameUnmapZA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (va := va) (sz := sz) (dev := dev) (hcap := hcap)
    (fin := fun _ s3 σ3 _ hset _ => ?_)
  obtain ⟨x0, -, heq, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hd : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) (.Frame fp sz rt dev true false 0#u64 va) call buf ex =
      ok (core.result.Result.Ok (), s3, a) := by
    rw [page_unmap0_eqA ar s a length (cslotAddrA cte) fp rt va sz dev call buf ex, heq, bind_ok, hset, bind_ok]
  obtain ⟨_, S1, Y, -, -, C⟩ := D (bB := false) (bD := false) (bF := false)
    ((decInv_frameA ar s a _ length _ fp sz rt dev true false 0#u64 va false call false false buf ex).trans hd) σ3
  exact ⟨S1, Y, C⟩

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Frame unmap with ASID 0**, at a syscall entry. -/
theorem JSyscallA.frameUnmapS2ZA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (length buf : U64)
    (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (fp rt va : U64)
    (sz : capability.FrameSize)
    (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true true 0#u64 va)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true true 0#u64 va) call buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
        (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len (cslotAddrA cte) (.Frame fp sz rt dev true true 0#u64 va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameUnmapS2ZA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (va := va) (sz := sz) (dev := dev) (hcap := hcap)
    (fin := fun _ s3 σ3 _ hset _ => ?_)
  obtain ⟨x0, -, heq, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hd : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) (.Frame fp sz rt dev true true 0#u64 va) call buf ex =
      ok (core.result.Result.Ok (), s3, a) := by
    rw [page_unmapS20_eqA ar s a length (cslotAddrA cte) fp rt va sz dev call buf ex, heq, bind_ok, hset, bind_ok]
  obtain ⟨_, S1, Y, -, -, C⟩ := D (bB := false) (bD := false) (bF := false)
    ((decInv_frameA ar s a _ length _ fp sz rt dev true true 0#u64 va false call false false buf ex).trans hd) σ3
  exact ⟨S1, Y, C⟩

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Unmap of an unmapped frame**, at a syscall entry. -/
theorem JSyscallA.frameUnmapUA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (length buf : U64)
    (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev isEpt : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev false isEpt asid va)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev false isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s2, a) ∧
      ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt)
        (frameSizeOfA sz) dev none)) cte (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len (cslotAddrA cte) (.Frame fp sz rt dev false isEpt asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameUnmapUA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (hcap := hcap)
    (symL := fun s2 hs2 => ?_) (sysl := fun s2 hs2 => ?_)
  all_goals
    obtain ⟨x0, -, heq, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
      RS.sym RS.run hnvm RS.cur RS.vs RS.vc
    have hd : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) (.Frame fp sz rt dev false isEpt asid va) call
        buf ex = ok (core.result.Result.Ok (), s2, a) := by
      rw [page_unmapU_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev isEpt call buf ex, heq, bind_ok, hs2,
        bind_ok]
    obtain ⟨_, S1, Y, -⟩ := D (bB := false) (bD := false) (bF := false)
      ((decInv_frameA ar s a _ length _ fp sz rt dev false isEpt asid va false call false false buf ex).trans hd) σ
  · exact Y
  · exact S1

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Page-table map, Stage 1**, at a syscall entry. -/
theorem JSyscallA.ptMapS1A
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s s3 : S}
    {a a3 : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ptr asid0 va0 : U64}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (hS2 : ptr ∉ S2PgE Z.X Z.T2)
    (hY : ptr ∉ Z.Y)
    (slbl : Fl4SpecA64.Data)
    (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageTableMap)
    (length buf : U64)
    (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (x0 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hdec : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr false asid0 va0) buf extra = ok (core.result.Result.Ok (), s3, a3))
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (ivp : Fl4SpecA64.PageTableInvocation) (σ3 : Fl4SpecA64.State Unit)
      (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nL : Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA false asid0 va0)) exs).run σ =
        ({(.ok (.invokePageTable ivp), σ)}, False) ∧
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) ivp (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } H OS U Ac' Pp Tb' Lv' ia ie N E
        Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableMap len (cslotAddrA cte) (.PageTable ptr false asid0 va0) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov ((capAtA_eq (st := st) _ _).symm.trans hcap) hext hSC (lbl := fl4_abi.label.ARMPageTableMap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.ptMapS1A (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (cte := cte) (hab := hab) (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (slbl := slbl) (hl := hl) (length := length) (buf := buf) (args := args) (hlen := hlen) (hargs := hargs) (extra := extra) (x0 := x0) (hx0 := hx0) (exs := exs) (hex := hex) (hS1 := hS1) (hHi := hHi) (hdec := hdec)
    (fin := fun _ σ3 _ _ _ _ => D (bB := false) (bC := false) (bD := false) (bF := false)
      ((decInv_ptA ar s a _ length _ ptr false asid0 va0 false false false false buf extra).trans hdec) σ3)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Page-table unmap**, at a syscall entry. -/
theorem JSyscallA.ptUnmapS1A
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64)
    (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableUnmap len (cslotAddrA cte) (.PageTable ptr true asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageTableUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.ptUnmapS1A (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hK := hK) (hT := hT) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap) (hf := hf) (hS1 := hS1)
    (fin := fun _ _ σ3 _ _ hd _ => D (bB := false) (bC := false) (bD := false) (bF := false)
      ((decInv_ptA ar s a _ length _ ptr true asid va false false false false buf ex).trans hd) σ3)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Page-table unmap**, at a syscall entry. -/
theorem JSyscallA.ptUnmapXA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a)
    (length buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64)
    (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (k : Fl4SpecA64.ExtRootKind)
    (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hkR1 : k ≠ .stage1)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableUnmap len (cslotAddrA cte) (.PageTable ptr true asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageTableUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.ptUnmapXA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hK := hK) (hT := hT) (hIpa := hIpa) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap) (hf := hf) (k := k) (hkR := hkR) (hkR1 := hkR1)
    (fin := fun _ _ σ3 _ _ hd _ => D (bB := false) (bC := false) (bD := false) (bF := false)
      ((decInv_ptA ar s a _ length _ ptr true asid va false false false false buf ex).trans hd) σ3)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Unmap of an unmapped page table**, at a syscall entry. -/
theorem JSyscallA.ptUnmapUA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (length buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr false asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr false asid va) buf ex = ok (core.result.Result.Ok (), s2, a) ∧
      ((), σ2) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit)
        (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableUnmap len (cslotAddrA cte) (.PageTable ptr false asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageTableUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.ptUnmapUA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hcap := hcap) (hf := hf)
    (fin := fun s2 σ2 hs2 => ?_)
  obtain ⟨x0, -, heq, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hd : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte) (.PageTable ptr false asid va) buf ex =
      ok (core.result.Result.Ok (), s2, a) := by
    rw [pt_unmapU_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, heq, bind_ok, hs2, bind_ok]
  obtain ⟨_, S1, Y, -, -, C⟩ := D (bB := false) (bC := false) (bD := false) (bF := false)
    ((decInv_ptA ar s a _ length _ ptr false asid va false false false false buf ex).trans hd) σ2
  exact ⟨S1, Y, C⟩

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **ASIDPool Assign**, at a syscall entry. -/
theorem JSyscallA.asidAssignA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (p base : U64)
    (hpool : capA st s (cslotAddrA cte) = .AsidPool p base)
    (length buf : U64)
    (block call cd fp : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (dst : Fl4SpecA64.CslotPtr)
    (hd : AbsSlotA Z.th dst)
    (hex : vspace.extra ex 0#usize = ok (some (cslotAddrA dst)))
    (k : Fl4SpecA64.ExtRootKind)
    (root oldAsid oldVa : U64)
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
    (htab : ∀ hi : U64, hi.val = base.val / 512 → L.mem s (atAF (L.ksb s) hi) = p)
    (hp0 : p ≠ 0#u64)
    (i : U64)
    (hsearch : vspace.decode_loop1 st s base p 0#u64 = ok i)
    (hfull : i ≠ 512#u64)
    -- [J] (record edit #8) see `JStage3A.asidAssignA`
    (hKt : k = .high → ∀ s3 : S, syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length
        (cslotAddrA cte) (.AsidPool p base) block call cd fp buf ex = ok (core.result.Result.Ok (), s3, a) →
      ∀ (T : Set U64) (Lv' : U64 → Nat), VsTyR st (L.ksb s3) (PoolSet st Pp s3) ∅ (Z.S1 ∪ T) Lv' s3 →
      ∀ b, BufW Bf b → ¬ VsR (L.ksb s3) (utVsPtA st Pp (Z.S1 ∪ T) Lv' s3) b)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (Ac' Tb' : Set U64) (Lv' : U64 → Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
        (.AsidPool p base) block call cd fp buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (∀ (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef) (c0 : Fl4SpecA64.CslotPtr)
          (rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)),
        (.ok (assignInvA k (specPtr p) dst (asidOfA (wa base i))), σ) ∈ ((fl4ArchDecodeInvocation (Z := Unit)
          calling (archL .armASIDPoolAssign) args xSlot c0 (.asidPoolCap (specPtr p) (asidOfA base))
          ((.archObjectCap (assignRootCapA k (specPtr root) none), dst) :: rest)).run σ).1) ∧
      (.ok ([] : List Fl4SpecA64.Data), σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb' Lv' ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign len (cslotAddrA cte) (.AsidPool p base) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hpool) hext hSC (lbl := fl4_abi.label.ARMASIDPoolAssign) (Or.inr (Or.inr (Or.inl ⟨p, base, rfl, rfl⟩)))
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.asidAssignA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (cte := cte) (hab := hab) (p := p) (base := base) (hpool := hpool) (length := length) (buf := buf) (block := block) (call := call) (cd := cd) (fp := fp) (ex := ex) (dst := dst) (hd := hd) (hex := hex) (k := k) (root := root) (oldAsid := oldAsid) (oldVa := oldVa) (hcap := hcap) (htab := htab) (hp0 := hp0) (i := i) (hsearch := hsearch) (hfull := hfull) (hKt := hKt)
    (fin := fun _ _ σ3 _ hd _ => D hd σ3)

end

end

end

end Fl4ProofsA64.P3
