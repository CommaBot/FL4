/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the CNode dispatch group** (`Stage3DispBaseA`): Copy / Mint, Move /
Mutate and Rotate on their success paths. Generated (WS/handoff/tools/gen_t3disp.py).

Also **CNode Revoke / Delete** on their `Ok` returns (`cnodeDelRv`, from `JSyscallA.cnodeRevokeAsmA` /
`cnodeDeleteAsmA`, ending in `BodyEndA`) and on their `Preempted` returns (`cnodeDelRvPre`: `DelBodyEndA` keeps only
`BodyPreA`, so the arm ends in `A64RelPS3` via `BodyPreA.toPP`; `CnScopeA.sound` gives the record by result,
`DispPostRA`). The arm's platform premises (`DelPlatA` [P], `hCl` [P], `hCs` [S]) and the
`CounterStepA` fact are inputs of the constructor; `soundOk` needs `PlainStore` (the Frame finaliser hook).

Pending lift: CancelBadgedSends, the other `Err` returns.
-/
import Fl4ProofsA64.P3.Stage3T3ArmsCnA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3T3DecEqA
import Fl4ProofsA64.P3.Stage3DelAsmTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem BodyPreA.toPP {σ : State Unit} {m : McState} (h : BodyPreA σ m) : BodyPPA σ m :=
  ⟨h.validTime, fun y n hk ha _ => h.ready y n hk ha, h.ctAct, h.sw, h.scNotIdle, h.owner⟩

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **The Cn arms in scope** (module docstring), indexed by the invocation (label, length, slot, flags, buffer, extra
slots) and the spec outcome. -/
inductive CnScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (ar : machine.Arch A) (nA : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) (Clock : A → Fl4SpecA64.MachineState → Prop) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | cnodeCopy
      {ps pd : U64}
      {nc : capability.Cap}
      {anc : Fl4SpecA64.Cap}
      {slot : U64}
      {p r gs g : U64}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {lbl length buf index depth x0 : U64}
      {si sdp : U64}
      {root : capability.Cap}
      {bB bC bD : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (ss sd : Fl4SpecA64.CslotPtr)
      (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
      (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
      (hsn : capA st s (cslotAddrA ss) ≠ .Null)
      (hdn : capA st s (cslotAddrA sd) = .Null)
      (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
      (hwf : CapWfA nc)
      (hanc : CapEqA nc anc)
      (hw : CapRt.EncWf nc)
      (hn : nc ≠ .Null)
      (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss)))
      (hal : UA nc (capA st s (cslotAddrA ss)))
      (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
      (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
      (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
      (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
      (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
      (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
      (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
      (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
      (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
      (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc)
      (hsci : NoIdleCapV m n anc)
      (hslot : slot ∈ OS)
      (hslc : capA st s slot = .CNode p r gs g)
      (hlb : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
      (hl4 : ¬ length < 4#u64)
      (hl2 : ¬ length < 2#u64)
      (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
      (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
      (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
      (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (h0 : x0 ≠ 0#u64)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
      (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
      (hroot : obj.Slot.cap st x0 s = ok root)
      (hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ()))
      (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
      (hcop : cnode.copied_cap st s lbl length buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, false)))
      (hcov : SlotCov st OS s slot)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ slot (.invokeCNode (.insertCall anc ss sd))) :
      CnScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl length slot bB bC bD false buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd (stUpdA σ σ.curThread x .restart)).1)
  | cnodeMove
      {ps pd : U64}
      {nc : capability.Cap}
      {ac : Fl4SpecA64.Cap}
      {slot : U64}
      {p r gs g : U64}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {lbl length buf index depth x0 : U64}
      {si sdp : U64}
      {root : capability.Cap}
      {bB bC bD : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (ss sd : Fl4SpecA64.CslotPtr)
      (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
      (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
      (hsn : capA st s (cslotAddrA ss) ≠ .Null)
      (hdn : capA st s (cslotAddrA sd) = .Null)
      (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
      (hca : CapRelA nc ac)
      (hw : CapRt.EncWf nc)
      (hn : nc ≠ .Null)
      (hD : DerivA nc (capA st s (cslotAddrA ss)))
      (hal : UA nc (capA st s (cslotAddrA ss)))
      (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
      (hbd : badgeA nc = badgeA (capA st s (cslotAddrA ss)))
      (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
      (hno : CapObjOkA Z nc)
      (hok : CapOkA σ.interruptIrqNode sd ac)
      (hsci : NoIdleCapV m n ac)
      (hslot : slot ∈ OS)
      (hslc : capA st s slot = .CNode p r gs g)
      (hlb : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate)
      (hl4 : ¬ length < 4#u64)
      (hl2 : ¬ length < 2#u64)
      (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
      (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
      (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
      (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (h0 : x0 ≠ 0#u64)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
      (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
      (hroot : obj.Slot.cap st x0 s = ok root)
      (hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ()))
      (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
      (hcop : cnode.copied_cap st s lbl length buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, true)))
      (hcov : SlotCov st OS s slot)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ slot (.invokeCNode (.moveCall ac ss sd))) :
      CnScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl length slot bB bC bD false buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          ((), σ') ∈ (capMove (Z := Unit) ac ss sd (stUpdA σ σ.curThread x .restart)).1)
  | cnodeRotate
      {ps pp pd : U64}
      {np : capability.Cap}
      {ap : Fl4SpecA64.Cap}
      {ns : capability.Cap}
      {an : Fl4SpecA64.Cap}
      {slot : U64}
      {p r gs g : U64}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {lbl length buf index depth x0 : U64}
      {x1' : U64}
      {pdata sdata : U64}
      {bB bC bD : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (ss sp sd : Fl4SpecA64.CslotPtr)
      (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
      (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
      (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
      (hsp : cslotAddrA ss ≠ cslotAddrA sp)
      (hsd : cslotAddrA ss ≠ cslotAddrA sd)
      (hsn : capA st s (cslotAddrA ss) ≠ .Null)
      (hpn : capA st s (cslotAddrA sp) ≠ .Null)
      (hdn : capA st s (cslotAddrA sd) = .Null)
      (hpc : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
      (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
      (hcp : CapRelA np ap)
      (hwp : CapRt.EncWf np)
      (hnp : np ≠ .Null)
      (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp)))
      (halp : UA np (capA st s (cslotAddrA sp)))
      (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
      (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
      (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
      (hop : CapObjOkA Z np)
      (hokp : CapOkA σ.interruptIrqNode sd ap)
      (hscp : NoIdleCapV m n ap)
      (hcs : CapRelA ns an)
      (hws : CapRt.EncWf ns)
      (hns : ns ≠ .Null)
      (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss)))
      (hals : UA ns (capA st s (cslotAddrA ss)))
      (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
      (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
      (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
      (hos : CapObjOkA Z ns)
      (hoks : CapOkA σ.interruptIrqNode sp an)
      (hscs : NoIdleCapV m n an)
      (hslot : slot ∈ OS)
      (hslc : capA st s slot = .CNode p r gs g)
      (hlb : lbl = fl4_abi.label.CNodeRotate)
      (hl8 : ¬ length < 8#u64)
      (hl2 : ¬ length < 2#u64)
      (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
      (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
      (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
      (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (h0 : x0 ≠ 0#u64)
      (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1')
      (h1 : x1' ≠ 0#u64)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
      (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
      (hrot : cnode.rotate_slots st s buf extra (cslotAddrA sd) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
      (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
      (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np)
      (hcov : SlotCov st OS s slot)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ slot (.invokeCNode (.rotateCall an ap ss sp sd))) :
      CnScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl length slot bB bC bD false buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (σ1 : Fl4SpecA64.State Unit),
          σ.kheap σ.curThread = some (.tcb x) ∧
          ((), σ1) ∈ (capMove (Z := Unit) ap sp sd (stUpdA σ σ.curThread x .restart)).1 ∧
          ((), σ') ∈ (capMove (Z := Unit) an ss sp σ1).1)
  | cnodeRotateSw
      {ps pp : U64}
      {np : capability.Cap}
      {ap : Fl4SpecA64.Cap}
      {ns : capability.Cap}
      {an : Fl4SpecA64.Cap}
      {slot : U64}
      {p r gs g : U64}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {lbl length buf index depth x0 : U64}
      {x1' : U64}
      {pdata sdata : U64}
      {bB bC bD : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (ss sp : Fl4SpecA64.CslotPtr)
      (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
      (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
      (hsp : cslotAddrA ss ≠ cslotAddrA sp)
      (hsn : capA st s (cslotAddrA ss) ≠ .Null)
      (hpn : capA st s (cslotAddrA sp) ≠ .Null)
      (hsx : obj.sext48 (cslotAddrA ss) = ok (cslotAddrA ss))
      (hpx : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
      (hcp : CapRelA np ap)
      (hwp : CapRt.EncWf np)
      (hnp : np ≠ .Null)
      (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp)))
      (halp : UA np (capA st s (cslotAddrA sp)))
      (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
      (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
      (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
      (hop : CapObjOkA Z np)
      (hokp : CapOkA σ.interruptIrqNode ss ap)
      (hscp : NoIdleCapV m n ap)
      (hcs : CapRelA ns an)
      (hws : CapRt.EncWf ns)
      (hns : ns ≠ .Null)
      (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss)))
      (hals : UA ns (capA st s (cslotAddrA ss)))
      (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
      (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
      (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
      (hos : CapObjOkA Z ns)
      (hoks : CapOkA σ.interruptIrqNode sp an)
      (hscs : NoIdleCapV m n an)
      (hslot : slot ∈ OS)
      (hslc : capA st s slot = .CNode p r gs g)
      (hlb : lbl = fl4_abi.label.CNodeRotate)
      (hl8 : ¬ length < 8#u64)
      (hl2 : ¬ length < 2#u64)
      (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
      (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
      (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA ss)))
      (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (h0 : x0 ≠ 0#u64)
      (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1')
      (h1 : x1' ≠ 0#u64)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
      (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
      (hrot : cnode.rotate_slots st s buf extra (cslotAddrA ss) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
      (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
      (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np)
      (hcov : SlotCov st OS s slot)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ slot (.invokeCNode (.rotateCall an ap ss sp ss))) :
      CnScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl length slot bB bC bD false buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          ((), σ') ∈ (Fl4SpecA64.capSwap (Z := Unit) an ss ap sp (stUpdA σ σ.curThread x .restart)).1)
  | cnodeDelRv
      {slot : U64}
      {p r gs g : U64}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {lbl length buf : U64}
      {bB bC bD : Bool}
      {slbl : Fl4SpecA64.Data}
      {args : List U64}
      {ac : Fl4SpecA64.Cap}
      {excaps : List Fl4SpecA64.Cap}
      {inv : Fl4SpecA64.CnodeInvocation}
      {rr : core.result.Result Unit error.Exc}
      {s3 : S}
      {a3 : A}
      (hCnt : CounterStepA σ)
      (P : DelPlatA st ar AR Clock)
      (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
      (hslot : slot ∈ OS)
      (hcov : SlotCov st OS s slot)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hslc : capA st s slot = .CNode p r gs g)
      (hlb : lbl = fl4_abi.label.CNodeDelete ∨ lbl = fl4_abi.label.CNodeRevoke)
      (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
      (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (hca : CapRelA (.CNode p r gs g) ac)
      (hcv : CapValidA Z.th (.CNode p r gs g))
      (hdec : cnode.decode st ar s a lbl length (.CNode p r gs g) buf extra = ok (rr, s3, a3))
      (hrr : rr = .Ok ())
      (hspec : (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps).run σ =
        ({(.ok inv, σ)}, False))
      (hpin : DecPinA bC Z.th σ slot (.invokeCNode inv)) :
      CnScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl length slot bB bC bD false buf extra
        (fun σ' => ∃ (σ1 : Fl4SpecA64.State Unit),
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1)

  | cnodeDelRvPre
      {slot : U64}
      {p r gs g : U64}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {lbl length buf : U64}
      {bB bC bD : Bool}
      {slbl : Fl4SpecA64.Data}
      {args : List U64}
      {ac : Fl4SpecA64.Cap}
      {excaps : List Fl4SpecA64.Cap}
      {inv : Fl4SpecA64.CnodeInvocation}
      {rr : core.result.Result Unit error.Exc}
      {s3 : S}
      {a3 : A}
      (hCnt : CounterStepA σ)
      (P : DelPlatA st ar AR Clock)
      (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
      (hslot : slot ∈ OS)
      (hcov : SlotCov st OS s slot)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hslc : capA st s slot = .CNode p r gs g)
      (hlb : lbl = fl4_abi.label.CNodeDelete ∨ lbl = fl4_abi.label.CNodeRevoke)
      (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
      (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (hca : CapRelA (.CNode p r gs g) ac)
      (hcv : CapValidA Z.th (.CNode p r gs g))
      (hdec : cnode.decode st ar s a lbl length (.CNode p r gs g) buf extra = ok (rr, s3, a3))
      (hrr : rr = .Err .Preempted)
      (hspec : (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps).run σ =
        ({(.ok inv, σ)}, False))
      (hpin : DecPinA bC Z.th σ slot (.invokeCNode inv)) :
      CnScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl length slot bB bC bD false buf extra
        (fun σ' => ∃ (σ1 : Fl4SpecA64.State Unit),
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.error (), σ') ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1 ∧ PreExitA σ')

variable {st}

set_option maxHeartbeats 8000000 in
/-- **Every Cn arm in scope runs and keeps the record**: its decode succeeds, or (`cnodeDelRvPre`) is preempted with
`A64RelPS3` and the spec's preempted perform of the pinned operation. -/
theorem CnScopeA.soundOk [PlainStore st] {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : CnScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa s a σ m Clock lbl len slot blk call don fp buf
      extra Out) :
    DispPostOkA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out ∨
      ∃ (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
        syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
          ok (.Err .Preempted, s', a') ∧ Out σ' ∧ L.curW s' = L.curW s ∧ A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m ∧
        Clock a' σ'.machineState ∧
        ∃ inv, DecPinA call Z.th σ slot (.invokeCNode inv) ∧ ∀ σ'', Out σ'' → ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.error (), σ'') ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1 ∧ PreExitA σ'' := by
  induction h with
  | @cnodeCopy ps pd nc anc slot p r gs g extra lbl length buf index depth x0 si sdp root bB bC bD hnvm ss sd hCs hCd hsn hdn hdc hwf hanc hw hn hD hrd hal hk hsh hsh1 hbd1 hbd hirq hz hut hdo hcv hsci hslot hslc hlb hl4 hl2 hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc hcop hcov hext hSC hpin =>
    left
    have Hder_ := JSyscallA.cnodeCopyA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (ss := ss) (sd := sd) (hCs := hCs) (hCd := hCd) (hsn := hsn) (hdn := hdn) (hdc := hdc) (hwf := hwf) (hanc := hanc) (hw := hw) (hn := hn) (hD := hD) (hal := hal) (hk := hk) (hsh := hsh) (hsh1 := hsh1) (hbd1 := hbd1) (hbd := hbd) (hirq := hirq) (hz := hz) (hut := hut) (hdo := hdo) (hcv := hcv) (hsci := hsci) (hslot := hslot) (hslc := hslc) (hlb := hlb) (hl4 := hl4) (hl2 := hl2) (hi := hi) (hd := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (h2 := h2) (h3 := h3) (hroot := hroot) (hemp := hemp) (hsrc := hsrc) (hcop := hcop) (hcov := hcov) (hext := hext) (hSC := hSC)
    obtain ⟨x, s2, σ2, hc0, hset, hcdt0, hc3, J3, K3⟩ := Hder_ hrd
    refine ⟨s2, a, σ2, ?_, ⟨x, hc0, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate ∧
        lbl ≥ fl4_abi.label.CNodeCopy ∧ lbl ≤ fl4_abi.label.CNodeMutate := by
      have := lblA_revoke; have := lblA_rotate; have := lblA_copy; have := lblA_mutate
      have := lblA_mint; have := lblA_move
      rcases hlb with h | h <;> subst h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
    have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
    obtain ⟨x1, -, -, -, -, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
      RS.sym RS.run hnvm RS.cur RS.vs RS.vc
    have xs : cslotAddrA ss ∈ OS := J.j5.2.1 _ ((show AbsSlotA Z.th ss from ⟨ps, hCs.1, Or.inl hCs.2⟩).isSlot J.j.1.place)
    have e : cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) =
        cdt.insert_with_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (capA st s (cslotAddrA ss))
          (cslotAddrA ss) (cslotAddrA sd) := by unfold cdt.insert; rw [capA_eq, bind_ok, hOS1.capA xs]
    rw [hslc, decCnode_copyA (ar := ar) (a := a) (block := bB) (call := bC) (donate := bD) hlbl.1 hlbl.2.1 hlbl.2.2.1
      hlbl.2.2.2 hl2 hl4 hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc (capA_eq _ _) hsn hcop hn, hset, bind_ok, if_neg Bool.false_ne_true, ← e, hcdt0, bind_ok]
  | @cnodeMove ps pd nc ac slot p r gs g extra lbl length buf index depth x0 si sdp root bB bC bD hnvm ss sd hCs hCd hsn hdn hdc hca hw hn hD hal hsh hbd hirq hno hok hsci hslot hslc hlb hl4 hl2 hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc hcop hcov hext hSC hpin =>
    left
    obtain ⟨x, s2, σ2, hc0, hset, hcdt0, hc3, J3, K3⟩ := JSyscallA.cnodeMoveA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (ss := ss) (sd := sd) (hCs := hCs) (hCd := hCd) (hsn := hsn) (hdn := hdn) (hdc := hdc) (hca := hca) (hw := hw) (hn := hn) (hD := hD) (hal := hal) (hsh := hsh) (hbd := hbd) (hirq := hirq) (hno := hno) (hok := hok) (hsci := hsci) (hslot := hslot) (hslc := hslc) (hlb := hlb) (hl4 := hl4) (hl2 := hl2) (hi := hi) (hd := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (h2 := h2) (h3 := h3) (hroot := hroot) (hemp := hemp) (hsrc := hsrc) (hcop := hcop) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s2, a, σ2, ?_, ⟨x, hc0, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate ∧
        lbl ≥ fl4_abi.label.CNodeCopy ∧ lbl ≤ fl4_abi.label.CNodeMutate := by
      have := lblA_revoke; have := lblA_rotate; have := lblA_copy; have := lblA_mutate
      have := lblA_mint; have := lblA_move
      rcases hlb with h | h <;> subst h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
    rw [hslc, decCnode_copyA (ar := ar) (a := a) (block := bB) (call := bC) (donate := bD) hlbl.1 hlbl.2.1 hlbl.2.2.1
      hlbl.2.2.2 hl2 hl4 hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc (capA_eq _ _) hsn hcop hn, hset, bind_ok, if_pos rfl, hcdt0, bind_ok]
  | @cnodeRotate ps pp pd np ap ns an slot p r gs g extra lbl length buf index depth x0 x1' pdata sdata bB bC bD hnvm ss sp sd hCs hCp hCd hsp hsd hsn hpn hdn hpc hdc hcp hwp hnp hDp halp hshp hbdp hirqp hop hokp hscp hcs hws hns hDs hals hshs hbds hirqs hos hoks hscs hslot hslc hlb hl8 hl2 hi hd0 hres hx0 h0 hx1 h1 h2 h5 hrot hus hup hcov hext hSC hpin =>
    left
    obtain ⟨x, s1, s3, σ1, σ3, hc0, hset, hcdt0, hcdt1, hc4, hc5, J3, K3⟩ := JSyscallA.cnodeRotateA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (ss := ss) (sp := sp) (sd := sd) (hCs := hCs) (hCp := hCp) (hCd := hCd) (hsp := hsp) (hsd := hsd) (hsn := hsn) (hpn := hpn) (hdn := hdn) (hpc := hpc) (hdc := hdc) (hcp := hcp) (hwp := hwp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp) (hop := hop) (hokp := hokp) (hscp := hscp) (hcs := hcs) (hws := hws) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds) (hirqs := hirqs) (hos := hos) (hoks := hoks) (hscs := hscs) (hslot := hslot) (hslc := hslc) (hlb := hlb) (hl8 := hl8) (hl2 := hl2) (hi := hi) (hd := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (hx1 := hx1) (h1 := h1) (h2 := h2) (h5 := h5) (hrot := hrot) (hus := hus) (hup := hup) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a, σ3, ?_, ⟨x, σ1, hc0, hc4, hc5⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate := by
      have := lblA_revoke; have := lblA_rotate
      subst hlb; refine ⟨?_, ?_⟩ <;> scalar_tac
    rw [hslc, decCnode_rotateA (ar := ar) (a := a) (block := bB) (call := bC) (donate := bD) hlb hlbl.1 hlbl.2 hl2 hl8 hi hd0
      hres hx0 h0 hx1 h1 h2 h5 hrot (capA_eq _ _) (capA_eq _ _) hus hup hns hnp, hset, bind_ok, if_neg hsd, hcdt0, bind_ok, hcdt1, bind_ok]
  | @cnodeRotateSw ps pp np ap ns an slot p r gs g extra lbl length buf index depth x0 x1' pdata sdata bB bC bD hnvm ss sp hCs hCp hsp hsn hpn hsx hpx hcp hwp hnp hDp halp hshp hbdp hirqp hop hokp hscp hcs hws hns hDs hals hshs hbds hirqs hos hoks hscs hslot hslc hlb hl8 hl2 hi hd0 hres hx0 h0 hx1 h1 h2 h5 hrot hus hup hcov hext hSC hpin =>
    left
    obtain ⟨x, s2, σ2, hc0, hset, hcdt0, hc3, J3, K3⟩ := JSyscallA.cnodeRotateSwA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (ss := ss) (sp := sp) (hCs := hCs) (hCp := hCp) (hsp := hsp) (hsn := hsn) (hpn := hpn) (hsx := hsx) (hpx := hpx) (hcp := hcp) (hwp := hwp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp) (hop := hop) (hokp := hokp) (hscp := hscp) (hcs := hcs) (hws := hws) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds) (hirqs := hirqs) (hos := hos) (hoks := hoks) (hscs := hscs) (hslot := hslot) (hslc := hslc) (hlb := hlb) (hl8 := hl8) (hl2 := hl2) (hi := hi) (hd := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (hx1 := hx1) (h1 := h1) (h2 := h2) (h5 := h5) (hrot := hrot) (hus := hus) (hup := hup) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s2, a, σ2, ?_, ⟨x, hc0, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate := by
      have := lblA_revoke; have := lblA_rotate
      subst hlb; refine ⟨?_, ?_⟩ <;> scalar_tac
    rw [hslc, decCnode_rotateA (ar := ar) (a := a) (block := bB) (call := bC) (donate := bD) hlb hlbl.1 hlbl.2 hl2 hl8 hi hd0
      hres hx0 h0 hx1 h1 h2 h5 hrot (capA_eq _ _) (capA_eq _ _) hus hup hns hnp, hset, bind_ok, if_pos rfl, hcdt0, bind_ok]
  | @cnodeDelRv slot p r gs g extra lbl length buf bB bC bD slbl args ac excaps inv rr s3 a3 hCnt P hCl hCs hslot hcov hext hSC hslc hlb hlbl hlen hargs hca hcv hdec hrr hspec hpin =>
    left
    subst hrr
    have out : CnodeDelBodyOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar Clock hPl.ipa s a σ
        (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (.Ok (), s3, a3) := by
      rcases hlb with hl | hl
      · have hv : lbl.val = 22 := by rw [hl]; exact lblA_delete
        exact JSyscallA.cnodeDeleteAsmA s a σ m hPl J hCnt hslot hcov hext hSC P hCl hCs lbl slbl hlbl hv length buf
          args hlen hargs _ ac hca hcv hslc excaps hdec
      · have hv : lbl.val = 21 := by rw [hl]; exact lblA_revoke
        exact JSyscallA.cnodeRevokeAsmA s a σ m hPl J hCnt hslot hcov hext hSC P hCl hCs lbl slbl hlbl hv length buf
          args hlen hargs _ ac hca hcv hslc excaps hdec
    rcases out with ⟨e, e', hr', -⟩ | ⟨inv', σ1, σ3, G', hrun, hset, hres, Q, R, hw, Ac', Bf', stack', J3, hend, -⟩
    · cases hr'
    · have hinv : inv' = inv := Except.ok.inj (single_fstA (hrun.symm.trans hspec))
      subst hinv
      rcases hres with ⟨-, hperf⟩ | ⟨h, -⟩
      · have hend' : BodyEndA σ σ3 m := hend
        refine ⟨s3, a3, σ3, ?_, ⟨σ1, hset, hperf⟩, curW_keptA J.toJStage3A J3 hend'.2, A64RelS3.ofJ J3 hend'.1⟩
        rw [hslc, decodeCnode_programA, if_neg Bool.false_ne_true]
        exact hdec
      · cases h
  | @cnodeDelRvPre slot p r gs g extra lbl length buf bB bC bD slbl args ac excaps inv rr s3 a3 hCnt P hCl hCs hslot hcov hext hSC hslc hlb hlbl hlen hargs hca hcv hdec hrr hspec hpin =>
    right
    subst hrr
    have out : CnodeDelBodyOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar Clock hPl.ipa s a σ
        (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (.Err .Preempted, s3, a3) := by
      rcases hlb with hl | hl
      · have hv : lbl.val = 22 := by rw [hl]; exact lblA_delete
        exact JSyscallA.cnodeDeleteAsmA s a σ m hPl J hCnt hslot hcov hext hSC P hCl hCs lbl slbl hlbl hv length buf
          args hlen hargs _ ac hca hcv hslc excaps hdec
      · have hv : lbl.val = 21 := by rw [hl]; exact lblA_revoke
        exact JSyscallA.cnodeRevokeAsmA s a σ m hPl J hCnt hslot hcov hext hSC P hCl hCs lbl slbl hlbl hv length buf
          args hlen hargs _ ac hca hcv hslc excaps hdec
    rcases out with ⟨e, e', hr', -, -, hrun, -⟩ | ⟨inv', σ1, σ3, G', hrun, hset, hres, Q, R, hw, Ac', Bf', stack', J3, hend, hclk⟩
    · cases single_fstA (hrun.symm.trans hspec)
    · have hinv : inv' = inv := Except.ok.inj (single_fstA (hrun.symm.trans hspec))
      subst hinv
      rcases hres with ⟨h, -⟩ | ⟨-, hperf⟩
      · cases h
      · obtain ⟨hpp, hcur, hns, hps, hown⟩ : BodyPreA σ3 m ∧ σ3.curThread = σ.curThread ∧
            (∀ t, σ3.schedulerAction ≠ .switchThread t) ∧ DelPreSchedA σ.curThread σ3 ∧ DelOwnA σ3 := hend
        have pre : PreExitA σ3 := ⟨hns, fun d p => by rw [hcur]; exact hps.1 d p,
          fun x hx => hps.2.1 x (by rw [← hcur]; exact hx), by rw [hcur]; exact hps.2.2.1,
          fun hr x hx => hps.2.2.2 hr x (by rw [← hcur]; exact hx), hown.1, hown.2⟩
        refine ⟨s3, a3, σ3, ?_, ⟨σ1, hset, hperf, pre⟩, curW_keptA J.toJStage3A J3 hcur,
          ⟨{ Z with G := G', Q := Q, R := R, hw := hw }, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, J3,
            hpp.toPP⟩, hclk, inv', hpin, fun _ h => h⟩
        rw [hslc, decodeCnode_programA, if_neg Bool.false_ne_true]
        exact hdec

/-- **Every Cn arm in scope runs and keeps the record** (by result: `A64RelPS3` after the preempted deletion). -/
theorem CnScopeA.sound [PlainStore st] {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : CnScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa s a σ m Clock lbl len slot blk call don fp buf
      extra Out) :
    DispPostRA st AR ar hPl.ipa n Z.Cs s a m Clock lbl len slot blk call don fp buf extra Out :=
  (CnScopeA.soundOk hA hM hPl J hfm h).elim (fun h => h.post.toR)
    fun ⟨s', a', σ', e, o, c, R, hclk, _⟩ => ⟨_, s', a', σ', e, o, c, R, fun _ => hclk⟩

end

end

end Fl4ProofsA64.P3
