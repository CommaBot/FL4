/-
P3 (aarch64, A64-P3 Stage 3, T3 step 2): **decode equations** from the decode-site lookup results to the kernel call
of a CNode Copy / Mint / Move / Mutate / Rotate invocation and of a high-window frame map.

Each equation is `decode_invocation` (or `decode_frame`) unfolded along its success path; the hypotheses are the
results FL4's own checks return at the entry state (message words, slot lookups, derived caps).

Named premises: none beyond those results.
-/
import Fl4ProofsA64.P3.CnodeTopA
import Fl4ProofsA64.P3.CnodeRotA
import Fl4ProofsA64.P3.VsArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

theorem capIsNull_falseA {c : capability.Cap} (h : c ≠ .Null) : capability.Cap.is_null c = ok false := by
  cases c <;> first | rfl | exact absurd rfl h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {s : S} {a : A} {lbl length slot buf : U64} {block call donate : Bool}
variable {extra : Aeneas.Std.Array obj.Slot 3#usize} {p r gs g index depth : U64} {dest src x0 : U64}

/-- **CNode Copy / Mint / Move / Mutate**: the invocation is `Restart`, then `move_cap` or `insert_with_cap`. -/
theorem decCnode_copyA (hlo : ¬ lbl < fl4_abi.label.CNodeRevoke) (hhi : ¬ lbl > fl4_abi.label.CNodeRotate)
    (g1 : lbl ≥ fl4_abi.label.CNodeCopy) (g2 : lbl ≤ fl4_abi.label.CNodeMutate)
    (hl2 : ¬ length < 2#u64) (hl4 : ¬ length < 4#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok dest))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    {si sdp : U64} (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    {root : capability.Cap} (hroot : obj.Slot.cap st x0 s = ok root)
    (hemp : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok src))
    {c : capability.Cap} (hcap : obj.Slot.cap st src s = ok c) (hc : c ≠ .Null)
    {nc : capability.Cap} {mv : Bool}
    (hcop : cnode.copied_cap st s lbl length buf src c = ok (.Ok (nc, mv))) (hnc : nc ≠ .Null) :
    syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) block call donate false buf extra =
      (do let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s3 ← if mv then cdt.move_cap st s2 nc src dest else cdt.insert_with_cap st s2 nc c src dest
          ok (core.result.Result.Ok (), s3, a)) := by
  rw [decodeCnode_programA, if_neg Bool.false_ne_true]
  unfold cnode.decode
  rw [if_neg hlo, if_neg hhi, if_neg hl2]
  simp only [cur_thread_ok, bind_ok, hi, hd, hres, core.result.Result.Insts.CoreOpsTry.branch, if_pos g1, if_pos g2]
  unfold cnode.decode_copy
  have hx : obj.Slot.is_null x0 = ok false := by
    unfold obj.Slot.is_null; simp [h0]
  rw [if_neg hl4]
  simp only [hx0, hx, cur_thread_ok, bind_ok, h2, h3, hroot, hemp, hsrc, hcap, capIsNull_falseA hc,
    capIsNull_falseA hnc, hcop, core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte,
    uncurry_apply_pair]
  cases mv <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_assoc_eq, Aeneas.Std.bind_assoc, bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.uncurry]

/-- **CNode Rotate**: `Restart`, then `swap` (source = destination) or the two moves. -/
theorem decCnode_rotateA (hlbl : lbl = fl4_abi.label.CNodeRotate)
    (hlo : ¬ lbl < fl4_abi.label.CNodeRevoke) (hhi : ¬ lbl > fl4_abi.label.CNodeRotate)
    (hl2 : ¬ length < 2#u64) (hl8 : ¬ length < 8#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok dest))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    {x1 : U64} (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1) (h1 : x1 ≠ 0#u64)
    {pdata sdata : U64} (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
    {pivot : U64} (hrot : cnode.rotate_slots st s buf extra dest = ok (.Ok (src, pivot)))
    {cs cp ns np : capability.Cap} (hcs : obj.Slot.cap st src s = ok cs) (hcp : obj.Slot.cap st pivot s = ok cp)
    (hns : objects.update_cap_data true sdata cs = ok ns) (hnp : objects.update_cap_data true pdata cp = ok np)
    (hns0 : ns ≠ .Null) (hnp0 : np ≠ .Null) :
    syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) block call donate false buf extra =
      (do let s3 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s5 ← if src = dest then cdt.swap st s3 ns src np pivot
            else (do let s4 ← cdt.move_cap st s3 np pivot dest
                     cdt.move_cap st s4 ns src pivot)
          ok (core.result.Result.Ok (), s5, a)) := by
  rw [decodeCnode_programA, if_neg Bool.false_ne_true]
  unfold cnode.decode
  rw [if_neg hlo, if_neg hhi, if_neg hl2]
  have g1 : lbl ≥ fl4_abi.label.CNodeCopy := by subst hlbl; have := lblA_copy; have := lblA_rotate; scalar_tac
  have g2 : ¬ lbl ≤ fl4_abi.label.CNodeMutate := by
    subst hlbl; have := lblA_mutate; have := lblA_rotate; scalar_tac
  have n1 : ¬ lbl = fl4_abi.label.CNodeRevoke := fun e => by
    have h := congrArg UScalar.val (hlbl.symm.trans e); have := lblA_revoke; have := lblA_rotate; omega
  have n2 : ¬ lbl = fl4_abi.label.CNodeDelete := fun e => by
    have h := congrArg UScalar.val (hlbl.symm.trans e); have := lblA_delete; have := lblA_rotate; omega
  have n3 : ¬ lbl = fl4_abi.label.CNodeCancelBadgedSends := fun e => by
    have h := congrArg UScalar.val (hlbl.symm.trans e); have := lblA_cancel; have := lblA_rotate; omega
  simp only [cur_thread_ok, bind_ok, hi, hd, hres, core.result.Result.Insts.CoreOpsTry.branch, if_pos g1, if_neg g2,
    if_neg n1, if_neg n2, if_neg n3, if_pos hlbl]
  unfold cnode.decode_rotate
  have hx : obj.Slot.is_null x0 = ok false := by
    unfold obj.Slot.is_null; simp [h0]
  have hx' : obj.Slot.is_null x1 = ok false := by
    unfold obj.Slot.is_null; simp [h1]
  rw [if_neg hl8]
  simp only [hx0, hx, hx1, hx', cur_thread_ok, bind_ok, h2, h5, hrot, hcs, hcp, hns, hnp, capIsNull_falseA hns0,
    capIsNull_falseA hnp0, core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte,
    uncurry_apply_pair, slot_eq_eqA]
  by_cases e : src = dest <;> simp only [e, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, bind_assoc,
    bind_assoc_eq, Aeneas.Std.bind_assoc, bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.uncurry]

/-- **A frame map with a `HighVSpace` extra cap** is `decode_high_page_map`. -/
theorem decFrame_hiA {fp rt asid va : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hx : vspace.extra extra 0#usize = ok (some x0)) (hlen : length ≥ 3#u64)
    {vaddr rmask attr vm : U64} (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok rmask)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok attr)
    {rr : capability.Rights} (hr : capability.Rights.from_word rmask = ok rr)
    (hvm : capability.mask_vm_rights rt rr = ok vm)
    {p1 asid1 : U64} {mp1 : Bool} (hc : obj.Slot.cap st x0 s = ok (.HighVSpace p1 mp1 asid1)) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length slot (.Frame fp sz rt dev mp false asid va) call buf
        extra =
      vspace.decode_high_page_map st ar s a slot
        { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid,
          vaddr := va }
        (.HighVSpace p1 mp1 asid1) vaddr vm attr := by
  unfold vspace.decode_frame
  simp only [vspace.as_frame, cur_thread_ok, bind_ok, ↓reduceIte]
  unfold vspace.decode_page_map
  simp only [cur_thread_ok, bind_ok, hx, if_pos hlen, h0, h1, h2, hr, hvm, hc, Bool.false_eq_true, ↓reduceIte,
    ite_self]

end

end Fl4ProofsA64.P3
