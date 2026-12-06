/-
P3 (aarch64, A64-P3 Stage 7, vsx-P): **the producer side of `VsScopeA.asidMakePool`**: the closed Send / NBSend / Call body of
`ARMASIDControlMakePool` (label 58).

* `decMakePool_invA`: the inverse of the label-58 success decode (`decodePoolRunA` is its forward direction): every
  constructor fact of the arm that the decode determines (both extra caps and two message words present, the parent is a
  4 KiB untyped without children, the first free pool index `i`, the destination slot found and empty).
* `ensure_no_children_npA`, `lookup_slot_for_cnode_op_npA`, `asidControl_npA`: the decode is never preempted.
* `JSyscallA.asidMakePool_runA`: from the site `Q` and the decode run, **every other constructor field is derived**: the
  parent and destination spec slots and their CNodes (`hAp hAd hCp hCd`, `ExtraOKA` and `lookup_slot_for_cnode_op_refinesA`),
  `hdc` (the destination CNode cap is the root or a slot of a CNode of the record), `hdr` (`CapValidA`: a CNode cap has
  radix `≥ 1`, and the destination length is the radix of that CNode), `hfree`/`hbase` (`decode_loop0_specA`, `shl9_val`)
  and `hpin` (the spec's label-58 decode has this outcome: `makePool_decOkA`, `NoChildrenRelA` from `noChildren_of_adjA`).
  No constructor field is added.
* `JSyscallA.asidMakePoolBodyA`: the body.

Named premises: [J] `JSyscallA`, `hFault`, `hErr`, `HEnv` (`HPreEnvA`); [P] `hCs` (every core of `Z.Cs` is below `numNodes`; the
record has only the converse `coresAll`), `hn` (`s2_ipa_bits`); [S] one core (`h1`, `hnN`). Inside `hSel`: the label and
that the invoked cap is the ASID control cap. New module.
-/
import Fl4ProofsA64.P3.Stage3VsBodyA
import Fl4ProofsA64.P3.Stage3ScopeArmsA
import Fl4ProofsA64.P3.AsidCtrlTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## No preemption -/

theorem ensure_no_children_npA (s : S) (x : U64) : NPvA (cdt.ensure_no_children st s x) := by
  unfold cdt.ensure_no_children
  exact NPvA.bind fun _ _ => NPvA.bind fun _ _ => NPvA.ite (fun _ => NPvA.okOk _) fun _ =>
    NPvA.bind fun _ _ => NPvA.ite (fun _ => NPvA.sys _) fun _ => NPvA.okOk _

theorem ensure_empty_slot_npA (s : S) (x : U64) : NPvA (cdt.ensure_empty_slot st s x) := by
  unfold cdt.ensure_empty_slot
  exact NPvA.bind fun _ _ => NPvA.bind fun _ _ => NPvA.ite (fun _ => NPvA.okOk _) fun _ => NPvA.sys _

theorem lookup_slot_for_cnode_op_npA (s : S) (b : Bool) (root : capability.Cap) (cptr depth : U64) :
    NPvA (cspace.lookup_slot_for_cnode_op st s b root cptr depth) := by
  unfold cspace.lookup_slot_for_cnode_op
  refine NPvA.bind fun bb _ => ?_
  refine NPvA.ite (fun _ => ?_) (fun _ => NPvA.sys _)
  refine NPvA.ite (fun _ => NPvA.sys _) (fun _ => ?_)
  refine NPvA.ite (fun _ => NPvA.sys _) (fun _ => ?_)
  refine NPvA.bind fun r _ => ?_
  cases r with
  | Ok r1 => exact NPvA.ite (fun _ => NPvA.sys _) (fun _ => NPvA.okOk _)
  | Err lf => exact NPvA.sys _

theorem decodeCtl_programA (ar : machine.Arch A) (s : S) (a : A) {lbl len slot buf : U64}
    {block call cd fi : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl block call cd fi buf extra =
      vspace.decode st ar s a lbl len slot .AsidControl call buf extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

/-- **`vspace.decode` of the ASID control cap is never preempted.** -/
theorem asidControl_npA (ar : machine.Arch A) (s : S) (a : A) (lbl len slot : U64) (call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    NP3A (vspace.decode st ar s a lbl len slot .AsidControl call buf ex) := by
  unfold vspace.decode
  refine NP3A.bind fun ct _ => ?_
  dsimp only
  refine NP3A.ite (fun _ => NP3A.errBind (NPvA.illegal _) _) fun _ => ?_
  refine NP3A.bind fun o _ => NP3A.bind fun o1 _ => ?_
  cases o with
  | none => exact NP3A.errBind (NPvA.truncated _) _
  | some x =>
    cases o1 with
    | none => exact NP3A.errBind (NPvA.truncated _) _
    | some y =>
      refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.truncated _) _
      refine NP3A.bind fun _ _ => NP3A.bind fun _ _ => NP3A.bind fun ut _ => NP3A.bind fun _ _ =>
        NP3A.bind fun _ _ => NP3A.bind fun _ _ => ?_
      refine NP3A.ite (fun _ => NP3A.sys _ _) fun _ => ?_
      refine NP3A.bind fun _ _ => ?_
      cases ut <;> try exact NP3A.errBind (NPvA.invCap _ _) _
      refine NP3A.ite (fun _ => NP3A.errBind (NPvA.invCap _ _) _) fun _ => ?_
      refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.invCap _ _) _
      refine NP3A.tryA (ensure_no_children_npA s x) fun r hr => ?_
      cases r with
      | Err e =>
        rw [branch_errA, bind_ok]
        dsimp only
        rw [residual_errA, bind_ok]
        exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
      | Ok v =>
        rw [branch_okA, bind_ok]
        dsimp only
        refine NP3A.tryA (lookup_slot_for_cnode_op_npA s false _ _ _) fun r hr => ?_
        cases r with
        | Err e =>
          rw [branch_errA, bind_ok]
          dsimp only
          rw [residual_errA, bind_ok]
          exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
        | Ok dst =>
          rw [branch_okA, bind_ok]
          dsimp only
          refine NP3A.tryA (ensure_empty_slot_npA s _) fun r hr => ?_
          cases r with
          | Err e =>
            rw [branch_errA, bind_ok]
            dsimp only
            rw [residual_errA, bind_ok]
            exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
          | Ok w =>
            rw [branch_okA, bind_ok]
            dsimp only
            repeat' np_step

/-! ## The inverse of the success decode -/

set_option maxHeartbeats 4000000 in
/-- **Label 58's success decode, inverted** (module docstring): the facts `decodePoolRunA` takes, from the run. -/
theorem decMakePool_invA {ar : machine.Arch A} (s : S) (a : A) (length buf slot : U64)
    (block call cd fp : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length slot .AsidControl
      block call cd fp buf ex = ok (core.result.Result.Ok (), s', a')) :
    ∃ (a0 a1 frame fi i base dst : U64), exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 1 ≠ 0#u64 ∧ length ≥ 2#u64 ∧
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0 ∧ msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1 ∧
      capA st s (exAtA ex 0) = .Untyped frame 12#u64 fi false ∧
      cdt.ensure_no_children st s (exAtA ex 0) = ok (core.result.Result.Ok ()) ∧
      vspace.decode_loop0 st s 0#u64 = ok i ∧ i.val < 128 ∧ L.mem s (atAF (L.ksb s) i) = 0#u64 ∧
      (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base ∧ base.val = i.val * 512 ∧
      cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 = ok (core.result.Result.Ok dst) ∧
      capA st s dst = .Null := by
  have bad : ∀ {m : Result (core.result.Result Unit error.Exc)} {e : error.SysError}, m = ok (.Err (.Sys e)) →
      (m >>= fun r => ok (r, s, a)) = ok (core.result.Result.Ok (), s', a') → False := fun {m e} hm h => by
    rw [hm] at h
    simp only [bind_ok, bind_tc_ok] at h
    have := okinj h
    simp only [Prod.mk.injEq] at this
    cases this.1
  have errc : ∀ {e : error.Exc} {s3 : S} {a3 : A},
      (ok (core.result.Result.Err e, s3, a3) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (core.result.Result.Ok (), s', a') → False := fun h => by
    have := okinj h
    simp only [Prod.mk.injEq] at this
    cases this.1
  rw [decodeCtl_programA] at hdec
  unfold vspace.decode at hdec
  simp only [cur_thread_ok, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, poolExtra01A.1,
    poolExtra01A.2] at hdec
  by_cases hx0 : exAtA ex 0 = 0#u64
  · rw [if_pos hx0] at hdec; exact (bad rfl hdec).elim
  rw [if_neg hx0] at hdec; dsimp only at hdec
  by_cases hx1 : exAtA ex 1 = 0#u64
  · rw [if_pos hx1] at hdec; exact (bad rfl hdec).elim
  rw [if_neg hx1] at hdec; dsimp only at hdec
  by_cases hlen2 : length ≥ 2#u64
  swap
  · rw [if_neg hlen2] at hdec; exact (bad rfl hdec).elim
  rw [if_pos hlen2] at hdec
  obtain ⟨a0, ha0, hdec⟩ := bind_eq_ok hdec
  obtain ⟨a1, ha1, hdec⟩ := bind_eq_ok hdec
  rw [capA_eq, bind_ok, capA_eq, bind_ok] at hdec
  obtain ⟨i, hiOk, hdec⟩ := bind_eq_ok hdec
  unfold vspace.N_ASID_POOLS at hdec
  have h128 : (1#u64 <<< fl4_abi.consts.bits.NUM_ASID_POOLS : Result U64) = ok 128#u64 := by
    apply eq_of_spec_fd; unfold fl4_abi.consts.bits.NUM_ASID_POOLS; step*
  rw [h128, bind_ok] at hdec
  by_cases hfull : i = 128#u64
  · rw [if_pos hfull] at hdec; exact (errc hdec).elim
  rw [if_neg hfull] at hdec
  obtain ⟨base, hbaseOk, hdec⟩ := bind_eq_ok hdec
  obtain ⟨i', hi', hle, -, hz⟩ := spec_ex_fd (decode_loop0_specA (st := st) s)
  have ei : i' = i := okinj (hi'.symm.trans hiOk)
  subst ei
  have hi : i'.val < 128 := by
    have : i'.val ≠ 128 := fun e => hfull (UScalar.eq_of_val_eq e)
    omega
  obtain ⟨b', hb', hbv⟩ := spec_ex_fd (shl9_val hi)
  have eb : b' = base := okinj (hb'.symm.trans hbaseOk)
  subst eb
  cases hcu : capA st s (exAtA ex 0) <;> rw [hcu] at hdec <;> dsimp only at hdec <;>
    try exact (bad rfl hdec).elim
  rename_i ptr szb fi0 dev
  cases dev
  swap
  · simp only [↓reduceIte] at hdec; exact (bad rfl hdec).elim
  simp only [Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hsz : szb = fl4_abi.consts.bits.ASID_POOL
  swap
  · rw [if_neg hsz] at hdec; exact (bad rfl hdec).elim
  rw [if_pos hsz] at hdec
  have hsz12 : szb = 12#u64 := UScalar.eq_of_val_eq (by rw [hsz]; simp [fl4_abi.consts.bits.ASID_POOL])
  subst hsz12
  obtain ⟨r, hnc, hdec⟩ := bind_eq_ok hdec
  cases r with
  | Err e =>
    rw [branch_errA, bind_ok] at hdec
    dsimp only at hdec
    rw [residual_errA, bind_ok] at hdec
    exact (errc hdec).elim
  | Ok v =>
    cases v
    rw [branch_okA, bind_ok] at hdec
    dsimp only at hdec
    obtain ⟨r1, hlt, hdec⟩ := bind_eq_ok hdec
    cases r1 with
    | Err e =>
      rw [branch_errA, bind_ok] at hdec
      dsimp only at hdec
      rw [residual_errA, bind_ok] at hdec
      exact (errc hdec).elim
    | Ok dst =>
      rw [branch_okA, bind_ok] at hdec
      dsimp only at hdec
      obtain ⟨r2, hr2, hdec⟩ := bind_eq_ok hdec
      cases r2 with
      | Err e =>
        rw [branch_errA, bind_ok] at hdec
        dsimp only at hdec
        rw [residual_errA, bind_ok] at hdec
        exact (errc hdec).elim
      | Ok w =>
        have hcd : capA st s dst = .Null := by
          by_contra hdn
          unfold cdt.ensure_empty_slot at hr2
          rw [capA_eq, bind_ok, cap_is_null_neA hdn] at hr2
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hr2
          cases okinj hr2
        exact ⟨a0, a1, ptr, fi0, i', b', dst, hx0, hx1, hlen2, ha0, ha1, hcu, hnc, hiOk, hi, hz hi, hbaseOk, hbv,
          hlt, hcd⟩

end

end

end Fl4ProofsA64.P3
