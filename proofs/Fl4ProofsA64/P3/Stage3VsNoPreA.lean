/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the VSpace decodes of the scope's arms are never preempted.** Walks of the
extracted `vspace::decode_*` programs; no premise on the state.

* `frameUnmap_okA` (`ARMPageUnmap` of a frame only returns `Ok`).
* `ptUnmap_npA`, `ptMap_npA`, `frameMap_npA`, `asidAssign_npA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ScopeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Classical

noncomputable section

/-! ## "No preemption" combinators -/

/-- A checked value that is never `Err Preempted`. -/
def NPvA {α : Type} (m : Result (core.result.Result α error.Exc)) : Prop :=
  ∀ x, m = ok (.Err x) → x ≠ error.Exc.Preempted

/-- A decode that never returns `Err Preempted`. -/
def NP3A {β : Type} (m : Result (core.result.Result Unit error.Exc × β)) : Prop :=
  ∀ x t, m = ok (.Err x, t) → x ≠ error.Exc.Preempted

theorem NPvA.okOk {α : Type} (v : α) : NPvA (ok (.Ok v)) := fun x h => by cases okinj h

theorem NPvA.sys {α : Type} (e : error.SysError) : NPvA (α := α) (ok (.Err (.Sys e))) := fun x h => by
  cases okinj h; intro c; cases c

theorem NPvA.invCap (α : Type) (i : U64) : NPvA (error.invalid_cap α i) := NPvA.sys _
theorem NPvA.invArg (α : Type) (i : U64) : NPvA (error.invalid_arg α i) := NPvA.sys _
theorem NPvA.illegal (α : Type) : NPvA (error.illegal α) := NPvA.sys _
theorem NPvA.truncated (α : Type) : NPvA (error.truncated α) := NPvA.sys _

theorem NPvA.bind {α γ : Type} {m : Result γ} {f : γ → Result (core.result.Result α error.Exc)}
    (h : ∀ y, m = ok y → NPvA (f y)) : NPvA (m >>= f) := fun x e => by
  obtain ⟨y, e1, e2⟩ := bind_eq_ok e
  exact h y e1 x e2

theorem NPvA.ite {α : Type} {c : Prop} [Decidable c] {p q : Result (core.result.Result α error.Exc)}
    (hp : c → NPvA p) (hq : ¬ c → NPvA q) : NPvA (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]; exact hp h
  · rw [if_neg h]; exact hq h

theorem NP3A.okOk {β : Type} (u : Unit) (t : β) : NP3A (ok (.Ok u, t)) := fun x t' h => by
  have := okinj h
  simp only [Prod.mk.injEq] at this
  cases this.1

theorem NP3A.sys {β : Type} (e : error.SysError) (t : β) : NP3A (ok (.Err (.Sys e), t)) := fun x t' h => by
  have := okinj h
  simp only [Prod.mk.injEq] at this
  cases this.1; intro c; cases c

theorem NP3A.pass {β : Type} {r : core.result.Result Unit error.Exc} (hr : ∀ x, r = .Err x → x ≠ error.Exc.Preempted)
    (t : β) : NP3A (ok (r, t)) := fun x t' h => by
  have := okinj h
  simp only [Prod.mk.injEq] at this
  exact hr x this.1

theorem NP3A.bind {β γ : Type} {m : Result γ} {f : γ → Result (core.result.Result Unit error.Exc × β)}
    (h : ∀ y, m = ok y → NP3A (f y)) : NP3A (m >>= f) := fun x t e => by
  obtain ⟨y, e1, e2⟩ := bind_eq_ok e
  exact h y e1 x t e2

theorem NP3A.ite {β : Type} {c : Prop} [Decidable c] {p q : Result (core.result.Result Unit error.Exc × β)}
    (hp : c → NP3A p) (hq : ¬ c → NP3A q) : NP3A (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]; exact hp h
  · rw [if_neg h]; exact hq h

/-- `let r ← <error>; ok (r, t)`. -/
theorem NP3A.errBind {β : Type} {m : Result (core.result.Result Unit error.Exc)} (hm : NPvA m) (t : β) :
    NP3A (m >>= fun r => ok (r, t)) :=
  NP3A.bind fun r e => NP3A.pass (fun x hx => hm x (by rw [e, hx])) t

/-- `?` after a checked value that is never preempted: continue, or return its error. -/
theorem NP3A.tryA {α β : Type} {m : Result (core.result.Result α error.Exc)} (hm : NPvA m)
    {f : core.result.Result α error.Exc → Result (core.result.Result Unit error.Exc × β)}
    (hf : ∀ r, (∀ x, r = .Err x → x ≠ error.Exc.Preempted) → NP3A (f r)) : NP3A (m >>= f) :=
  NP3A.bind fun r er => hf r fun x hx => hm x (by rw [er, hx])

theorem branch_okA {α : Type} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := error.Exc) (.Ok v) = ok (.Continue v) := rfl

theorem branch_errA {α : Type} (e : error.Exc) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) := rfl

theorem residual_errA (e : error.Exc) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame error.Exc) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

theorem check_vspace_npA (s : S) (c : capability.Cap) (i : U64) : NPvA (vspace.check_vspace st s c i) := by
  unfold vspace.check_vspace
  cases c <;> try exact NPvA.invCap _ _
  rename_i p b asid
  refine NPvA.ite (fun _ => NPvA.bind fun r _ => ?_) fun _ => NPvA.invCap _ _
  cases r with
  | Ok r1 => exact NPvA.ite (fun _ => NPvA.invCap _ _) fun _ => NPvA.okOk _
  | Err lf => exact NPvA.sys _

theorem check_high_vspace_npA (s : S) (c : capability.Cap) (i : U64) : NPvA (vspace.check_high_vspace st s c i) := by
  unfold vspace.check_high_vspace
  cases c <;> try exact NPvA.invCap _ _
  rename_i p b asid
  refine NPvA.ite (fun _ => NPvA.bind fun r _ => ?_) fun _ => NPvA.invCap _ _
  cases r with
  | Ok r1 => exact NPvA.ite (fun _ => NPvA.invCap _ _) fun _ => NPvA.okOk _
  | Err lf => exact NPvA.sys _

/-- One step of a decode walk: a leaf, an `if`, or a `let ←`. -/
macro "np_step" : tactic =>
  `(tactic| first
    | exact NP3A.okOk _ _
    | exact NP3A.sys _ _
    | exact NP3A.errBind (NPvA.invCap _ _) _
    | exact NP3A.errBind (NPvA.invArg _ _) _
    | exact NP3A.errBind (NPvA.illegal _) _
    | exact NP3A.errBind (NPvA.truncated _) _
    | (refine NP3A.ite (fun _ => ?_) (fun _ => ?_))
    | (refine NP3A.bind (fun _ _ => ?_))
    | split)

theorem decode_high_page_map_npA (ar : machine.Arch A) (s : S) (a : A) (slot : U64) (f : vspace.FrameCap)
    (vcap : capability.Cap) (vaddr vm attr : U64) :
    NP3A (vspace.decode_high_page_map st ar s a slot f vcap vaddr vm attr) := by
  unfold vspace.decode_high_page_map
  refine NP3A.bind fun ct _ => ?_
  refine NP3A.tryA (check_high_vspace_npA s vcap 1#u64) fun r hr => ?_
  cases r with
  | Err e =>
    rw [branch_errA, bind_ok]
    dsimp only
    rw [residual_errA, bind_ok]
    exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
  | Ok v =>
    rw [branch_okA, bind_ok]
    obtain ⟨root, asid⟩ := v
    dsimp only
    repeat' np_step

/-- **An `ARMPageUnmap` of a frame cap only returns `Ok`.** -/
theorem frameUnmap_okA (ar : machine.Arch A) (s : S) (a : A) (len slot fp rt asid va : U64)
    (sz : capability.FrameSize) (dev mp ept call : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A}
    (h : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap len slot (.Frame fp sz rt dev mp ept asid va)
      call buf ex = ok (r, s', a')) : r = .Ok () := by
  have ne : fl4_abi.label.ARMPageUnmap ≠ fl4_abi.label.ARMPageMap := by
    rw [Ne, u64_eq_iffA]; simp [fl4_abi.label.ARMPageUnmap, fl4_abi.label.ARMPageMap]
  unfold vspace.decode_frame at h
  simp only [vspace.as_frame, cur_thread_ok, bind_ok, bind_tc_ok] at h
  rw [if_neg ne] at h
  simp only [↓reduceIte] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  have := okinj h
  simp only [Prod.mk.injEq] at this
  exact this.1.symm

theorem ptUnmap_npA (ar : machine.Arch A) (s : S) (a : A) (len slot ptr asid va : U64) (mp : Bool)
    (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    NP3A (vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr mp asid va)
      buf ex) := by
  unfold vspace.decode_page_table
  refine NP3A.bind fun ct _ => ?_
  dsimp only
  rw [if_pos rfl]
  repeat' np_step

/-- An `ARMPageTableMap` whose first extra cap is a plain VSpace cap (not `Ept`, not `HighVSpace`). -/
theorem ptMap_npA (ar : machine.Arch A) (s : S) (a : A) (len slot ptr asid va : U64) (mp : Bool)
    (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capA st s x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capA st s x0 ≠ .HighVSpace p mp' asid) :
    NP3A (vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap len slot (.PageTable ptr mp asid va)
      buf ex) := by
  have ne : fl4_abi.label.ARMPageTableMap ≠ fl4_abi.label.ARMPageTableUnmap := by
    rw [Ne, u64_eq_iffA]; simp [fl4_abi.label.ARMPageTableUnmap, fl4_abi.label.ARMPageTableMap]
  unfold vspace.decode_page_table
  refine NP3A.bind fun ct _ => ?_
  dsimp only
  rw [if_neg ne]
  refine NP3A.ite (fun _ => NP3A.errBind (NPvA.illegal _) _) fun _ => ?_
  rw [extra0_eqA hx0, bind_ok]
  by_cases h0 : x0 = 0#u64
  · rw [if_pos h0]; exact NP3A.errBind (NPvA.truncated _) _
  rw [if_neg h0]
  dsimp only
  refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.truncated _) _
  refine NP3A.ite (fun _ => NP3A.errBind (NPvA.invCap _ _) _) fun _ => ?_
  refine NP3A.bind fun vaddr1 _ => ?_
  rw [capA_eq, bind_ok]
  refine NP3A.bind fun b hb => ?_
  have eb : b = false := by
    cases hv : capA st s x0 <;> rw [hv] at hb <;> first
      | exact (okinj hb).symm
      | exact absurd hv (hHi _ _ _)
  subst eb
  rw [if_neg Bool.false_ne_true]
  refine NP3A.bind fun b1 _ => ?_
  refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.invCap _ _) _
  refine NP3A.bind fun b2 hb2 => ?_
  have eb2 : b2 = false := by
    cases hv : capA st s x0 <;> rw [hv] at hb2 <;> first
      | exact (okinj hb2).symm
      | exact absurd hv (hS1 _ _ _ _ _)
  subst eb2
  rw [if_neg Bool.false_ne_true]
  refine NP3A.ite (fun _ => NP3A.errBind (NPvA.invArg _ _) _) fun _ => ?_
  refine NP3A.tryA (check_vspace_npA s _ 1#u64) fun r hr => ?_
  cases r with
  | Err e =>
    rw [branch_errA, bind_ok]
    dsimp only
    rw [residual_errA, bind_ok]
    exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
  | Ok v =>
    rw [branch_okA, bind_ok]
    obtain ⟨root, asid1⟩ := v
    dsimp only
    repeat' np_step

/-- An `ARMPageMap` of a non-Stage-2 frame cap whose first extra cap is not a Stage-2 root. -/
theorem frameMap_npA (ar : machine.Arch A) (s : S) (a : A) (len slot fp rt asid va : U64)
    (sz : capability.FrameSize) (dev mp call : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capA st s x0 ≠ .Ept p l mp' asid va) :
    NP3A (vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap len slot (.Frame fp sz rt dev mp false asid va)
      call buf ex) := by
  unfold vspace.decode_frame
  simp only [vspace.as_frame, cur_thread_ok, bind_ok, bind_tc_ok, ↓reduceIte]
  unfold vspace.decode_page_map
  refine NP3A.bind fun ct _ => ?_
  rw [extra0_eqA hx0, bind_ok]
  by_cases h0 : x0 = 0#u64
  · rw [if_pos h0]; exact NP3A.errBind (NPvA.truncated _) _
  rw [if_neg h0]
  dsimp only
  refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.truncated _) _
  refine NP3A.bind fun vaddr _ => NP3A.bind fun rmask _ => NP3A.bind fun attr _ => NP3A.bind fun rr _ =>
    NP3A.bind fun vm _ => ?_
  rw [capA_eq, bind_ok]
  refine NP3A.bind fun b hb => ?_
  have eb : b = false := by
    cases hv : capA st s x0 <;> rw [hv] at hb <;> first
      | exact (okinj hb).symm
      | exact absurd hv (hS1 _ _ _ _ _)
  subst eb
  rw [if_neg Bool.false_ne_true]
  have tail : ∀ (b1 : Bool) (vcap : capability.Cap) (f : vspace.FrameCap), NP3A (if b1 = true then
        vspace.decode_high_page_map st ar s a slot f vcap vaddr vm attr
      else do
        let r1 ← vspace.check_vspace st s vcap 1#u64
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (root, asid) := val
          let shift ← vspace.page_shift f.size
          let i ← lift (shift &&& 63#u64)
          let i1 ← 1#u64 <<< i
          let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
          let i3 ← lift (vaddr &&& i2)
          if i3 != 0#u64
          then
            ok (core.result.Result.Err (error.Exc.Sys error.SysError.AlignmentError), s, a)
          else
            if f.asid != 0#u64
            then
              if f.asid != asid
              then let r2 ← error.invalid_cap Unit 1#u64
                   ok (r2, s, a)
              else
                if f.vaddr != vaddr
                then
                  let r2 ← error.invalid_arg Unit 0#u64
                  ok (r2, s, a)
                else
                  let lu ← vspace.lookup_pt_slot st s root vaddr
                  if lu.shift != shift
                  then
                    ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
                      (error.LookupFault.MissingCapability lu.shift))), s, a)
                  else
                    let cap_read ← vspace.rights_readable f.rights
                    let i4 ← layout.paddr f.ptr
                    let e ← vspace.make_user_page i4 vm cap_read attr shift
                    let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
                    let s2 ← obj.Slot.set_cap st slot s1
                      (capability.Cap.Frame f.ptr f.size f.rights f.is_device true false asid vaddr)
                    let (s3, a1) ← vspace.install_page st ar s2 a lu e root asid vaddr f attr false
                    ok (core.result.Result.Ok (), s3, a1)
            else
              let i4 ← lift (shift &&& 63#u64)
              let i5 ← 1#u64 <<< i4
              let i6 ← lift (core.num.U64.wrapping_sub i5 1#u64)
              let last ← lift (core.num.U64.wrapping_add vaddr i6)
              if last > fl4_abi.consts.USER_TOP
              then let r2 ← error.invalid_arg Unit 0#u64
                   ok (r2, s, a)
              else
                if last < vaddr
                then
                  let r2 ← error.invalid_arg Unit 0#u64
                  ok (r2, s, a)
                else
                  let lu ← vspace.lookup_pt_slot st s root vaddr
                  if lu.shift != shift
                  then
                    ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
                      (error.LookupFault.MissingCapability lu.shift))), s, a)
                  else
                    let cap_read ← vspace.rights_readable f.rights
                    let i7 ← layout.paddr f.ptr
                    let e ← vspace.make_user_page i7 vm cap_read attr shift
                    let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
                    let s2 ← obj.Slot.set_cap st slot s1
                      (capability.Cap.Frame f.ptr f.size f.rights f.is_device true false asid vaddr)
                    let (s3, a1) ← vspace.install_page st ar s2 a lu e root asid vaddr f attr false
                    ok (core.result.Result.Ok (), s3, a1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.Exc) residual
          ok (r2, s, a)) := fun b1 vcap f => by
    refine NP3A.ite (fun _ => decode_high_page_map_npA ar s a slot f vcap vaddr vm attr) fun _ => ?_
    refine NP3A.tryA (check_vspace_npA s _ 1#u64) fun r hr => ?_
    cases r with
    | Err e =>
      rw [branch_errA, bind_ok]
      dsimp only
      rw [residual_errA, bind_ok]
      exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
    | Ok v =>
      rw [branch_okA, bind_ok]
      obtain ⟨root, asid1⟩ := v
      dsimp only
      repeat' np_step
  refine NP3A.ite (fun _ => ?_) fun _ => ?_
  · refine NP3A.ite (fun _ => NP3A.errBind (NPvA.invCap _ _) _) fun _ => ?_
    refine NP3A.bind fun b1 _ => ?_
    exact tail b1 _ _
  · refine NP3A.bind fun b1 _ => ?_
    exact tail b1 _ _

theorem asidAssign_npA (ar : machine.Arch A) (s : S) (a : A) (len slot p base : U64) (call : Bool)
    (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    NP3A (vspace.decode st ar s a fl4_abi.label.ARMASIDPoolAssign len slot (.AsidPool p base) call buf ex) := by
  unfold vspace.decode
  refine NP3A.bind fun ct _ => ?_
  dsimp only
  repeat' np_step

end

end

end Fl4ProofsA64.P3
