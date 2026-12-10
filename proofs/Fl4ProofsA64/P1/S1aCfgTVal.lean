import Fl4ProofsA64.P1.S1aSspVal
import Fl4ProofsA64.P3.InsertA
import Fl4ProofsA64.P1.S1aEntryW22S5TmoOk

/-!
P1 (aarch64, Wave 36 slot 5): **`TCBConfigure`, the success path as values** (store-generic), part 1: **`cdt.insert_with_cap` as a chain of writes** (`cdt.insert_with_cap.val`).

For a source slot `src` holding a non-`Untyped` cap `c` with no CDT successor (`next = 0`), inserted unchanged (`new_cap = src_cap = c`, not revocable: `is_cap_revocable_eqA`) into the slot `dest`:
`set_untyped_cap_as_full` is the identity, and the slot's words after are
`dest`: cap words `encode c`, `PREV := src`, `NEXT := (old NEXT word) with its pointer / revocable / first-badged bits cleared`; `src`: `NEXT := (old NEXT word with the pointer bits replaced by dest)`.

Premises: hypotheses only (the reads of `src`: cap, `next = 0`; `encode c = (w0, w1)`). No [S]/[J]/[W]. Not covered: an `Untyped` source (`set_untyped_cap_as_full`), a revocable insert, a source with a successor (the extra `prev` write). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- The slot words (`Slot::set_cap` / `set_prev` / `set_next`, `next_word`) as writes and reads. -/
theorem obj.Slot.set_cap.val (s : S) (self w0 w1 : U64) {c : capability.Cap} (hE : capability.Cap.encode c = ok (w0, w1)) :
    obj.Slot.set_cap st self s c = ok (L.wr (L.wr s self w0) (wa self 8#u64) w1) := by
  unfold obj.Slot.set_cap
  rw [hE]
  simp only [bind_ok, lift, L.write_eq]
  rfl

theorem obj.Slot.set_prev.val (s : S) (self p : U64) :
    obj.Slot.set_prev st self s p = ok (L.wr s (wa self 16#u64) p) := by
  have e : layout.cte.PREV = 16#u64 := by simp [layout.cte.PREV]
  unfold obj.Slot.set_prev
  simp only [bind_ok, lift, L.write_eq, e]

theorem obj.Slot.next_word.val (s : S) (self : U64) : obj.Slot.next_word st self s = ok (L.mem s (wa self 24#u64)) := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  unfold obj.Slot.next_word
  simp only [bind_ok, lift, L.read_eq, e]

theorem obj.Slot.set_next.val (s : S) (self n : U64) :
    obj.Slot.set_next st self s n = ok (L.wr s (wa self 24#u64)
      ((L.mem s (wa self 24#u64) &&& ~~~ 281474976710655#u64) ||| (n &&& 281474976710655#u64))) := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  have m : obj.MDB_PTR_MASK = 281474976710655#u64 := by simp [obj.MDB_PTR_MASK]
  unfold obj.Slot.set_next
  simp only [obj.Slot.next_word.val, bind_ok, lift, L.write_eq, e, m]

/-- `set_next_flags` with neither flag: the pointer and flag bits of the `NEXT` word are replaced by `n`. -/
theorem obj.Slot.set_next_flags.val0 (s : S) (self n : U64) :
    obj.Slot.set_next_flags st self s n false false = ok (L.wr s (wa self 24#u64)
      ((L.mem s (wa self 24#u64) &&& ~~~ (281474976710655#u64 ||| 281474976710656#u64 ||| 562949953421312#u64)) |||
        (n &&& 281474976710655#u64))) := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  have m : obj.MDB_PTR_MASK = 281474976710655#u64 := by simp [obj.MDB_PTR_MASK]
  have r : obj.MDB_REVOCABLE = ok 281474976710656#u64 := by unfold obj.MDB_REVOCABLE; rfl
  have f : obj.MDB_FIRST_BADGED = ok 562949953421312#u64 := by unfold obj.MDB_FIRST_BADGED; rfl
  unfold obj.Slot.set_next_flags
  have z : ∀ x : U64, x ||| 0#u64 = x := fun x => by
    apply UScalar.eq_of_val_eq; rw [UScalar.val_or]; simp
  simp only [obj.Slot.next_word.val, bind_ok, lift, L.write_eq, e, m, r, f, Bool.false_eq_true, ↓reduceIte, z]

/-- **The words after a CDT insert** (`insert_with_cap` of a non-`Untyped`, non-revocable cap): `dest` gets `w0, w1`, `PREV := src`, `NEXT := nx` (flags cleared); `src.NEXT := dest`; `nx.PREV := dest` when `nx ≠ 0`. -/
def insW (st : machine.Store S) [L : LawfulStore st] (s : S) (dest src nx w0 w1 : U64) : S :=
  let s2 := L.wr (L.wr s dest w0) (wa dest 8#u64) w1
  let s3 := L.wr s2 (wa dest 16#u64) src
  let s4 := L.wr s3 (wa dest 24#u64) ((L.mem s3 (wa dest 24#u64) &&&
    ~~~ (281474976710655#u64 ||| 281474976710656#u64 ||| 562949953421312#u64)) ||| (nx &&& 281474976710655#u64))
  let s5 := L.wr s4 (wa src 24#u64) ((L.mem s4 (wa src 24#u64) &&& ~~~ 281474976710655#u64) |||
    (dest &&& 281474976710655#u64))
  if nx = 0#u64 then s5 else L.wr s5 (wa nx 16#u64) dest

set_option maxHeartbeats 2000000 in
/-- **`cdt.insert_with_cap` of a non-`Untyped`, non-revocable cap, as writes** (module docstring; `insW`): `nx` the source's old successor (`next`). -/
theorem cdt.insert_with_cap.val (s : S) {c : capability.Cap} {src dest nx w0 w1 : U64}
    (hfull : cdt.set_untyped_cap_as_full st s c c src = ok s) (hrev : objects.is_cap_revocable c c = ok false)
    (hE : capability.Cap.encode c = ok (w0, w1)) (hnx : obj.sext48 (L.mem s (wa src 24#u64)) = ok nx) :
    cdt.insert_with_cap st s c c src dest = ok (insW st s dest src nx w0 w1) := by
  have nl : obj.Slot.is_null nx = ok (decide (nx = 0#u64)) := rfl
  have nxr : obj.Slot.next st src s = ok nx := by
    unfold obj.Slot.next
    rw [obj.Slot.next_word.val, bind_ok, hnx]
    simp only [bind_ok]
  unfold cdt.insert_with_cap
  simp only [hrev, nxr, hfull, obj.Slot.set_cap.val s dest w0 w1 hE, obj.Slot.set_prev.val, obj.Slot.set_next_flags.val0,
    obj.Slot.set_next.val, nl, bind_ok]
  by_cases h : nx = 0#u64 <;> simp [h, insW]

/-- **A cap is the same object as itself** (`CNode`, `Pml4`, `Thread`). -/
theorem same_object_as.cnode (p r g d : U64) :
    objects.same_object_as (.CNode p r g d) (.CNode p r g d) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]
theorem same_object_as.pml4 (p : U64) (m : Bool) (a : U64) :
    objects.same_object_as (.Pml4 p m a) (.Pml4 p m a) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]
theorem same_object_as.thread (p : U64) :
    objects.same_object_as (.Thread p) (.Thread p) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]

/-- **`still_valid` holds**: the source is non-null and still holds the cap, and the invoked TCB cap is still in place. -/
theorem tcb.still_valid.true (s : S) (target slot src : U64) {cap : capability.Cap} (hs : src ≠ 0#u64)
    (hcs : obj.Slot.cap st src s = ok cap) (hso : objects.same_object_as cap cap = ok true)
    (hsl : obj.Slot.cap st slot s = ok (.Thread target)) :
    tcb.still_valid st s target slot cap src = ok true := by
  have nul : obj.Slot.is_null src = ok false := by
    unfold obj.Slot.is_null; exact congrArg ok (decide_eq_false hs)
  unfold tcb.still_valid
  simp only [nul, hcs, hso, hsl, same_object_as.thread, bind_ok, Bool.false_eq_true, ↓reduceIte]


/-- **The kernel insert of the source slot `src` into `D`**: `insW` with the source's old successor read from the state. -/
def insSl (st : machine.Store S) [L : LawfulStore st] (s : S) (D src w0 w1 : U64) : S := insW st s D src (sxF (L.mem s (wa src 24#u64))) w0 w1

/-- The two space caps (`CNode`, `Pml4`): inserted as themselves, they are not `Untyped`, not revocable, non-null, the same object. -/
def IsSpaceCap : capability.Cap → Prop
  | .CNode .. => True
  | .Pml4 .. => True
  | _ => False

theorem IsSpaceCap.facts {c : capability.Cap} (h : IsSpaceCap c) (s : S) (src : U64) :
    cdt.set_untyped_cap_as_full st s c c src = ok s ∧ objects.is_cap_revocable c c = ok false ∧
      capability.Cap.is_null c = ok false ∧ objects.same_object_as c c = ok true := by
  cases c <;> simp_all [IsSpaceCap, cdt.set_untyped_cap_as_full, objects.is_cap_revocable, capability.Cap.is_null,
    objects.same_object_as, objects.same_region_as]

/-- **`install_tcb_cap` of a space cap `c` from `src` (still holding `c`) into a `Null` slot of `t`, as writes** (`insSl`); the invoked TCB cap is still in `slot`. -/
theorem tcb.install_tcb_cap.insV {A : Type _} {ar : machine.Arch A} (s : S) (a : A) {t slot idx src w0 w1 : U64} {c : capability.Cap}
    (hc : IsSpaceCap c) (hN : capA st s (slotIdx t idx) = .Null) (hs : src ≠ 0#u64) (hcs : capA st s src = c)
    (hsl : capA st s slot = .Thread t) (hE : capability.Cap.encode c = ok (w0, w1)) :
    tcb.install_tcb_cap st ar s a t slot idx c src = ok (.Ok (), insSl st s (slotIdx t idx) src w0 w1, a) := by
  obtain ⟨hf, hr, hn, hso⟩ := IsSpaceCap.facts (st := st) hc s src
  have still := tcb.still_valid.true (st := st) s t slot src (cap := c) hs ((capA_eq s src).trans (by rw [hcs])) hso
    ((capA_eq s slot).trans (by rw [hsl]))
  have ci : cdt.insert st s c src (slotIdx t idx) = ok (insSl st s (slotIdx t idx) src w0 w1) := by
    unfold cdt.insert
    rw [capA_eq, hcs, bind_ok]
    exact cdt.insert_with_cap.val s hf hr hE (sext48_eq _)
  unfold tcb.install_tcb_cap
  repeat (first
    | (simp only [uncurry_apply_pair, tcb_slot_val, bind_ok, cdt.delete.null (ar := ar) s a hN, core.result.Result.Insts.CoreOpsTry.branch,
        hn, Bool.false_eq_true, ↓reduceIte, still, ci])
    | dsimp only
    | (simp only [uncurry_apply_pair]))

/-- **`still_valid` fails for a null source** (the zero-address buffer). -/
theorem tcb.still_valid.zero (s : S) (target slot : U64) (cap : capability.Cap) :
    tcb.still_valid st s target slot cap 0#u64 = ok false := by
  simp [tcb.still_valid, obj.Slot.is_null]

/-- **`install_buffer` of address `0` (a null source) into a `Null` buffer slot of a non-current `t`**: only the `IPC_BUFFER` word is written, to `0`
(`hcur`: `t` is not the current thread after that write). -/
theorem tcb.install_buffer.zero {A : Type _} {ar : machine.Arch A} (s : S) (a : A) {t slot : U64} (cb : capability.Cap)
    (hN : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null) (hcur : L.curW (L.wr s (wa t 3512#u64) 0#u64) ≠ t) :
    tcb.install_buffer st ar s a t slot 0#u64 (cb, 0#u64) = ok (.Ok (), L.wr s (wa t 3512#u64) 0#u64, a) := by
  have sb : obj.Tcb.set_ipc_buffer st t s 0#u64 = ok (L.wr s (wa t 3512#u64) 0#u64) := by
    obtain ⟨z, hz, hzv⟩ := spec_ex_fd (obj.Tcb.set_ipc_buffer.wr (st := st) s t 0#u64)
    rw [hz, hzv]
  have ne : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t (L.curW (L.wr s (wa t 3512#u64) 0#u64)) = ok false := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
    exact congrArg ok (decide_eq_false (fun e => hcur e.symm))
  unfold tcb.install_buffer
  repeat (first
    | (simp only [uncurry_apply_pair, tcb_slot_val, bind_ok, cdt.delete.null (ar := ar) s a hN, core.result.Result.Insts.CoreOpsTry.branch,
        sb, tcb.still_valid.zero, cur_thread_ok, ne, Bool.false_eq_true, ↓reduceIte])
    | dsimp only
    | (simp only [uncurry_apply_pair]))

set_option maxHeartbeats 4000000 in
/-- **`thread_control_caps` with `UPDATE_SPACE | UPDATE_IPC_BUFFER` (flags `12`), `Null` handlers, address `0`, as writes**: the `CTABLE` slot of `t` receives `cc` from `sa0`,
the `VTABLE` slot `vc` from `sa1`, then the `IPC_BUFFER` word is `0`. Premises: the three target slots `Null`, the sources non-null holding the caps (the second at the state after the first insert),
`slot` holds the `Thread t` cap (likewise), `t` not current after the writes. -/
theorem tcb.thread_control_caps.cfgV {A : Type _} {ar : machine.Arch A} (s : S) (a : A) {t slot sa0 sa1 w0 w1 v0 v1 : U64} {cc vc cb : capability.Cap}
    (hcc : IsSpaceCap cc) (hvc : IsSpaceCap vc) (hE0 : capability.Cap.encode cc = ok (w0, w1)) (hE1 : capability.Cap.encode vc = ok (v0, v1))
    (hN0 : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null) (hs0 : sa0 ≠ 0#u64) (hcs0 : capA st s sa0 = cc) (hsl0 : capA st s slot = .Thread t)
    (hN1 : capA st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) = .Null) (hs1 : sa1 ≠ 0#u64)
    (hcs1 : capA st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 = vc)
    (hsl1 : capA st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) slot = .Thread t)
    (hN2 : capA st (insSl st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) sa1 v0 v1)
      (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (hcur : L.curW (L.wr (insSl st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) sa1 v0 v1)
      (wa t 3512#u64) 0#u64) ≠ t) :
    tcb.thread_control_caps st ar s a t slot (.Null, 0#u64) (.Null, 0#u64) (cc, sa0) (vc, sa1) 0#u64 (cb, 0#u64) 12#u64 =
      ok (.Ok (), L.wr (insSl st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) sa1 v0 v1)
        (wa t 3512#u64) 0#u64, a) := by
  have e1 : (12#u64 : U64) &&& 1#u64 = 0#u64 := by rfl
  have e2 : (12#u64 : U64) &&& 2#u64 = 0#u64 := by rfl
  have e3 : (12#u64 : U64) &&& 4#u64 = 4#u64 := by rfl
  have e4 : (12#u64 : U64) &&& 8#u64 = 8#u64 := by rfl
  have u1 : tcb.UPDATE_FAULT = 1#u64 := by simp [tcb.UPDATE_FAULT]
  have u2 : tcb.UPDATE_TIMEOUT = 2#u64 := by simp [tcb.UPDATE_TIMEOUT]
  have u4 : tcb.UPDATE_SPACE = 4#u64 := by simp [tcb.UPDATE_SPACE]
  have u8 : tcb.UPDATE_IPC_BUFFER = 8#u64 := by simp [tcb.UPDATE_IPC_BUFFER]
  have n0 : ((0#u64 : U64) != 0#u64) = false := by first | rfl | decide | simp
  have n4 : ((4#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have n8 : ((8#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have i0 := tcb.install_tcb_cap.insV (ar := ar) s a (slot := slot) (idx := layout.tcb.SLOT_CTABLE) hcc hN0 hs0 hcs0 hsl0 hE0
  have i1 := tcb.install_tcb_cap.insV (ar := ar) (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) a (slot := slot)
    (idx := layout.tcb.SLOT_VTABLE) hvc hN1 hs1 hcs1 hsl1 hE1
  have ib := tcb.install_buffer.zero (ar := ar) (insSl st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) sa1 v0 v1)
    a (slot := slot) cb hN2 hcur
  unfold tcb.thread_control_caps
  repeat (first
    | (simp only [uncurry_apply_pair, u1, u2, u4, u8, e1, e2, e3, e4, lift, bind_ok, n0, n4, n8, Bool.false_eq_true, ↓reduceIte, i0, i1, ib,
        core.result.Result.Insts.CoreOpsTry.branch])
    | dsimp only
    | (simp only [uncurry_apply_pair]))


set_option maxHeartbeats 4000000 in
/-- **`decode_configure` of `Configure(0, 0, 0; CNode, Pml4 (mapped), buffer-slot)` reduces to the `thread_control_caps` call at the restart's state**: the three extras `sa0, sa1, sa2`
(`CNode p r g d`, `Pml4 q true m`, any cap `cb`), the three data words `0` (no guard update), `Null` `CTABLE` / `VTABLE` slots of `t`, address `0`;
the call is `htc` (`thread_control_caps.cfgV`) with the derived caps (themselves) and the buffer `(cb, 0)`. -/
theorem tcb.decode_configure.cfgV {A : Type _} {ar : machine.Arch A} (s s1 : S) (a : A) {t sa0 sa1 sa2 p r g d q m : U64} {cb : capability.Cap}
    {R : core.result.Result Unit error.Exc × S × A} (c : tcb.Ctx) (hge : c.length >= 3#u64)
    (hx0 : tcb.extra c 0#usize = ok (some sa0)) (hx1 : tcb.extra c 1#usize = ok (some sa1)) (hx2 : tcb.extra c 2#usize = ok (some sa2))
    (hca0 : capA st s sa0 = .CNode p r g d) (hca1 : capA st s sa1 = .Pml4 q true m) (hca2 : capA st s sa2 = cb)
    (h0 : tcb.arg st s c 0#u64 = ok 0#u64) (h1 : tcb.arg st s c 1#u64 = ok 0#u64) (h2 : tcb.arg st s c 2#u64 = ok 0#u64)
    (hN0 : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null) (hN1 : capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hrc : tcb.restart_caller st s = ok s1)
    (htc : tcb.thread_control_caps st ar s1 a t c.slot (.Null, 0#u64) (.Null, 0#u64) (.CNode p r g d, sa0) (.Pml4 q true m, sa1) 0#u64
      (cb, 0#u64) 12#u64 = ok R) :
    tcb.decode_configure st ar s a t c = ok R := by
  have ew : ∀ (i : Std.Usize) (x : U64), tcb.extra c i = ok (some x) → tcb.extra_with_length c i 3#u64 = ok (.Ok x) :=
    fun i x hx => by
      unfold tcb.extra_with_length
      simp only [hx, bind_ok, hge, ↓reduceIte]
  have lr : ∀ (i : U64), capA st s (slotIdx t i) = .Null → cdt.slot_cap_long_running_delete st s (slotIdx t i) = ok false := fun i h => by
    unfold cdt.slot_cap_long_running_delete
    simp only [capA_eq, h, capability.Cap.is_null, bind_ok, ↓reduceIte]
  have z0 : ((0#u64 : U64) != 0#u64) = false := by first | rfl | decide | simp
  have dr : tcb.derive_roots st s t 0#u64 0#u64 sa0 sa1 = ok (.Ok (.CNode p r g d, .Pml4 q true m)) := by
    unfold tcb.derive_roots tcb.derive_with_data
    simp only [tcb_slot_val, lr _ hN0, lr _ hN1, bind_ok, capA_eq, hca0, hca1, z0, Bool.false_eq_true, ↓reduceIte,
      objects.derive_cap, tcb.is_cnode, vspace.is_valid_vtable_root, core.result.Result.Insts.CoreOpsTry.branch]
  have dfb : tcb.derive_for_buffer st s 0#u64 sa2 = ok (.Ok (cb, 0#u64)) := by
    unfold tcb.derive_for_buffer
    simp only [↓reduceIte, capA_eq, hca2, bind_ok]
  have f12 : (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) = 12#u64 := by
    simp [tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]; rfl
  unfold tcb.decode_configure
  repeat (first
    | (simp only [ew _ _ hx0, ew _ _ hx1, ew _ _ hx2, h0, h1, h2, dr, dfb, f12, hrc, htc, lift, bind_ok, Bool.false_eq_true, ↓reduceIte,
        uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch])
    | dsimp only)


/-- **A slot's words** `x`, `x+8` (its cap). -/
def RdW (x b : U64) : Prop := b = x ∨ b = wa x 8#u64

/-- **The words a CDT insert writes**: the destination's four words, the source's `NEXT`, the old successor's `PREV`. -/
def InsFoot (D src nx b : U64) : Prop := b = D ∨ b = wa D 8#u64 ∨ b = wa D 16#u64 ∨ b = wa D 24#u64 ∨ b = wa src 24#u64 ∨ b = wa nx 16#u64

/-- The source's old successor, as the kernel reads it. -/
abbrev nxA (st : machine.Store S) [L : LawfulStore st] (s : S) (src : U64) : U64 := sxF (L.mem s (wa src 24#u64))

theorem al_wa {x k : U64} (hx : Aligned x) (hk : k.val % 8 = 0) : Aligned (wa x k) := by
  unfold Aligned at *
  rw [core.num.U64.wrapping_add_val_eq]
  simp [U64.size_def, U64.numBits]; omega

/-- **An insert writes only `InsFoot`** (aligned slot addresses; the successor aligned when present). -/
theorem insW.writes (s : S) {D src nx w0 w1 : U64} (hD : Aligned D) (hS : Aligned src) (hX : nx ≠ 0#u64 → Aligned nx) :
    WritesIn st s (insW st s D src nx w0 w1) (InsFoot D src nx) := by
  have a8 := al_wa hD (k := 8#u64) (by simp)
  have a16 := al_wa hD (k := 16#u64) (by simp)
  have a24 := al_wa hD (k := 24#u64) (by simp)
  have s24 := al_wa hS (k := 24#u64) (by simp)
  unfold insW
  dsimp only
  by_cases h : nx = 0#u64
  · rw [if_pos h]
    refine (((((writesIn_wr hD).trans (writesIn_wr a8)).trans (writesIn_wr a16)).trans (writesIn_wr a24)).trans
      (writesIn_wr s24)).mono (fun b hb => ?_)
    rcases hb with ((((e | e) | e) | e) | e) <;> simp [InsFoot, e]
  · rw [if_neg h]
    have n16 := al_wa (hX h) (k := 16#u64) (by simp)
    refine ((((((writesIn_wr hD).trans (writesIn_wr a8)).trans (writesIn_wr a16)).trans (writesIn_wr a24)).trans
      (writesIn_wr s24)).trans (writesIn_wr n16)).mono (fun b hb => ?_)
    rcases hb with (((((e | e) | e) | e) | e) | e) <;> simp [InsFoot, e]

/-- **A slot's cap is unchanged by writes that avoid its two words.** -/
theorem capA_wr {s s' : S} {A : U64 → Prop} (h : WritesIn st s s' A) {x : U64} (hx : Aligned x) (h0 : ¬ A x) (h8 : ¬ A (wa x 8#u64)) :
    capA st s' x = capA st s x := by
  unfold capA
  rw [h.mem_eq hx h0, h.mem_eq (al_wa hx (k := 8#u64) (by simp)) h8]

/-- **The current-thread word and the scheduler action are unchanged by writes that avoid the node words.** -/
theorem writesIn_curAct {T : Set U64} {s s' : S} {A : U64 → Prop} (h : WritesIn st s s' A) (np : NodePlaced st T s (L.cpu s))
    (hn : ∀ o : U64, o.val < 4288 → ¬ A (L.nodeAt s (L.cpu s) o)) : L.curW s' = L.curW s ∧ L.actionW s' = L.actionW s := by
  have k : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) :=
    fun o ho h8 => by
      rw [h.2.1, nodeAt_of_ksb h.1]; exact h.mem_eq (nodeAt_aligned np ho h8) (hn o ho)
  exact ⟨k layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]),
    k layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])⟩


theorem wa_ne_self {D k : U64} (hk : k ≠ 0#u64) : wa D k ≠ D := fun e => by
  have h := congrArg UScalar.val e
  rw [core.num.U64.wrapping_add_val_eq] at h
  have hD := UScalar.hBounds D
  have hk' : k.val ≠ 0 := fun z => hk (UScalar.eq_of_val_eq (by simpa using z))
  have hkb := UScalar.hBounds k
  simp [U64.size_def, U64.numBits] at h hD hkb
  omega

theorem wa_ne_wa {D k k' : U64} (hk : k ≠ k') : wa D k ≠ wa D k' := fun e => hk (by
  have h := congrArg UScalar.val e
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq] at h
  have hD := UScalar.hBounds D
  have hkb := UScalar.hBounds k
  have hkb' := UScalar.hBounds k'
  simp [U64.size_def, U64.numBits] at h hD hkb hkb'
  exact UScalar.eq_of_val_eq (by omega))

/-- **After an insert the destination holds the cap words and `PREV = src`** (the words are not the later-written `NEXT` words). -/
theorem insW.cap (s : S) {D src nx w0 w1 : U64} (aD : Aligned D) (hS : Aligned src) (hX : nx ≠ 0#u64 → Aligned nx)
    (n24 : ∀ b, (b = D ∨ b = wa D 8#u64 ∨ b = wa D 16#u64) → b ≠ wa D 24#u64 ∧ b ≠ wa src 24#u64 ∧ (nx ≠ 0#u64 → b ≠ wa nx 16#u64)) :
    L.mem (insW st s D src nx w0 w1) D = w0 ∧ L.mem (insW st s D src nx w0 w1) (wa D 8#u64) = w1 ∧
      L.mem (insW st s D src nx w0 w1) (wa D 16#u64) = src := by
  have a8 := al_wa aD (k := 8#u64) (by simp)
  have a16 := al_wa aD (k := 16#u64) (by simp)
  have a24 := al_wa aD (k := 24#u64) (by simp)
  have s24 := al_wa hS (k := 24#u64) (by simp)
  have e80 : wa D 8#u64 ≠ D := wa_ne_self (by simp)
  have e160 : wa D 16#u64 ≠ D := wa_ne_self (by simp)
  have e168 : wa D 16#u64 ≠ wa D 8#u64 := wa_ne_wa (by simp)
  have c0 := n24 D (Or.inl rfl)
  have c8 := n24 _ (Or.inr (Or.inl rfl))
  have c16 := n24 _ (Or.inr (Or.inr rfl))
  unfold insW
  dsimp only
  by_cases h : nx = 0#u64
  · rw [if_pos h]
    refine ⟨?_, ?_, ?_⟩
    · rw [wr_off s24 aD c0.2.1, wr_off a24 aD c0.1, wr_off a16 aD e160.symm, wr_off a8 aD e80.symm]; exact wr_on aD
    · rw [wr_off s24 a8 c8.2.1, wr_off a24 a8 c8.1, wr_off a16 a8 e168.symm]; exact wr_on a8
    · rw [wr_off s24 a16 c16.2.1, wr_off a24 a16 c16.1]; exact wr_on a16
  · rw [if_neg h]
    have n16 := al_wa (hX h) (k := 16#u64) (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [wr_off n16 aD (c0.2.2 h), wr_off s24 aD c0.2.1, wr_off a24 aD c0.1, wr_off a16 aD e160.symm, wr_off a8 aD e80.symm]; exact wr_on aD
    · rw [wr_off n16 a8 (c8.2.2 h), wr_off s24 a8 c8.2.1, wr_off a24 a8 c8.1, wr_off a16 a8 e168.symm]; exact wr_on a8
    · rw [wr_off n16 a16 (c16.2.2 h), wr_off s24 a16 c16.2.1, wr_off a24 a16 c16.1]; exact wr_on a16

end

end Fl4ProofsA64.P1.W7.R.ST
