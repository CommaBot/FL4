-- GENERATED from Fl4Proofs/P2/AccessIoAlt.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the I/O port path's declines (line p2io)

`PathObl.dec_alt` for `syscall.handle_ioport_local`: a run that declines at the
entry `s` declines from every alternative state, writing only `IoDS`.

* `Ag`: two states with the same core and kernel base and equal on a set;
  `cst`: reads as constants; `here_congr`, `suff_congr`, `lib_congr`: the path's read-only
  checks give the same answer at `Ag` states (they read inside the set, by
  their guard lemmas);
* `slot_back`: at an alternative state, a slot holding a CNode or I/O port cap
  held the same cap at `s` (a Null / Frame slot only changes to Null / Frame);
  `rab_loop_back`, `lookup_back`, `inv_back`: a passing `invocation_ok` passes at `s`;
* `upd_eq`: `update_timestamp` on one domain; `ioTail_true`: all checks passing,
  a run that returns is accepted;
* `io_dec_alt_acc`: a declined run's alternative is not accepted;
* `ioTail_dec`, `handle_dec`: a declined run on another store instance;
  `io_dec_guard`, `io_dec_mguard`: `guard` (writes `IoDS`) and `mguard`.

Premises: those of `IoPre`, `RegionOK` / `IoLayA` [J].

AArch64 copy (P2-A64S): only the generic `Ag` / `cst` tools and `upd_eq` / `upd_fwd` (a64: dropped
declarations are the I/O port path's CSpace walk and tail; AArch64 has no I/O ports).
-/
import Fl4ProofsA64.P2.VmRBase  -- a64: x86_64 P2.AccessIoStep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region tcbOwner TcbSlot NullOrFrame slotOwner RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop} {x y z : S}

/-- Same core, same kernel base, equal on `R`. -/
structure Ag (st : machine.Store S) [L : LawfulStore st] (R : U64 → Prop) (x y : S) : Prop where
  k : L.ksb y = L.ksb x
  c : L.cpu y = L.cpu x
  m : ∀ b, R b → L.mem y b = L.mem x b

/-- A store whose reads are constants. -/
def cst (rd : U64 → Result U64) (rp : U64 → Result (U64 × U64)) (ks cp : Result U64) : machine.Store S where
  frame_masks := fun _ => fail .panic
  read := fun _ a => rd a
  read_pair := fun _ a => rp a
  write := fun _ _ _ => fail .panic
  zero := fun _ _ _ => fail .panic
  clear_free := fun _ _ _ => fail .panic
  ks_base := fun _ => ks
  cur_cpu := fun _ => cp
  fetch_and := fun _ _ _ => fail .panic

open Classical in
theorem ag_cst (h : Ag st R x y) :
    cst (S := S) (fun a => (guard st R W).read x a) (fun a => (guard st R W).read_pair x a) (st.ks_base x) (st.cur_cpu x) =
      cst (fun a => (guard st R W).read y a) (fun a => (guard st R W).read_pair y a) (st.ks_base y) (st.cur_cpu y) := by
  have e1 : (fun a => (guard st R W).read x a) = fun a => (guard st R W).read y a := by
    funext a
    by_cases ha : R a
    · rw [guard_read ha, guard_read ha, L.read_eq, L.read_eq, h.m a ha]
    · rw [guard_read_out ha, guard_read_out ha]
  have e2 : (fun a => (guard st R W).read_pair x a) = fun a => (guard st R W).read_pair y a := by
    funext a
    by_cases ha : R a ∧ R (core.num.U64.wrapping_add a 8#u64)
    · rw [guard_read_pair ha.1 ha.2, guard_read_pair ha.1 ha.2, L.read_pair_eq, L.read_pair_eq, h.m _ ha.1, h.m _ ha.2]
    · show (if R a ∧ R (core.num.U64.wrapping_add a 8#u64) then st.read_pair x a else fail .panic) =
        (if R a ∧ R (core.num.U64.wrapping_add a 8#u64) then st.read_pair y a else fail .panic)
      rw [if_neg ha, if_neg ha]
  rw [e1, e2, L.ks_base_eq, L.ks_base_eq, L.cur_cpu_eq, L.cur_cpu_eq, h.k, h.c]

theorem here_ag (h : Ag st R x y) (t : U64) :
    fastpath.schedulable_here (guard st R W) x t = fastpath.schedulable_here (guard st R W) y t := by
  have e1 : ∀ z : S, fastpath.schedulable_here (guard st R W) z t =
      fastpath.schedulable_here (cst (S := S) (fun a => (guard st R W).read z a) (fun a => (guard st R W).read_pair z a)
        (st.ks_base z) (st.cur_cpu z)) z t := fun z => rfl
  rw [e1 x, e1 y, ag_cst h]; rfl

theorem suff_ag {A : Type} {ar : machine.Arch A} (h : Ag st R x y) (a : A) (sc u : U64) :
    sporadic.sufficient (guard st R W) ar x a sc u = sporadic.sufficient (guard st R W) ar y a sc u := by
  have e1 : ∀ z : S, sporadic.sufficient (guard st R W) ar z a sc u =
      sporadic.sufficient (cst (S := S) (fun a => (guard st R W).read z a) (fun a => (guard st R W).read_pair z a)
        (st.ks_base z) (st.cur_cpu z)) ar z a sc u := fun z => rfl
  rw [e1 x, e1 y, ag_cst h]; rfl

-- a64: dropped lib_ag (AArch64 body differs)

theorem Ag.node (h : Ag st R x y) (o : U64) : L.nodeAt y (L.cpu y) o = L.nodeAt x (L.cpu x) o := by
  rw [h.c, nodeAt_of_ksb h.k]

theorem Ag.rdHead (h : Ag st R x y) {sc : U64} (hs : RdHead (L := L) R x sc) : RdHead (L := L) R y sc := by
  unfold RdHead LawfulStore.rhead at hs ⊢
  rw [h.m _ hs.1]; exact hs

/-- The check `schedulable_here` at `Ag` states. -/
theorem here_congr (h : Ag st R x y) {t : U64}
    (hct : R (ctA (L := L) x)) (htm : R (tmA (L := L) x)) (hrh : R (rhA (L := L) x))
    (htd : L.mem x (tmA (L := L) x) ≠ 0#u64 → R (core.num.U64.wrapping_add (L.mem x (tmA (L := L) x)) 3528#u64))
    (hrs : L.mem x (rhA (L := L) x) ≠ 0#u64 → R (scA (L.mem x (rhA (L := L) x))) ∧
      RdHead (L := L) R x (L.mem x (scA (L.mem x (rhA (L := L) x)))))
    (hdt : R (core.num.U64.wrapping_add (L.ksb x) layout.ks.DOMAIN_TIME))
    (hcd : R (core.num.U64.wrapping_add (L.ksb x) layout.ks.CUR_DOMAIN))
    (haf : R (affA t)) (hdo : R (core.num.U64.wrapping_add t 3432#u64)) (hsc : R (scA t)) (hiq : R (inqA t)) :
    fastpath.schedulable_here st y t = fastpath.schedulable_here st x t := by
  have e1 : L.mem y (tmA (L := L) y) = L.mem x (tmA (L := L) x) := by
    show L.mem y (L.nodeAt y (L.cpu y) _) = _
    rw [h.node]; exact h.m _ htm
  have e2 : L.mem y (rhA (L := L) y) = L.mem x (rhA (L := L) x) := by
    show L.mem y (L.nodeAt y (L.cpu y) _) = _
    rw [h.node]; exact h.m _ hrh
  have gx := fastpath.schedulable_here.guard (gS := PathObl.guard st R (fun _ => True)) x t hct htm hrh htd hrs hdt hcd haf hdo hsc hiq
  have gy := fastpath.schedulable_here.guard (gS := PathObl.guard st R (fun _ => True)) y t
    (by show R (L.nodeAt y (L.cpu y) _); rw [h.node]; exact hct)
    (by show R (L.nodeAt y (L.cpu y) _); rw [h.node]; exact htm)
    (by show R (L.nodeAt y (L.cpu y) _); rw [h.node]; exact hrh)
    (by rw [e1]; exact htd)
    (by
      rw [e2]; intro h0
      obtain ⟨r1, r2⟩ := hrs h0
      rw [h.m _ r1]; exact ⟨r1, h.rdHead r2⟩)
    (by rw [h.k]; exact hdt) (by rw [h.k]; exact hcd) haf hdo hsc hiq
  rw [← gy, ← gx, here_ag h]

theorem suff_congr {A : Type} {ar : machine.Arch A} (h : Ag st R x y) (a : A) {sc u : U64}
    (hs : RdHead (L := L) R x sc) : sporadic.sufficient st ar y a sc u = sporadic.sufficient st ar x a sc u := by
  have gx := sporadic.sufficient.guard (gS := PathObl.guard st R (fun _ => True)) ar x a sc u hs
  have gy := sporadic.sufficient.guard (gS := PathObl.guard st R (fun _ => True)) ar y a sc u (h.rdHead hs)
  rw [← gy, ← gx, suff_ag h]

-- a64: dropped lib_congr (AArch64 body differs)

theorem cap_congr_ag (h : Ag st R x y) {sl : U64} (h0 : R sl) (h8 : R (core.num.U64.wrapping_add sl 8#u64)) :
    obj.Slot.cap st sl y = obj.Slot.cap st sl x := by
  unfold obj.Slot.cap
  rw [L.read_pair_eq, L.read_pair_eq, h.m _ h0, h.m _ h8]

theorem Ag.wr (hR : ∀ b, R b → Aligned b) (h : Ag st R x y) {a v : U64} (ha : Aligned a) :
    Ag st R (L.wr x a v) (L.wr y a v) := by
  refine ⟨by rw [L.ksb_wr, L.ksb_wr]; exact h.k, by rw [L.cpu_wr, L.cpu_wr]; exact h.c, fun b hb => ?_⟩
  rw [L.mem_wr _ _ _ _ ha (hR b hb), L.mem_wr _ _ _ _ ha (hR b hb), h.m b hb]

/-! ## The walk, backwards -/

-- a64: dropped CapBack (AArch64 body differs)

-- a64: dropped rab_body_back (AArch64 body differs)

-- a64: dropped rab_loop_back (AArch64 body differs)

-- a64: dropped lookup_back (AArch64 body differs)

-- a64: dropped inv_back (AArch64 body differs)

/-! ## The prefix -/

/-- `update_timestamp` with one domain. -/
theorem upd_eq {A : Type} {ar : machine.Arch A} {s s' : S} {a a' : A} (h : sched.update_timestamp st ar s a = ok (s', a')) :
    ∃ now, ar.now a = ok (now, a') ∧
      s' = L.wr (L.wr s (ctA (L := L) s) now) (cnA (L := L) s)
        (core.num.U64.wrapping_add (L.mem (L.wr s (ctA (L := L) s) now) (cnA (L := L) s))
          (core.num.U64.wrapping_sub now (L.mem s (ctA (L := L) s)))) := by
  unfold sched.update_timestamp at h
  rw [cur_time_ok] at h
  simp only [bind_ok] at h
  obtain ⟨⟨now, a1⟩, hn, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair, L.cur_cpu_eq, bind_ok, lift] at h
  rw [eq_ok_of_spec (obj.node_set.spec (L := L) s _ _ _)] at h
  simp only [bind_ok] at h
  rw [consumed_ok] at h
  simp only [bind_ok] at h
  unfold sched.set_consumed at h
  simp only [L.cur_cpu_eq, bind_ok] at h
  rw [eq_ok_of_spec (obj.node_set.spec (L := L) _ _ _ _)] at h
  simp only [bind_ok] at h
  have hd : ¬ (layout.NUM_DOMAINS > 1#u64) := by simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [if_neg hd] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  refine ⟨now, hn, ?_⟩
  rw [← e1]
  simp only [nd_wr]

theorem upd_fwd {A : Type} {ar : machine.Arch A} {s : S} {a a' : A} {now : U64} (h : ar.now a = ok (now, a')) :
    sched.update_timestamp st ar s a = ok (L.wr (L.wr s (ctA (L := L) s) now) (cnA (L := L) s)
        (core.num.U64.wrapping_add (L.mem (L.wr s (ctA (L := L) s) now) (cnA (L := L) s))
          (core.num.U64.wrapping_sub now (L.mem s (ctA (L := L) s)))), a') := by
  unfold sched.update_timestamp
  rw [cur_time_ok]
  simp only [bind_ok]
  rw [h]
  simp only [bind_ok, uncurry_apply_pair, L.cur_cpu_eq, lift]
  rw [eq_ok_of_spec (obj.node_set.spec (L := L) s _ _ _)]
  simp only [bind_ok]
  rw [consumed_ok]
  simp only [bind_ok]
  unfold sched.set_consumed
  simp only [L.cur_cpu_eq, bind_ok]
  rw [eq_ok_of_spec (obj.node_set.spec (L := L) _ _ _ _)]
  simp only [bind_ok]
  have hd : ¬ (layout.NUM_DOMAINS > 1#u64) := by simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [if_neg hd]
  simp only [nd_wr]

-- a64: dropped ioTail_true (AArch64 body differs)

end

end Fl4ProofsA64.P2.PathObl
