/-
P1 (aarch64): the concrete ASID-pool and root-cap writes of Assign.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Assign
import Fl4ProofsA64.P1.S1aR2MapWrite

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "wm" => core.num.U64.wrapping_mul

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Cs Vc Ub U Ac Rp Nt : Set U64}
  {Lv Re bits : U64 → Nat} {s q : S} {n slot pool base : U64}
  {A : Type _} {ar : machine.Arch A} {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- Only an unassigned native, HighVSpace or level-zero Stage-2 root is assignable. -/
def S1aUnassignedRoot (c : capability.Cap) (root tag : U64) : Prop :=
  (tag = 0#u64 ∧ ∃ asid, c = .Pml4 root false asid) ∨
    (tag = 2#u64 ∧ ∃ asid, c = .HighVSpace root false asid) ∨
    (tag = 1#u64 ∧ ∃ asid va, c = .Ept root 0#u64 false asid va)

/-- Publication writes one mapped root capability and one scanned empty pool entry. -/
structure S1aAssignWrite (st : machine.Store S) [L : LawfulStore st]
    (OS Pt Pp : Set U64) (s q : S) (pool x root tag asid index off : U64) : Prop where
  poolLive : pool ∈ PoolSet st Pp s
  poolIndex : index.val < 128
  poolLink : L.mem s (wa (L.ksb s) (AtOff index)) = pool
  poolNonzero : pool ≠ 0#u64
  offBound : off.val < 4096
  offAligned : off.val % 8 = 0
  asidValue : asid.val = index.val * 512 + off.val / 8
  asidNonzero : asid ≠ 0#u64
  empty : L.mem s (wa pool off) = 0#u64
  rootSlot : x ∈ OS
  before : S1aUnassignedRoot (capA st s x) root tag
  after : MappedAsidRoot (capA st q x) root asid tag
  write : S1aMapWrite st OS Pt s q x (wa pool off) (root ||| tag) (capA st q x)

private theorem assignPoolIndex {i : U64} (shift : i.val = base.val >>> vspace.ASID_LOW_BITS.val)
    {j : U64} (align : base.val = j.val * 512) : i = j := by
  apply UScalar.eq_of_val_eq
  rw [shift, P0.Consts.vspace.ASID_LOW_BITS.val_eq, Nat.shiftRight_eq_div_pow, align]
  omega

private theorem assignInPool (h : S1aPoolCaps st H OS Pt Pp s) {i : U64}
    (hi : i.val < 128) (link : L.mem s (wa (L.ksb s) (AtOff i)) = pool) (nz : pool ≠ 0#u64) :
    pool ∈ PoolSet st Pp s := by
  have member := (h.present i hi pool link nz).1
  obtain ⟨lo, high, aligned⟩ := AtOff.v i
  exact ⟨member, AtOff i, lo, high, aligned, link, nz⟩

private theorem assignWriteTail
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS)
    (poolCaps : S1aPoolCaps st H OS Pt Pp s) {mid : S}
    {x root tag asid index off : U64} {nc : capability.Cap}
    (hi : index.val < 128) (link : L.mem s (wa (L.ksb s) (AtOff index)) = pool)
    (nz : pool ≠ 0#u64) (width : off.val < 4096) (aligned : off.val % 8 = 0)
    (asidEq : asid.val = index.val * 512 + off.val / 8) (nonzero : asid ≠ 0#u64)
    (empty : L.mem s (wa pool off) = 0#u64) (member : x ∈ OS)
    (before : S1aUnassignedRoot (capA st s x) root tag) (mapped : MappedAsidRoot nc root asid tag)
    (cap : capA st mid x = nc) (keep : VsKeep st (L.ksb s) Pt s mid)
    (other : ∀ y ∈ OS, y ≠ x → capA st mid y = capA st s y)
    (baseEq : L.ksb mid = L.ksb s) :
    st.write mid (wa pool off) (root ||| tag) ⦃ q =>
      S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off ⦄ := by
  have live := assignInPool poolCaps hi link nz
  have word : PtW Pt (wa pool off) := ⟨pool, (poolCaps.present index hi pool link nz).2.1, off, width, aligned, rfl⟩
  have al := vr.al _ (Or.inl word)
  refine WP.spec_mono (LawfulStore.write_spec mid (wa pool off) (root ||| tag)) fun out eq => ?_
  subst out
  have edit := S1aMapWrite.ofTail (word := root ||| tag) vr os member baseEq keep cap other word (writesIn_wr al) (L.mem_wr_same al)
  have after := edit.cap.symm ▸ mapped
  have store : S1aMapWrite st OS Pt s _ x (wa pool off) (root ||| tag) (capA st _ x) :=
    edit.cap.symm ▸ edit
  exact ⟨live, hi, link, nz, width, aligned, asidEq, nonzero, empty, member, before, after, store⟩

set_option hygiene false in
local macro "assignReject" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (Or.inl rfl)
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok]
     exact (WP.spec_ok _).2 (Or.inl rfl)))

set_option hygiene false in
local macro "assignExactTail" : tactic => `(tactic|
  (
    step as ⟨idx, shifted⟩
    have idEq := assignPoolIndex shifted baseAligned
    subst idx
    rw [vspace.asid_table.eq, bind_ok, poolLink]
    rw [if_neg poolNz]
    have checkPool : (pool != pool) = false := by simp
    simp only [checkPool, Bool.false_eq_true, ite_false]
    refine WP.spec_bind (vspace.decode_loop1.emptyWord (s := s) base pool 0#u64 (by decide)) fun entry ⟨bound, empty⟩ => ?_
    refine spec_ite (fun _ => by assignReject) (fun full => ?_)
    have entryBound : entry.val < 512 := by
      have notFull : entry.val ≠ 512 := by
        intro eq
        exact full (UScalar.eq_of_val_eq eq)
      omega
    obtain ⟨idNonzero, emptyWord⟩ := empty entryBound
    obtain ⟨idVal, idLow⟩ := assign_asid_offset baseAligned idxBound entryBound
    simp only [lift, bind_ok]
    refine WP.spec_bind (sched.set_thread_state.mapCap vr P.os member D) fun start capWrite => ?_
    have idBound : (wa base entry).val < 2 ^ 20 := by rw [idVal]; omega
    have rt := roundTrip (wa base entry) idBound
    have next := mapped (wa base entry)
    simp only [vspace.ROOT_S1, vspace.ROOT_S2, vspace.ROOT_HIGH, if_pos rfl,
      show (0#u64 : U64) ≠ 1#u64 by decide, show (0#u64 : U64) ≠ 2#u64 by decide,
      show (2#u64 : U64) ≠ 1#u64 by decide, ite_false]
    refine WP.spec_bind (capWrite _ _ rt) fun q ⟨baseEq, keep, setCap, other⟩ => ?_
    simp only [lift, bind_ok, idLow]
    step as ⟨off, offsetVal⟩
    have offset : off = wm entry 8#u64 :=
      UScalar.eq_of_val_eq (by rw [mul8_val (by omega : entry.val ≤ 511)]; simpa using offsetVal)
    rw [offset] at offsetVal
    simp only [lift, bind_ok, offset]
    refine WP.spec_bind (assignWriteTail vr P.os h.poolCaps idxBound poolLink poolNz
      (by omega) (by omega) (by omega) idNonzero emptyWord member before next setCap keep other baseEq) fun out effect => ?_
    exact (WP.spec_ok _).2 (Or.inr ⟨x, root, _, _, _, _, effect⟩)
  ))

set_option maxHeartbeats 4000000 in
/-- The Assign decoder publishes exactly one matched root and scanned pool
word in any of its three successful arms. Every rejection keeps the input state. -/
theorem vspace.decode.assignExactWrite
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pool base) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (src : obj.Slot.cap st slot s = ok (.AsidPool pool base))
    (a : A) (len buf : U64) (call : Bool) :
    vspace.decode st ar s a fl4_abi.label.ARMASIDPoolAssign len slot (.AsidPool pool base) call buf extra ⦃ r =>
      r.2.1 = s ∨ ∃ x root tag asid index off,
        S1aAssignWrite st OS Pt Pp s r.2.1 pool x root tag asid index off ⦄ := by
  have cap := okinj ((capA_eq s slot).symm.trans src)
  obtain ⟨idx, idxBound, baseAligned, poolNz, poolLink⟩ := h.poolCaps.cap slot P.src pool base cap
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  try dsimp only
  have lbl : (fl4_abi.label.ARMASIDPoolAssign != fl4_abi.label.ARMASIDPoolAssign) = false := by simp
  simp only [lbl, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun o slotInfo => ?_
  rcases o with _ | x
  · assignReject
  have member := P.ext x (slotInfo x rfl).1 (slotInfo x rfl).2
  try dsimp only
  rw [capA_eq, bind_ok]
  have wf : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  generalize old : capA st s x = c at wf
  cases c <;> try assignReject
  case Pml4 root m oldId =>
    try dsimp only
    refine spec_ite (fun _ => by assignReject) (fun no => ?_)
    have no := Bool.eq_false_of_not_eq_true no
    have before : S1aUnassignedRoot (capA st s x) root 0#u64 := Or.inl ⟨rfl, oldId, old.trans (by rw [no])⟩
    have roundTrip := fun (id : U64) (_ : id.val < 2 ^ 20) => CapRt.rt_Pml4 root true id wf
    have mapped := fun id => show MappedAsidRoot (.Pml4 root true id) root id 0#u64 from Or.inl ⟨rfl, rfl⟩
    assignExactTail
  case Ept root level m oldId oldVa =>
    try dsimp only
    split
    · rename_i levelZero
      try subst levelZero
      try dsimp only
      refine spec_ite (fun _ => by assignReject) (fun no => ?_)
      have no := Bool.eq_false_of_not_eq_true no
      have before : S1aUnassignedRoot (capA st s x) root 1#u64 :=
        Or.inr (Or.inr ⟨rfl, oldId, oldVa, old.trans (by rw [no]; congr 1 <;> decide)⟩)
      have roundTrip (id : U64) (bound : id.val < 2 ^ 20) :=
        CapRt.rt_Ept root 0#u64 true id 0#u64 ⟨wf.1, by decide, bound, by decide⟩
      have mapped (id : U64) : MappedAsidRoot (.Ept root 0#u64 true id 0#u64) root id 1#u64 :=
        Or.inr (Or.inl ⟨rfl, 0#u64, rfl⟩)
      simp only [vspace.decode_loop2.eq_loop1]
      assignExactTail
    · assignReject
  case HighVSpace root m oldId =>
    try dsimp only
    refine spec_ite (fun _ => by assignReject) (fun no => ?_)
    have no := Bool.eq_false_of_not_eq_true no
    have before : S1aUnassignedRoot (capA st s x) root 2#u64 := Or.inr (Or.inl ⟨rfl, oldId, old.trans (by rw [no])⟩)
    have roundTrip := fun (id : U64) (_ : id.val < 2 ^ 20) => CapRt.rt_HighVSpace root true id wf
    have mapped := fun id => show MappedAsidRoot (.HighVSpace root true id) root id 2#u64 from Or.inr (Or.inr ⟨rfl, rfl⟩)
    simp only [vspace.decode_loop3.eq_loop1]
    assignExactTail

end Fl4ProofsA64.P1.W7.R.ST
