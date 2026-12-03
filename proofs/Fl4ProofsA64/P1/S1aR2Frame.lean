/-
P1 (aarch64, A64-S1A gen 41): R2 framing for the caller's restart and cache invocations.
Restart writes only outside unmapped table objects. The cache paths keep the store or restart the caller.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aVsUnm
import Fl4ProofsA64.P1.S1aS2Dec
import Fl4ProofsA64.P1.S1aVsDec
import Fl4ProofsA64.P1.S1aBootU
import Fl4ProofsA64.P1.MdbVsFlQ
import Fl4ProofsA64.P1.MdbEptQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Cs Vc Ub Pt Pp Tb Hr Te Kt U Ac : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {cap : capability.Cap}

/-- The placement of R2's tables and pools, including detached HighVSpace roots. -/
structure S1aR2Place (Pt Pp Tb Hr Te : Set U64) (Lv bits : U64 → Nat) (kb : U64) : Prop where
  pools : Pp ⊆ Pt
  tables : Tb ⊆ Pt
  granules : Gran Te bits ⊆ Pt
  high : HrOK kb Pp Tb Lv Hr
  stage2 : S2OK Te bits Hr

/-- **`hD` from the heap**: no Stage-2 object starts at a 13-bit object's upper granule (`HeapOK.disj` / `fits`). -/
theorem TeH.hD {Te : Set U64} {Re bits : U64 → Nat} {n : U64} (hH : HeapOK H) (h : TeH H Te Re bits n) :
    ∀ p ∈ Te, bits p = 13 → wa p 4096#u64 ∉ Te := by
  intro p hp h13 hq
  have e1 := (h p hp).1
  have e2 := (h _ hq).1
  have hf := hH.fits p _ e1
  simp only [HKind.bits, h13] at hf
  norm_num at hf
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  have hv : (wa p 4096#u64).val = p.val + 4096 := by rw [wadd_val (by rw [h4]; omega), h4]
  have hne : p ≠ wa p 4096#u64 := fun e => by have := congrArg UScalar.val e; omega
  have hd := hH.disj p _ _ _ e1 e2 hne
  simp only [HKind.bits, h13] at hd
  rw [hv] at hd
  have h1 := @Nat.one_le_two_pow (bits (wa p 4096#u64))
  generalize (2 : Nat) ^ bits (wa p 4096#u64) = Z at hd h1
  norm_num at hd
  omega

/-- **S1aS2Dec's `S2DecTy.ofS2Ty` with `hR` / `hD` from `TeH`.** -/
theorem S2DecTy.ofTeH {n : U64} {Pp Hr Te : Set U64} {Re bits : U64 → Nat} (hH : HeapOK H)
    (h : S2Ty st n Pp Hr Te Re bits s) (hS : S2OK Te bits Hr) (hT : TeH H Te Re bits n) :
    S2DecTy st Pp (Gran Te bits) (s2gRe Te Re) n s :=
  S2DecTy.ofS2Ty h hS (fun r hr => (hT r hr).2) (TeH.hD hH hT)

/-- The active R2 typings supply the decoder witness over reachable tables. -/
theorem S1aR2Core.hvs {Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (hp : Pp ⊆ Pt) (ht : Tb ⊆ Pt) (he : Gran Te bits ⊆ Pt) (hs : S2OK Te bits Hr) :
    ∃ (Pp' Tb' : Set U64) (Lv' : U64 → Nat) (Hr' Te' : Set U64) (Re' bits' : U64 → Nat),
      Pp' ⊆ Pt ∧ Tb' ⊆ Pt ∧ Gran Te' bits' ⊆ Pt ∧ VsTy st (L.ksb s) Pp' Tb' Lv' s ∧
      NoTag3 st Pp' s ∧ HighRoot511 st Pp' s ∧ S2Ty st n Pp' Hr' Te' Re' bits' s ∧
      S2OK Te' bits' Hr' ∧ TeH H Te' Re' bits' n := by
  have hPools : PoolSet st Pp s ⊆ Pt := fun _ hpool => hp hpool.1
  have hHeap : TeH H (S2Rt st (PoolSet st Pp s) Te Re bits s) Re bits n := fun p hp' => h.heap p hp'.1
  refine ⟨PoolSet st Pp s, _, Lv, Hr, _, Re, bits, hPools, VsRt_sub.trans ht,
    (gran_mono S2Rt_sub).trans he, h.stage1.sub, ?_, ?_, h.stage2.sub, S2OK.sub hs S2Rt_sub, hHeap⟩
  · intro p hp' o ho h8 hn h3
    rcases h.stage2.tag p hp' o ho h8 hn with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] at h3 <;> exact (by decide : _ ≠ _) h3
  · intro p hp' o ho h8 hn h2
    rcases h.stage2.tag p hp' o ho h8 hn with ⟨e, -⟩ | ⟨_, hr⟩ | ⟨e, -⟩
    · rw [e] at h2
      exact ((by decide : _ ≠ _) h2).elim
    · exact h.stage2.hi _ hr
    · rw [e] at h2
      exact ((by decide : _ ≠ _) h2).elim

/-- The caller's restart preserves the entire active-pool R2 witness. -/
theorem sched.set_thread_state.restartR2 (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (W : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s' =>
      S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  obtain ⟨Q, R, queues⟩ := D.bxi.1
  have node := queues.nodes _ queues.cur
  have cur : L.curW s ∈ H.tcbs := queues.curT
  have actionBound : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
  have stateVal : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
    rw [stA_eq, field_val (queues.tcbs _ cur) (by simp)]
    simp
  refine WP.spec_mono
    (WP.spec_and (sched.set_thread_state.unmMid I D) (sts_fine s _ sched.TS_RESTART node (queues.tcbs _ cur)))
    fun _ ⟨⟨mid, keep⟩, writes⟩ => ?_
  refine h.keep W.pools W.tables W.granules W.stage2 W.high writes.1 keep
    (fun _ hx => mid.k.capA hx) ?_
  intro x hx p size hu o ho h8
  obtain ⟨z, rfl, hp⟩ := h.lookup.vh.1 x hx p size hu
  have hz : 3 ≤ z := by
    by_contra hlt
    have e : (2 : Nat) ^ z = 4096 ∨ (2 : Nat) ^ z = 8192 := hu.imp And.left And.left
    have hlt' : z < 3 := by omega
    interval_cases z <;> norm_num at e
  obtain ⟨al, _, lo, hi⟩ := heap_word I.del.heap hp hz h8 ho
  have out := queues.omega _ (HeapOK.otherW I.del.heap hp al lo hi).1
  refine writes.mem_eq al ?_
  rintro (state | action)
  · have eq := congrArg UScalar.val state
    rw [stateVal] at eq
    have outside := out.2.1 _ cur
    omega
  · have eq := congrArg UScalar.val action
    rw [nodeAt_val node actionBound] at eq
    have outside := out.2.2 _ queues.cur
    omega

/-- Restarting via the TCB helper also preserves the active-pool R2 witness. -/
theorem tcb.restart_caller.r2 (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (W : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) :
    tcb.restart_caller st s ⦃ s' => S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  unfold tcb.restart_caller
  rw [cur_thread_ok, bind_ok]
  exact sched.set_thread_state.restartR2 h W I D

set_option hygiene false in
local macro "cacheR2Leaf" : tactic => `(tactic| first
  | solve | apply (WP.spec_ok _).2; assumption
  | solve
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
        error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
      first | assumption | (apply (WP.spec_ok _).2; assumption)
  )

local syntax "flushR2" : tactic
macro_rules
  | `(tactic| flushR2) => `(tactic| first
      | cacheR2Leaf
      | (rdOneQ <;> flushR2))

local syntax "eptR2" : tactic
macro_rules
  | `(tactic| eptR2) => `(tactic| first
      | cacheR2Leaf
      | (eptOneQ <;> eptR2))

section cache

variable {Inv : S → Prop} (inv : Inv s)
  (rst : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ Inv ⦄)
  (hA : P0.ArchTotal ar)
include inv rst hA

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem vspace.decode_vspace_flush.r2 (a : A) (lbl len ptr : U64) (m : Bool) (asid buf : U64) :
    vspace.decode_vspace_flush st ar s a lbl len (.Pml4 ptr m asid) buf ⦃ _ s' _ =>
      Inv s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.decode_vspace_flush
  try simp only [lift, bind_ok]
  flushR2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem vspace.decode_page_flush.r2 (a : A) (lbl len : U64) (f : vspace.FrameCap) (buf : U64) :
    vspace.decode_page_flush st ar s a lbl len f buf ⦃ _ s' _ =>
      Inv s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.decode_page_flush ept.flush_frame
  try simp only [lift, bind_ok]
  flushR2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem ept.decode.r2 (a : A) (lbl len : U64) (c : capability.Cap) (slot buf : U64) :
    ept.decode st ar s a lbl len c slot buf extra ⦃ _ s' _ =>
      Inv s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ept.decode
  simp only [lift, bind_ok]
  eptR2

end cache

/-- Root cache, frame cache, Stage-2 cache and the rejected legacy table caps. -/
def DecArmR2Cache (cap : capability.Cap) (lbl : U64) : Prop :=
  (∃ p m a, cap = .Pml4 p m a) ∨ (∃ p l m a v, cap = .Ept p l m a v) ∨
    (∃ p m a v, cap = .PageDirectory p m a v) ∨ (∃ p m a v, cap = .Pdpt p m a v) ∨
    (∃ p z r dev m e a v, cap = .Frame p z r dev m e a v ∧
      (lbl = fl4_abi.label.ARMPageClean_Data ∨ lbl = fl4_abi.label.ARMPageInvalidate_Data ∨
        lbl = fl4_abi.label.ARMPageCleanInvalidate_Data ∨ lbl = fl4_abi.label.ARMPageUnify_Instruction))

/-- Cache invocations keep any state assertion carried through caller restart. -/
theorem syscall.decode_invocation.cacheInvariant
    {Inv : S → Prop} (inv : Inv s)
    (rst : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ Inv ⦄)
    (hA : P0.ArchTotal ar) (a : A) {lbl : U64} (hc : DecArmR2Cache cap lbl)
    (len slot : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      Inv s' ⦄ := by
  rcases hc with ⟨p, m, asid, rfl⟩ | ⟨p, l, m, asid, v, rfl⟩ |
    ⟨p, m, asid, v, rfl⟩ | ⟨p, m, asid, v, rfl⟩ | ⟨p, z, r, dev, m, e, asid, va, rfl, hl⟩
  · unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    unfold vspace.decode
    rw [cur_thread_ok, bind_ok]
    try dsimp only
    iterate 4
      refine spec_ite (fun _ => vspace.decode_vspace_flush.r2 inv rst hA a lbl len p m asid buf)
        (fun _ => ?_)
    simp only [error.illegal, bind_ok]
    exact (WP.spec_ok _).2 inv
  · unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    exact ept.decode.r2 inv rst hA a lbl len _ slot buf
  · unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    unfold vspace.decode
    simp only [cur_thread_ok, bind_ok, error.invalid_cap]
    exact (WP.spec_ok _).2 inv
  · unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    unfold vspace.decode
    simp only [cur_thread_ok, bind_ok, error.invalid_cap]
    exact (WP.spec_ok _).2 inv
  · have hlabel : lbl ≠ fl4_abi.label.ARMPageMap ∧ lbl ≠ fl4_abi.label.ARMPageUnmap := by
      rcases hl with rfl | rfl | rfl | rfl <;> constructor <;> apply lbl_ne_of_val <;>
        simp [fl4_abi.label.ARMPageClean_Data, fl4_abi.label.ARMPageInvalidate_Data,
          fl4_abi.label.ARMPageCleanInvalidate_Data, fl4_abi.label.ARMPageUnify_Instruction,
          fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap]
    unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    unfold vspace.decode
    rw [cur_thread_ok, bind_ok]
    try dsimp only
    unfold vspace.decode_frame
    simp only [vspace.as_frame, bind_ok, cur_thread_ok]
    refine spec_ite (fun h => absurd h hlabel.1) (fun _ => ?_)
    refine spec_ite (fun h => absurd h hlabel.2) (fun _ => ?_)
    rw [vspace.is_cache_label.of hl, bind_ok]
    exact spec_ite (fun _ => vspace.decode_page_flush.r2 inv rst hA a lbl len _ buf)
      (fun h => absurd rfl h)

/-- The cache invocations preserve R2, including every active ASID walk. -/
theorem syscall.decode_invocation.cache_r2
    (inv : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hA : P0.ArchTotal ar) (a : A) {lbl : U64} (hc : DecArmR2Cache cap lbl)
    (len slot : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' ⦄ :=
  syscall.decode_invocation.cacheInvariant inv (sched.set_thread_state.restartR2 inv place I D)
    hA a hc len slot blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
