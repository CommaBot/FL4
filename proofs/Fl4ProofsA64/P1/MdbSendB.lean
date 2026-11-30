/-
P1 (aarch64, gen 124): **IPC part 4 — `send_ipc`'s block branch keeps `SysL ∧ SymL`** (gen-124 ruling item 1): on an
idle or sending endpoint the sender blocks (`BLOCKED_ON_SEND`, its block object / badge / flags, `schedule_tcb`,
`ep_append`), or returns at once when not blocking.

* **`SBW s t e W`**: the words the blocking send writes — QueueBlock's `BlkFoot s t 0` (the sender's block fields
  3328 … 3360, the action word) and QueueCallers' `EpFoot W e` (the endpoint's head / tail-state words, the endpoint
  links of the queue `W`).
* **`send_block.sbw`**: the blocking send writes only `SBW` words (QueueIpcFoot's `send_block.foot` walk, mirrored,
  with the exact set instead of `Foot`).
* **`SBW.frame`**: an `SBW` step writes only the sender's `STATE` among the liveness words (`LvF (tc t 3328)`) and
  keeps every other endpoint's / notification's state word; **`SBW.kw8`**: its `K8` footprint (QueueFoot8's
  `kw_field` / `kw_node` / `EpFoot.kw8`).
* **`SndT.dmdE`**: MdbSendL's `SndT.dmd` with the endpoint / notification states monotone only off the exempt object
  `p` (the endpoint the sender blocks on becomes live).
* Tops: **`endpoint.send_block.sysL`** (a `DMD e` step — the sender live before and after, the endpoint named by an
  `OS` slot —, then MdbDfM's `SysL.dfMDX`; `BlkOK` after by QueueBlock's `send_block`),
  **`endpoint.send_ipc.blockL`** (`send_ipc` on an idle or sending endpoint, as QueueBlock's `send_ipc.block`),
  **`syscall.decode_invocation.ep_blockL`** (the Endpoint arm of `decode_invocation` on an endpoint that is not
  receiving: the restart, then `send_ipc.blockL`; the receiving endpoint is the receive half, owed — `DecArmLD9` /
  `armLD9` land with it). `names_ep`.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbSendD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

/-! ## The written words -/

/-- **The words of the blocking send** (module docstring). -/
def SBW (st : machine.Store S) [L : LawfulStore st] (s : S) (t e : U64) (W : List U64) (b : U64) : Prop :=
  BlkFoot st s t 0#u64 b ∨ EpFoot W e b

set_option maxHeartbeats 4000000 in
/-- **The blocking send writes only `SBW` words** (QueueIpcFoot's `send_block.foot`, mirrored). -/
theorem send_block.sbw {T Ω : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {A : Type _} (s : S)
    (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hc : CanBlock st T Ac s t) (hH : H e = some .ep) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let i ← if can_grant then ok endpoint.FLAG_GRANT else ok 0#u64
      let i1 ← if can_grant_reply then ok endpoint.FLAG_GRANT_REPLY else ok 0#u64
      let i2 ← lift (i ||| i1)
      let i3 ← if do_call then ok endpoint.FLAG_CALL else ok 0#u64
      let f ← lift (i2 ||| i3)
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => ∃ W : List U64, (∀ w ∈ W, w ∈ T) ∧ WritesIn st s s' (SBW st s t e W) ⦄ := by
  have ht := hc.mem
  have hta := h.tcbs t ht
  have hN := h.nodes _ h.cur
  step with obj.Tcb.set_state.spec as ⟨s1, e1⟩
  step with obj.Tcb.set_block_obj.wr as ⟨s2, e2⟩
  step with obj.Tcb.set_block_badge.wr as ⟨s3, e3⟩
  have h1 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s1 Q R := by
    rw [e1]; exact blk_set_state h hc
  have h2 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s2 Q R := by
    rw [e2]; exact inv_wr_fieldX (K := 3336#u64) h1 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  have h3 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s3 Q R := by
    rw [e3]; exact inv_wr_fieldX (K := 3344#u64) h2 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  rw [stA_eq] at e1
  have w3 : WritesIn st s s3 (BlkFoot st s t 0#u64) := by
    rw [e3, e2, e1]
    exact blk_wr_field hta (blk_wr_field hta (blk_wr_field (K := 3328#u64) hta (WritesIn.refl _ _) (by simp))
      (by simp)) (by simp)
  have key : ∀ f : U64, (do
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => ∃ W : List U64, (∀ w ∈ W, w ∈ T) ∧ WritesIn st s s' (SBW st s t e W) ⦄ := by
    intro f
    step with obj.Tcb.set_block_flags.wr as ⟨s4, e4⟩
    have h4 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s4 Q R := by
      rw [e4]; exact inv_wr_fieldX (K := 3352#u64) h3 ht (Or.inr rfl) (by simp) (by simp) (by simp)
    have w4 : WritesIn st s s4 (BlkFoot st s t 0#u64) := by rw [e4]; exact blk_wr_field hta w3 (by simp)
    have v4 : L.mem s4 (stA t) = sched.TS_BLOCKED_ON_SEND := by
      rw [e4, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
        e3, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
        e2, fld_wr_ne' hta (blockA_eq t) (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp), e1, stA_eq]
      exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
    have a4 : L.actionW s4 = L.actionW s := by
      rw [e4, act_wr_field (h3.nodes _ h3.cur) ht hta rfl (by simp) (by simp),
        e3, act_wr_field (h2.nodes _ h2.cur) ht hta rfl (by simp) (by simp),
        e2, act_wr_field (h1.nodes _ h1.cur) ht hta (blockA_eq t) (by simp) (by simp),
        e1, act_wr_field hN ht hta rfl (by simp) (by simp)]
    refine WP.spec_bind (sched.schedule_tcb.blk s4 t h4 (by rw [v4]; exact blocked_not_runnable (Or.inl rfl))) ?_
    rintro s5 ⟨h5, e5, -⟩
    obtain ⟨w5, -, -, -, -, -⟩ := blk_sched h4 ht w4 a4 e5
    obtain ⟨E, EQ, hEW⟩ := h.eps
    have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
    obtain ⟨hE, -, hq⟩ := hEW.1 e heE
    obtain ⟨kf, -, -, ke⟩ := blkfoot_keep h hEW ht (fun h0 => absurd rfl h0) w5
    have hqe : L.epQ s5 e = L.epQ s e := by simp only [LawfulStore.epQ, (ke e heE).1, (ke e heE).2]
    have hq5 : QueueRel (L.mem s5) T .Ep (L.epQ s5 e) (EQ e) :=
      ⟨hq.nodup, hq.mem, by rw [hqe]; exact hq.head, by rw [hqe]; exact hq.last, hq.seg.congr fun y hy =>
        ⟨kf y (hq.mem y hy) (prevOff .Ep) (by simp [prevOff]) (by simp [prevOff]) (fun _ => by simp [prevOff]),
         kf y (hq.mem y hy) (nextOff .Ep) (by simp [nextOff]) (by simp [nextOff]) (fun _ => by simp [nextOff])⟩⟩
    have hn : t ∉ EQ e := fun hm => hc.nb (hEW.2.2.2.1 e heE t hm).2.2
    refine WP.spec_bind (endpoint.ep_append.foot s5 e t obj.EP_SEND (EQ e) h.tcbs hE hq5 ht hn) fun s6 w6 => ?_
    refine (WP.spec_ok _).2 ⟨t :: EQ e, fun w hw => ?_, (w5.trans w6).mono fun b hb => hb⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact hq.mem w hw
  cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;> exact key _

/-! ## The frame of an `SBW` step -/

section frame
variable {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {t e : U64} {W : List U64}

set_option maxHeartbeats 2000000 in
/-- **An `SBW` step writes only the sender's `STATE` among the liveness words and keeps every other endpoint's /
notification's state word** (module docstring). -/
theorem SBW.frame (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) (ht : t ∈ H.tcbs)
    (hW : ∀ w ∈ W, w ∈ H.tcbs) (hH : H e = some .ep) {s' : S} (w : WritesIn st s s' (SBW st s t e W)) :
    LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc t 3328) s s' ∧
      ∀ e', (H e' = some .ep ∨ H e' = some .ntfn) → e' ≠ e → L.mem s' (epTSA e') = L.mem s (epTSA e') := by
  have hT := q.tcbs
  have hN := q.nodes _ q.cur
  have hta := hT t ht
  obtain ⟨E, EQ, hEW⟩ := q.eps
  have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨hP, hon, -⟩ := hEW.1 e heE
  have ha8 : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
  -- an `Ω` word
  have nO : ∀ a ∈ H.omega, ¬ SBW st s t e W a := by
    intro a ha hb
    have ho := q.omega a ha
    rcases hb with (⟨K, hK, e1⟩ | e1 | ⟨h0, -⟩) | (⟨y, hy, e1 | e1⟩ | e1 | e1)
    · exact out_ne_field ho ht hta (by omega) (congrArg UScalar.val e1).symm
    · exact out_ne_node ho q.cur hN ha8 (congrArg UScalar.val e1).symm
    · exact h0 rfl
    · rw [nextA_eq'] at e1
      exact out_ne_field ho (hW y hy) (hT y (hW y hy)) (by simp [nextOff]) (congrArg UScalar.val e1).symm
    · rw [prevA_eq'] at e1
      exact out_ne_field ho (hW y hy) (hT y (hW y hy)) (by simp [prevOff]) (congrArg UScalar.val e1).symm
    · have v := congrArg UScalar.val e1; rw [epHeadA_val] at v
      rcases hEW.2.2.1 e heE a ha with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [epTSA_val hP] at v
      rcases hEW.2.2.1 e heE a ha with g | g <;> omega
  -- a liveness field other than the sender's `STATE`
  have nF : ∀ y ∈ H.tcbs, ∀ K : U64, LvO K.val → ¬ (y = t ∧ K.val = 3328) → ¬ SBW st s t e W (wa y K) := by
    intro y hy K hK hx hb
    have hKl := hK.lt.1
    rcases hb with (⟨K', hK', e1⟩ | e1 | ⟨h0, -⟩) | (⟨w', hw, e1 | e1⟩ | e1 | e1)
    · exact field_ne (hT y hy) hta hKl (by omega) (fun ey eK => hx ⟨ey, by unfold LvO at hK; omega⟩) e1
    · exact node_ne_field hN ha8 hy (hT y hy) hKl e1.symm
    · exact h0 rfl
    · rw [nextA_eq'] at e1
      exact field_ne (hT y hy) (hT w' (hW w' hw)) hKl (by simp [nextOff])
        (fun _ eK => by unfold LvO at hK; simp [nextOff] at eK; omega) e1
    · rw [prevA_eq'] at e1
      exact field_ne (hT y hy) (hT w' (hW w' hw)) hKl (by simp [prevOff])
        (fun _ eK => by unfold LvO at hK; simp [prevOff] at eK; omega) e1
    · have v := congrArg UScalar.val e1; rw [field_val (hT y hy) hKl, epHeadA_val] at v
      rcases hP.disj y hy with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [field_val (hT y hy) hKl, epTSA_val hP] at v
      rcases hP.disj y hy with g | g <;> omega
  -- the idle and debug node words
  have nN : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → (o.val = 8 ∨ o.val = 88) → ¬ SBW st s t e W (L.nodeAt s c o) := by
    intro c hc o ho ho8 hb
    have hNc := q.nodes c hc
    rcases hb with (⟨K', hK', e1⟩ | e1 | ⟨h0, -⟩) | (⟨w', hw, e1 | e1⟩ | e1 | e1)
    · exact node_ne_field hNc ho ht hta (by omega) e1
    · exact node_ne_node hNc hN ho ha8 (fun _ => by rw [act_val]; omega) (congrArg UScalar.val e1)
    · exact h0 rfl
    · rw [nextA_eq'] at e1
      exact node_ne_field hNc ho (hW w' hw) (hT w' (hW w' hw)) (by simp [nextOff]) e1
    · rw [prevA_eq'] at e1
      exact node_ne_field hNc ho (hW w' hw) (hT w' (hW w' hw)) (by simp [prevOff]) e1
    · have v := congrArg UScalar.val e1; rw [nodeAt_val hNc ho, epHeadA_val] at v
      rcases hon.1 c hc with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [nodeAt_val hNc ho, epTSA_val hP] at v
      rcases hon.1 c hc with g | g <;> omega
  refine ⟨⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK hx => w.mem_eq (C.al_t hy hK) (nF y hy K hK hx),
    fun c hc o hO _ => w.mem_eq (C.al_c hc hO) (nO _ (C.scO hc hO.lt.1 hO.lt.2)),
    fun n hn o hO _ => w.mem_eq (C.al_n hn hO) (nO _ (C.ntO hn hO)),
    fun r hr o hO _ => w.mem_eq (C.al_r hr hO) (nO _ (C.rpO hr hO.lt.1 hO.lt.2))⟩, fun e' he' hne => ?_⟩
  · unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact w.mem_eq (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
      (nN _ q.cur _ (by rw [idle8]; omega) (Or.inl idle8))
  · rw [nodeAt_of_ksb w.1]
    exact w.mem_eq (nodeAt_aligned (q.nodes c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
      (nN c hc _ (by rw [debug_val]; omega) (Or.inr debug_val))
  · have he'E : e' ∈ E := (hEW.2.2.2.2.2.2.2.1 e').2 he'
    obtain ⟨hP', hon', -⟩ := hEW.1 e' he'E
    have dj := hEW.2.1 e heE e' he'E (Ne.symm hne)
    refine w.mem_eq (ep_aligned hP').2 fun hb => ?_
    rcases hb with (⟨K', hK', e1⟩ | e1 | ⟨h0, -⟩) | (⟨w', hw, e1 | e1⟩ | e1 | e1)
    · have v := congrArg UScalar.val e1; rw [field_val hta (by omega), epTSA_val hP'] at v
      rcases hP'.disj t ht with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [nodeAt_val hN ha8, epTSA_val hP', act_val] at v
      rcases hon'.1 _ q.cur with g | g <;> omega
    · exact h0 rfl
    · exact (ep_ne_link hP' (Or.inr rfl) (hW w' hw) (hT w' (hW w' hw)) .Ep).1 e1
    · exact (ep_ne_link hP' (Or.inr rfl) (hW w' hw) (hT w' (hW w' hw)) .Ep).2 e1
    · have v := congrArg UScalar.val e1; rw [epTSA_val hP', epHeadA_val] at v; omega
    · have v := congrArg UScalar.val e1; rw [epTSA_val hP', epTSA_val hP] at v; omega

/-- **The `K8` footprint of an `SBW` step.** -/
theorem SBW.kw8 (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (ht : t ∈ H.tcbs)
    (hW : ∀ w ∈ W, w ∈ H.tcbs) (hH : H e = some .ep) {s' : S} (w : WritesIn st s s' (SBW st s t e W)) :
    K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' :=
  K8.Foot.d (K8.Foot.of w fun b hb => by
    rcases hb with (⟨K, hK, rfl⟩ | rfl | ⟨h0, -⟩) | hb
    · exact K8.kw_field ht (by omega) (by omega) (by omega)
    · exact K8.kw_node q.cur (by rw [act_val]; omega) (by rw [act_val]; omega)
    · exact absurd rfl h0
    · exact hb.kw8 hW (show e ∈ EH H from Or.inl hH))

end frame

/-! ## Closing with the exempt endpoint -/

/-- **`SndT.dmd` with the endpoint / notification states monotone off `p` only** (module docstring). -/
theorem SndT.dmdE {Xq : Set U64} {p : U64} {E : U64 → Prop} {s0 s : S} (h : BX Xq, s0) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s0) (T : SndT st H Cs E s0 s) (hE : ∀ q, E q → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s0 q)
    (M1 : ∀ e, H e = some .ep → e ≠ p → L.epState s e ≠ 0#u64 → L.epState s0 e ≠ 0#u64)
    (M2 : ∀ n, H n = some .ntfn → n ≠ p → L.epState s n = 1#u64 → L.epState s0 n = 1#u64) :
    DMD st H Cs p s0 s := by
  have hX := h.2.2.1
  exact ⟨T.w, LvM.ofNzXL (NzX.ofLvK (T.k.mono hE) (fun e he hn => M1 e he fun h => hn (Or.inl h))
      (fun n hn hn' => M2 n hn fun h => hn' (Or.inl h))) Y T.sym
    ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩ h0, T.idle, by rw [T.idle]; exact T.isc, T.vr, T.sym⟩

/-! ## The tops -/

set_option maxHeartbeats 4000000 in
/-- **The blocking send keeps `SysL ∧ SymL`** (module docstring): a `DMD e` step (the sender `t`, live before, is the
only object whose liveness words change besides the endpoint `e`, named by an `OS` slot). -/
theorem endpoint.send_block.sysL {A : Type _} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let i ← if can_grant then ok endpoint.FLAG_GRANT else ok 0#u64
      let i1 ← if can_grant_reply then ok endpoint.FLAG_GRANT_REPLY else ok 0#u64
      let i2 ← lift (i ||| i1)
      let i3 ← if do_call then ok endpoint.FLAG_CALL else ok 0#u64
      let f ← lift (i2 ||| i3)
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have C := LvC.of_blk h
  refine WP.spec_mono (WP.spec_and (send_block.sbw (Ac := Ac) s a t e badge can_grant can_grant_reply do_call q hc hH)
    (send_block s a t e badge can_grant can_grant_reply do_call Q R q hB hX hS hSg hc hH hst0)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨W, hW, w⟩, h1, hB1, hX1, hS1, hSg1⟩ := hh
  obtain ⟨g, kE⟩ := SBW.frame q C hc.mem hW hH w
  have f := SBW.kw8 q hc.mem hW hH w
  have VR' : ValidReplies st H s' := ValidReplies.lv B.vr hX.2.1 g (fun _ _ e => (e : False).elim) (fun _ _ e => e)
    (BorK.of_eq t hc.nrp fun z hz hzt => by
      rw [stA_eq]; exact g.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)
  have T : SndT st H Cs (fun q => q = t) s s' := SndT.ofLv h Y g (fun _ _ hk => ⟨hk.2, hk.1⟩) (fun _ _ e => e)
    (fun _ _ e => e) (fun _ _ e => (e : False).elim) f VR'
  have d : DMD st H Cs e s s' := SndT.dmdE h B.ly.h0 Y T
    (fun q hq => Or.inr (Or.inr (by rw [hq]; exact LiveQ.tcb hc.mem (Or.inl hrun))))
    (fun e' he' hne hs => by unfold LawfulStore.epState at hs ⊢; rwa [kE e' (Or.inl he') hne] at hs)
    (fun n hn hne hs => by unfold LawfulStore.epState at hs ⊢; rwa [kE n (Or.inr hn) hne] at hs)
  obtain ⟨B1, Y1⟩ := SysL.dfMDX P h hSA hp B d
  exact ⟨B1, Y1, ⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩

/-- **`send_ipc` on an idle or sending endpoint keeps `SysL ∧ SymL`** (module docstring; QueueBlock's
`send_ipc.block`). -/
theorem endpoint.send_ipc.blockL {A : Type _} {ar : machine.Arch A} {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : blocking = true → CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ⦄ := by
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · split
    · exact endpoint.send_block.sysL a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp (hc ‹_›)
        hrun
    · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨B, Y, h⟩
  · split
    · split
      · exact endpoint.send_block.sysL a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp
          (hc ‹_›) hrun
      · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨B, Y, h⟩
    · exfalso
      rename_i h1 h2
      rw [ep_idle_val] at h1; rw [ep_send_val'] at h2
      rcases hst0 with e0 | e0 <;> rw [← hv] at e0 <;> contradiction

/-! ## The Endpoint arm, block half -/

/-- An `Endpoint` cap names its endpoint. -/
theorem names_ep {e b : U64} {sd rv g gr : Bool} : NamesA (.Endpoint e b sd rv g gr) e .ep := by
  have hp : physA (.Endpoint e b sd rv g gr) = true := by
    have h := physA_eq (.Endpoint e b sd rv g gr); simp only [objects.cap_is_physical] at h; exact (okinj h).symm
  have ep : ptrA (.Endpoint e b sd rv g gr) = e := by
    have h := ptrA_eq (.Endpoint e b sd rv g gr); simp only [capability.Cap.ptr] at h; exact (okinj h).symm
  refine ⟨⟨hp, rfl, rfl⟩, by rw [ep], ?_, by simp [kindA], by simp [KMatchA, kindA]⟩
  rw [ep]; have := Nat.one_le_two_pow (n := HKind.ep.bits); omega

set_option maxHeartbeats 2000000 in
/-- **The Endpoint arm of `decode_invocation` on an endpoint not receiving keeps `SysL ∧ SymL`** (module
docstring): with the send right the caller's restart (MdbIrqC's `sched.set_thread_state.restartS`) and
`send_ipc.blockL` (the caller can block by QueueInvoke's `CanBlock.restart`, the invoked slot names the endpoint);
otherwise the error leaf. `hst` selects the block half of `send_ipc`: the receiving endpoint (state 2) is the
receive half, owed (`endpoint.send_ipc.recvL`, handoff §128). -/
theorem syscall.decode_invocation.ep_blockL {A : Type _} {ar : machine.Arch A} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {e b : U64} {sd rv g gr : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr))
    (hst : L.epState s e ≠ 2#u64) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ r s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  have hH : H e = some .ep := D.cap.1.1 e b sd rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartS D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨h1, k1, kb1, B1, Y1⟩, -, f1, e1, kt1⟩
    have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
    obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := D.bxi.blk
    have es : L.epState s1 e = L.epState s e := by
      unfold LawfulStore.epState; rw [(f1.epQ q hX.1 hSg.sub (Or.inl hH)).2]
    have hst0 : L.epState s1 e = 0#u64 ∨ L.epState s1 e = 1#u64 := by
      obtain ⟨⟨Q1, R1, q1⟩, -⟩ := h1
      rcases ep_state3 q1 hH with e0 | e0 | e0
      · exact Or.inl e0
      · exact Or.inr e0
      · rw [es] at e0; exact absurd e0 hst
    refine WP.spec_bind (endpoint.send_ipc.blockL a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA B1 Y1
      hH hst0 hp (fun _ => D.cb.restart hT kt1 e1) (by rw [e1]; exact fun h => not_runnable_inactive (h ▸ runnable_restart))) ?_
    rintro ⟨s2, a2⟩ hh
    simp only [WP.uncurry'_pair] at hh
    exact (WP.spec_ok _).2 ⟨hh.1, hh.2.1⟩
  · exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
