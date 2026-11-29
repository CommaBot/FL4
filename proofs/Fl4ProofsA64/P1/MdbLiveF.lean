/-
P1 (aarch64, gen 78): **exact-word frames for the finalisers** (Architect ruling of 2026-11-28 15:59Z, (a)).

* **The liveness words** by object and offset: a TCB's `STATE` / `BOUND_NTFN` / `SC` / `YIELD_TO` / `AFFINITY` /
  `FAULT_IP` (the timer deadline) / `DEBUG_NEXT` / `DEBUG_PREV` (`LvO`), an SC's `TCB` / `REPLY` / `NTFN` /
  `YIELD_FROM` / `REFILL_MAX` (`LvSO`), a notification's `BOUND_TCB` / `SC` (`LvNO`), a reply's `TCB` / `PREV` /
  `NEXT` (`LvRO`) — every word MdbLive's `LiveQ` / `ValidReplies` and MdbLiveD's `SymL` read, plus the affinity word
  (the affinity-free frame of the ruling, local here: no `KW` copy).
* **`LvF T Cs Rp Scs Nt X s s'`**: from `s` to `s'` every liveness word outside the written set `X` (`LvX`, per kind
  an object / offset relation) is kept, and so are the state block base, the idle thread and every core's
  `DEBUG_TCBS` head. `refl` / `trans` (the union of the written sets) / `mono`.
* Atomic steps over the placement record **`LvC`** (from `BlkOK`, kept by writes): a TCB field write (`LvF.wrT`), an
  SC word (`LvF.wrC`), a notification word of `Ω` (`LvF.wrN`), a reply word (`LvF.wrR`), each writing its own
  `(object, offset)` and nothing else of the liveness words; the queue code's `Fr` (`LvF.of_fr`); a footprint that
  keeps every TCB field and every word of `Ω` (`LvF.of_all`, the stall).
* **The SC finaliser** (`objects.rs` `finalise_cap_object`, `SchedContext` arm, final cap), one exact frame per
  sub-step: `smp.remote_tcb_stall.lv`, `schedcontext.unbind_tcb.lv` (the bound thread's `SC` field, the SC's `TCB`
  word; the queue code through `Fr`), `unbind_all_tcbs.lv`, `unbind_ntfn.lv` (the notification's `SC` word, the SC's
  `NTFN` word), `unbind_reply.lv` (the reply's `NEXT` word, the SC's `REPLY` word), `set_consumed.lv` (`CONSUMED`
  and message registers: no liveness word), `cancel_yield_to.lv` / `complete_yield_to.lv` (the yielder's `YIELD_TO`,
  the SC's `YIELD_FROM`), then `REFILL_MAX` / `SPORADIC`. **`fin_sc.lv`**: the record **`ScFinV`** — the frame over
  the written set **`FinScX p s`** (named by the values at the start: the old bound thread, notification, reply and
  yielder), `p`'s `TCB` / `NTFN` / `REPLY` / `YIELD_FROM` / `REFILL_MAX` words null, the old reply's `NEXT` and the
  old yielder's `YIELD_TO` null (`YieldS` names the yielder's SC as `p`).
* From the exact words: **`ScFinV.yld`** (`YieldS` again), **`ScFinV.vr`** (`ValidReplies`), **`ScFinV.dead`**
  (`¬ LiveQ p`), `DbgS.fr` / `DbgS.lv` (`DbgS` over kept links, affinity words and heads: the affinity-free part).
  Top **`fin_sc.live`**: the final SC cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the SC
  dead (the cap slots through `K8.fin_sc.blk`'s footprint, `OSKeep.of_kw7`, with `ScApart`).
* The notification finaliser's unbinding steps: **`schedcontext.maybe_unbind_ntfn.lv`**,
  **`notification.unbind_maybe_notification.lv`** (exact frames, the `SC` / `BOUND_TCB` words null). Its
  `cancel_all_signals` loop is left for gen 79 (handoff §82).

Named premises: none. Case facts: none new (`ScApart` is QueueSlotTyEp's placement fact, carried by MdbSysZ's tops).
No existing statement changed.

(gen 80) **`BorK.of_lv`** (a frame writing no `STATE` word keeps the threads blocked on reply); `ScFinV.vr` over
MdbLive's strengthened `ValidReplies` (proof only).

(gen 84) **`schedcontext.unbind_tcb.lvv`**: `unbind_tcb.lv`'s frame and the bound thread's `SC` field null;
`unbind_tcb.lv` is now its corollary (proof only).

(gen 82) `ScFinV.vr` over MdbLive's full `ValidReplies` (stack symmetry and rank): its statement gains `hp : p ∈ H.scs`
(S1 at `p` names the unbound head); `fin_sc.live` passes it.

(gen 85) `LvC.sgC` / `LvC.sgN` (every SC / notification liveness word is a word of `Sg`) factored out of
`LvF.of_fr` (proof only).

(gen 101) **`LvF.idleSc`**: the idle thread's `SC` word across an `LvF` step that does not write it (for MdbLive's
`A64Layout.idleScIn`, through `A64Layout.of_ub`).

(gen 105) **`ScRV`** (the frame, `p`'s `REPLY` word and the unbound reply's `NEXT` null: the part of `ScFinV` the reply
stacks read) and **`ScRV.vr`** (`ScFinV.vr`'s proof, moved; `ScFinV.vr` its instance, statement unchanged), for
MdbDfM's SchedContext Unbind.
-/
import Fl4ProofsA64.P1.MdbLiveS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## The liveness words -/

/-- The TCB liveness offsets (module docstring). -/
def LvO (k : Nat) : Prop :=
  k = 3328 ∨ k = 3368 ∨ k = 3464 ∨ k = 3472 ∨ k = 3520 ∨ k = 3528 ∨ k = 3576 ∨ k = 3584
/-- The SC liveness offsets. -/
def LvSO (k : Nat) : Prop := k = 24 ∨ k = 32 ∨ k = 40 ∨ k = 56 ∨ k = 72
/-- The notification liveness offsets. -/
def LvNO (k : Nat) : Prop := k = 24 ∨ k = 32
/-- The reply liveness offsets. -/
def LvRO (k : Nat) : Prop := k = 0 ∨ k = 8 ∨ k = 16

theorem LvO.lt {k : Nat} (h : LvO k) : k < 4096 ∧ k % 8 = 0 := by unfold LvO at h; omega
theorem LvSO.lt {k : Nat} (h : LvSO k) : k < 128 ∧ k % 8 = 0 := by unfold LvSO at h; omega
theorem LvNO.lt {k : Nat} (h : LvNO k) : k < 64 ∧ k % 8 = 0 := by unfold LvNO at h; omega
theorem LvRO.lt {k : Nat} (h : LvRO k) : k < 32 ∧ k % 8 = 0 := by unfold LvRO at h; omega

/-- **A written set**, per kind an object / offset relation. -/
structure LvX where
  t : U64 → Nat → Prop
  c : U64 → Nat → Prop
  n : U64 → Nat → Prop
  r : U64 → Nat → Prop

/-- Nothing written. -/
def LvX.none : LvX := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩
/-- The union. -/
def LvX.u (X Y : LvX) : LvX :=
  ⟨fun a k => X.t a k ∨ Y.t a k, fun a k => X.c a k ∨ Y.c a k, fun a k => X.n a k ∨ Y.n a k,
    fun a k => X.r a k ∨ Y.r a k⟩
/-- One TCB field. -/
def LvX.tc (b : U64) (j : Nat) : LvX := { LvX.none with t := fun a k => a = b ∧ k = j }
/-- One SC word. -/
def LvX.sc (b : U64) (j : Nat) : LvX := { LvX.none with c := fun a k => a = b ∧ k = j }
/-- One notification word. -/
def LvX.nt (b : U64) (j : Nat) : LvX := { LvX.none with n := fun a k => a = b ∧ k = j }
/-- One reply word. -/
def LvX.rp (b : U64) (j : Nat) : LvX := { LvX.none with r := fun a k => a = b ∧ k = j }
/-- Inclusion. -/
def LvX.le (X Y : LvX) : Prop :=
  (∀ a k, X.t a k → Y.t a k) ∧ (∀ a k, X.c a k → Y.c a k) ∧ (∀ a k, X.n a k → Y.n a k) ∧ ∀ a k, X.r a k → Y.r a k

/-- **The exact-word frame** (module docstring). -/
structure LvF (st : machine.Store S) [L : LawfulStore st] (T Cs Rp Scs Nt : Set U64) (X : LvX) (s s' : S) :
    Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  idle : L.idleW s' = L.idleW s
  hd : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)
  t : ∀ y ∈ T, ∀ K : U64, LvO K.val → ¬ X.t y K.val → L.mem s' (wa y K) = L.mem s (wa y K)
  c : ∀ c ∈ Scs, ∀ o : U64, LvSO o.val → ¬ X.c c o.val → L.mem s' (wa c o) = L.mem s (wa c o)
  n : ∀ n ∈ Nt, ∀ o : U64, LvNO o.val → ¬ X.n n o.val → L.mem s' (wa n o) = L.mem s (wa n o)
  r : ∀ r ∈ Rp, ∀ o : U64, LvRO o.val → ¬ X.r r o.val → L.mem s' (wa r o) = L.mem s (wa r o)

section fr
variable {X Y : LvX}

theorem LvF.refl (X : LvX) (s : S) : LvF st T Cs Rp Scs Nt X s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩

theorem LvF.trans {s1 s2 s3 : S} (f : LvF st T Cs Rp Scs Nt X s1 s2) (g : LvF st T Cs Rp Scs Nt Y s2 s3) :
    LvF st T Cs Rp Scs Nt (X.u Y) s1 s3 :=
  ⟨g.ksb.trans f.ksb, g.cpu.trans f.cpu, g.idle.trans f.idle, fun c hc => (g.hd c hc).trans (f.hd c hc),
    fun y hy K hK hx => (g.t y hy K hK fun h => hx (Or.inr h)).trans (f.t y hy K hK fun h => hx (Or.inl h)),
    fun y hy K hK hx => (g.c y hy K hK fun h => hx (Or.inr h)).trans (f.c y hy K hK fun h => hx (Or.inl h)),
    fun y hy K hK hx => (g.n y hy K hK fun h => hx (Or.inr h)).trans (f.n y hy K hK fun h => hx (Or.inl h)),
    fun y hy K hK hx => (g.r y hy K hK fun h => hx (Or.inr h)).trans (f.r y hy K hK fun h => hx (Or.inl h))⟩

/-- (gen 101) **The idle thread's `SC` word across an `LvF` step** (the idle thread in `T`, its `SC` word off
`X`). -/
theorem LvF.idleSc {s s' : S} (f : LvF st T Cs Rp Scs Nt X s s') (hi : L.idleW s ∈ T)
    (hx : ¬ X.t (L.idleW s) 3464) : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s)) := by
  rw [f.idle]; exact f.t _ hi 3464#u64 (by unfold LvO; simp) (by simpa using hx)

theorem LvF.mono {s s' : S} (f : LvF st T Cs Rp Scs Nt X s s') (h : X.le Y) : LvF st T Cs Rp Scs Nt Y s s' :=
  ⟨f.ksb, f.cpu, f.idle, f.hd, fun y hy K hK hx => f.t y hy K hK fun e => hx (h.1 _ _ e),
    fun y hy K hK hx => f.c y hy K hK fun e => hx (h.2.1 _ _ e),
    fun y hy K hK hx => f.n y hy K hK fun e => hx (h.2.2.1 _ _ e),
    fun y hy K hK hx => f.r y hy K hK fun e => hx (h.2.2.2 _ _ e)⟩

theorem LvF.none_le (X : LvX) : LvX.none.le X :=
  ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩

end fr

/-! ## The placement record -/

/-- What the atomic frames read: the placements of the TCBs, nodes, SCs, replies and notifications. -/
structure LvC (st : machine.Store S) [L : LawfulStore st] (T Cs Ω Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (s : S) : Prop where
  tcb : TcbPlaced T
  nodes : ∀ c ∈ Cs, NodePlaced st T s c
  cur : L.cpu s ∈ Cs
  obj : ObjsOK st Ω Sg Rp Scs Nt Z s
  sub : ∀ b ∈ Sg, b ∈ Ω
  om : ∀ b ∈ Ω, OutsideObjs st T Cs s b

/-- (gen 120) `LvC.of_blk` from a `BlkOKX` state (the queue exclusion is not read). -/
theorem LvC.of_blkX {Xq : Set U64} {s : S} (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s) : LvC st T Cs Ω Sg Rp Scs Nt Z s :=
  ⟨h.1.choose_spec.choose_spec.tcbs, h.1.choose_spec.choose_spec.nodes, h.1.choose_spec.choose_spec.cur,
    h.2.2.1.1, h.2.2.2.2.sub, h.1.choose_spec.choose_spec.omega⟩

theorem LvC.of_blk {s : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) : LvC st T Cs Ω Sg Rp Scs Nt Z s :=
  LvC.of_blkX h

theorem LvC.of_ksb {s s' : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (hk : L.ksb s' = L.ksb s)
    (hc : L.cpu s' = L.cpu s) : LvC st T Cs Ω Sg Rp Scs Nt Z s' :=
  ⟨C.tcb, fun c h => (C.nodes c h).ksb hk, hc ▸ C.cur, C.obj.ksb, C.sub, fun b h => (C.om b h).ksb hk⟩

theorem LvC.wr {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (a v : U64) :
    LvC st T Cs Ω Sg Rp Scs Nt Z (L.wr s a v) :=
  C.of_ksb (L.ksb_wr _ _ _) (L.cpu_wr _ _ _)

section addr
variable {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

theorem LvC.scv {c o : U64} (hc : c ∈ Scs) (ho : o.val < 128) :
    (wa c o).val = c.val + o.val ∧ 128 ≤ 2 ^ Z c ∧ c.val % 8 = 0 := by
  obtain ⟨hP, hz⟩ := C.obj.sc c hc
  exact ⟨sc_word_val hP hz ho, (sc_lo hP hz).2.1, (sc_lo hP hz).1⟩

theorem LvC.ntv {n o : U64} (hn : n ∈ Nt) (ho : o.val < 64) : (wa n o).val = n.val + o.val ∧ n.val % 64 = 0 := by
  have hp := C.obj.ntP n hn
  refine ⟨?_, hp.1⟩
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

theorem LvC.rpv {r o : U64} (hr : r ∈ Rp) (ho : o.val < 32) : (wa r o).val = r.val + o.val ∧ r.val % 32 = 0 :=
  ⟨rp_val (C.obj.rp r hr) ho, (C.obj.rp r hr).1⟩

theorem LvC.scO {c o : U64} (hc : c ∈ Scs) (ho : o.val < 128) (h8 : o.val % 8 = 0) : wa c o ∈ Ω := by
  obtain ⟨hv, h128, hc8⟩ := C.scv hc ho
  exact C.obj.scW c hc _ (by unfold Aligned; rw [hv]; omega) ⟨by rw [hv]; omega, by rw [hv]; omega⟩

theorem LvC.ntO {n o : U64} (hn : n ∈ Nt) (ho : LvNO o.val) : wa n o ∈ Ω := by
  rcases ho with e | e
  · have : o = layout.ntfn.BOUND_TCB := UScalar.eq_of_val_eq (by rw [e]; simp [layout.ntfn.BOUND_TCB])
    subst this; exact C.sub _ (C.obj.ntB n hn).2
  · have : o = layout.ntfn.SC := UScalar.eq_of_val_eq (by rw [e]; simp [layout.ntfn.SC])
    subst this; exact C.sub _ (C.obj.ntW n hn)

theorem LvC.rpO {r o : U64} (hr : r ∈ Rp) (ho : o.val < 32) (h8 : o.val % 8 = 0) : wa r o ∈ Ω :=
  C.sub _ (C.obj.rword hr ho h8)

theorem LvC.al_t {y K : U64} (hy : y ∈ T) (hK : LvO K.val) : Aligned (wa y K) :=
  field_aligned (C.tcb y hy) hK.lt.1 hK.lt.2
theorem LvC.al_c {c o : U64} (hc : c ∈ Scs) (ho : LvSO o.val) : Aligned (wa c o) :=
  (C.om _ (C.scO hc ho.lt.1 ho.lt.2)).1
theorem LvC.al_n {n o : U64} (hn : n ∈ Nt) (ho : LvNO o.val) : Aligned (wa n o) := (C.om _ (C.ntO hn ho)).1
theorem LvC.al_r {r o : U64} (hr : r ∈ Rp) (ho : LvRO o.val) : Aligned (wa r o) :=
  (C.om _ (C.rpO hr ho.lt.1 ho.lt.2)).1

end addr

/-! ## Atomic steps -/

section atom
variable {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

/-- **A write of a word of `Ω`** that is none of the SC / notification / reply liveness words outside `X`. -/
theorem LvF.wrO {a v : U64} {X : LvX} (ha : a ∈ Ω) (hX : ∀ y K, X.t y K → False)
    (hc : ∀ c ∈ Scs, ∀ o : U64, LvSO o.val → ¬ X.c c o.val → (wa c o).val ≠ a.val)
    (hn : ∀ n ∈ Nt, ∀ o : U64, LvNO o.val → ¬ X.n n o.val → (wa n o).val ≠ a.val)
    (hr : ∀ r ∈ Rp, ∀ o : U64, LvRO o.val → ¬ X.r r o.val → (wa r o).val ≠ a.val) :
    LvF st T Cs Rp Scs Nt X s (L.wr s a v) := by
  have ho := C.om a ha
  have hN := C.nodes _ C.cur
  refine ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, (ani_out hN C.cur ho).2.1, fun c hc' => ?_, fun y hy K hK _ => ?_,
    fun c hc' o hO hx => L.mem_wr_ne ho.1 (C.al_c hc' hO) (hc c hc' o hO hx).symm,
    fun c hc' o hO hx => L.mem_wr_ne ho.1 (C.al_n hc' hO) (hn c hc' o hO hx).symm,
    fun c hc' o hO hx => L.mem_wr_ne ho.1 (C.al_r hc' hO) (hr c hc' o hO hx).symm⟩
  · rw [nodeAt_of_ksb (L.ksb_wr _ _ _)]
    exact L.mem_wr_ne ho.1 (nodeAt_aligned (C.nodes c hc') (by rw [debug_val]; omega) (by rw [debug_val]))
      (out_ne_node ho hc' (C.nodes c hc') (by rw [debug_val]; omega)).symm
  · exact L.mem_wr_ne ho.1 (C.al_t hy hK) (out_ne_field ho hy (C.tcb y hy) hK.lt.1).symm

/-- **A TCB field write** writes that field only. -/
theorem LvF.wrT {t0 K0 v : U64} (ht0 : t0 ∈ T) (hK : K0.val < 4096) (h8 : K0.val % 8 = 0)
    {j : Nat} (hj : K0.val = j) :
    LvF st T Cs Rp Scs Nt (LvX.tc t0 j) s (L.wr s (wa t0 K0) v) := by
  have hT := C.tcb
  have ha := field_aligned (hT t0 ht0) hK h8
  have hN := C.nodes _ C.cur
  have fo : ∀ b ∈ Ω, b ≠ wa t0 K0 := fun b hb e =>
    out_ne_field (C.om b hb) ht0 (hT t0 ht0) hK (congrArg UScalar.val e).symm
  refine ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, (ani_field hT hN ht0 hK h8).2.1, fun c hc => ?_, fun y hy K hK' hx => ?_,
    fun c hc o hO _ => L.mem_wr_ne ha (C.al_c hc hO)
      (fun e => fo _ (C.scO hc hO.lt.1 hO.lt.2) (UScalar.eq_of_val_eq e).symm),
    fun c hc o hO _ => L.mem_wr_ne ha (C.al_n hc hO) (fun e => fo _ (C.ntO hc hO) (UScalar.eq_of_val_eq e).symm),
    fun c hc o hO _ => L.mem_wr_ne ha (C.al_r hc hO)
      (fun e => fo _ (C.rpO hc hO.lt.1 hO.lt.2) (UScalar.eq_of_val_eq e).symm)⟩
  · rw [nodeAt_of_ksb (L.ksb_wr _ _ _)]
    exact L.mem_wr_ne ha (nodeAt_aligned (C.nodes c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
      fun e => node_ne_field (C.nodes c hc) (by rw [debug_val]; omega) ht0 (hT t0 ht0) hK (UScalar.eq_of_val_eq e).symm
  · exact L.mem_wr_ne ha (C.al_t hy hK')
      fun e => field_ne (hT t0 ht0) (hT y hy) hK hK'.lt.1 (fun e' ek => hx ⟨e'.symm, by rw [← ek]; exact hj⟩)
        (UScalar.eq_of_val_eq e)

/-- **An SC word write** writes that word only. -/
theorem LvF.wrC {c0 o0 v : U64} (hc0 : c0 ∈ Scs) (ho : o0.val < 128) (h8 : o0.val % 8 = 0)
    {j : Nat} (hj : o0.val = j) :
    LvF st T Cs Rp Scs Nt (LvX.sc c0 j) s (L.wr s (wa c0 o0) v) := by
  obtain ⟨hv, h128, -⟩ := C.scv hc0 ho
  refine LvF.wrO C (C.scO hc0 ho h8) (fun _ _ h => h) (fun c hc o hO hx => ?_) (fun n hn o hO _ => ?_)
    (fun r hr o hO _ => ?_)
  · obtain ⟨hv', h128', -⟩ := C.scv hc hO.lt.1
    rw [hv, hv']
    by_cases e : c = c0
    · subst e; exact fun h => hx ⟨rfl, by omega⟩
    · have := C.obj.scDisj c hc c0 hc0 e; have := hO.lt; omega
  · obtain ⟨hv', -⟩ := C.ntv hn hO.lt.1
    rw [hv, hv']; have := C.obj.ntOSc n hn c0 hc0; have := hO.lt; omega
  · obtain ⟨hv', -⟩ := C.rpv hr hO.lt.1
    rw [hv, hv']; have := C.obj.rpSc r hr c0 hc0; have := hO.lt; omega

/-- **A notification word write** (a word of `Ω`) writes that word only. -/
theorem LvF.wrN {n0 o0 v : U64} (hn0 : n0 ∈ Nt) (ho : o0.val < 64) (hm : wa n0 o0 ∈ Ω)
    {j : Nat} (hj : o0.val = j) :
    LvF st T Cs Rp Scs Nt (LvX.nt n0 j) s (L.wr s (wa n0 o0) v) := by
  obtain ⟨hv, h64⟩ := C.ntv hn0 ho
  refine LvF.wrO C hm (fun _ _ h => h) (fun c hc o hO _ => ?_) (fun n hn o hO hx => ?_) (fun r hr o hO _ => ?_)
  · obtain ⟨hv', h128', -⟩ := C.scv hc hO.lt.1
    rw [hv, hv']; have := C.obj.ntOSc n0 hn0 c hc; have := hO.lt; omega
  · obtain ⟨hv', h64'⟩ := C.ntv hn hO.lt.1
    rw [hv, hv']
    by_cases e : n = n0
    · subst e; exact fun h => hx ⟨rfl, by omega⟩
    · have : n.val ≠ n0.val := fun h => e (UScalar.eq_of_val_eq h)
      have := hO.lt; omega
  · obtain ⟨hv', -⟩ := C.rpv hr hO.lt.1
    rw [hv, hv']; have := C.obj.ntORp n0 hn0 r hr; have := hO.lt; omega

/-- **A reply word write** writes that word only. -/
theorem LvF.wrR {r0 o0 v : U64} (hr0 : r0 ∈ Rp) (ho : o0.val < 32) (h8 : o0.val % 8 = 0)
    {j : Nat} (hj : o0.val = j) :
    LvF st T Cs Rp Scs Nt (LvX.rp r0 j) s (L.wr s (wa r0 o0) v) := by
  obtain ⟨hv, h32⟩ := C.rpv hr0 ho
  refine LvF.wrO C (C.rpO hr0 ho h8) (fun _ _ h => h) (fun c hc o hO _ => ?_) (fun n hn o hO _ => ?_)
    (fun r hr o hO hx => ?_)
  · obtain ⟨hv', h128', -⟩ := C.scv hc hO.lt.1
    rw [hv, hv']; have := C.obj.rpSc r0 hr0 c hc; have := hO.lt; omega
  · obtain ⟨hv', -⟩ := C.ntv hn hO.lt.1
    rw [hv, hv']; have := C.obj.ntORp n hn r0 hr0; have := hO.lt; omega
  · obtain ⟨hv', h32'⟩ := C.rpv hr hO.lt.1
    rw [hv, hv']
    by_cases e : r = r0
    · subst e; exact fun h => hx ⟨rfl, by omega⟩
    · have : r.val ≠ r0.val := fun h => e (UScalar.eq_of_val_eq h)
      have := hO.lt; omega

/-- (gen 85) Every SC liveness word is a word of `Sg` (factored out of `LvF.of_fr`). -/
theorem LvC.sgC : ∀ c ∈ Scs, ∀ o : U64, LvSO o.val → wa c o ∈ Sg := by
  intro c hc o hO
  rcases hO with e | e | e | e | e
  · have : o = layout.sc.TCB := UScalar.eq_of_val_eq (by rw [e]; simp [layout.sc.TCB])
    subst this; exact (C.obj.fixW c hc).1
  · have : o = layout.sc.REPLY := UScalar.eq_of_val_eq (by rw [e]; simp [layout.sc.REPLY])
    subst this; exact C.obj.repW c hc
  · have : o = layout.sc.NTFN := UScalar.eq_of_val_eq (by rw [e]; simp [layout.sc.NTFN])
    subst this; exact C.obj.snW c hc
  · have : o = layout.sc.YIELD_FROM := UScalar.eq_of_val_eq (by rw [e]; simp [layout.sc.YIELD_FROM])
    subst this; exact C.obj.syW c hc
  · have : o = layout.sc.REFILL_MAX := UScalar.eq_of_val_eq (by rw [e]; simp [layout.sc.REFILL_MAX])
    subst this; exact C.obj.mxW c hc

/-- (gen 85) Every notification liveness word is a word of `Sg`. -/
theorem LvC.sgN : ∀ n ∈ Nt, ∀ o : U64, LvNO o.val → wa n o ∈ Sg := by
  intro n hn o hO
  rcases hO with e | e
  · have : o = layout.ntfn.BOUND_TCB := UScalar.eq_of_val_eq (by rw [e]; simp [layout.ntfn.BOUND_TCB])
    subst this; exact (C.obj.ntB n hn).2
  · have : o = layout.ntfn.SC := UScalar.eq_of_val_eq (by rw [e]; simp [layout.ntfn.SC])
    subst this; exact C.obj.ntW n hn

/-- **The queue code's frame** `Fr` writes no liveness word. -/
theorem LvF.of_fr {s' : S} (f : Fr st T Sg s s') : LvF st T Cs Rp Scs Nt LvX.none s s' := by
  have sgC := C.sgC
  have sgN := C.sgN
  refine ⟨f.ksb, f.cpu, f.idle, fun c hc => ?_, fun y hy K hK _ => ?_,
    fun c hc o hO _ => f.sig _ (sgC c hc o hO), fun n hn o hO _ => f.sig _ (sgN n hn o hO),
    fun r hr o hO _ => f.sig _ (C.obj.rword hr hO.lt.1 hO.lt.2)⟩
  · rw [nodeAt_of_ksb f.ksb]
    have := f.tnd c (C.nodes c hc) layout.node.DEBUG_TCBS (Or.inl debug_val)
    exact this
  · have e : K = 3328#u64 ∨ K = 3368#u64 ∨ K = 3464#u64 ∨ K = 3472#u64 ∨ K = 3520#u64 ∨ K = 3528#u64 ∨
        K = 3576#u64 ∨ K = 3584#u64 := by
      rcases hK with e | e | e | e | e | e | e | e <;> [left; (right; left); (right; right; left);
        (right; right; right; left); (right; right; right; right; left); (right; right; right; right; right; left);
        (right; right; right; right; right; right; left); (right; right; right; right; right; right; right)] <;>
        exact UScalar.eq_of_val_eq (by rw [e]; rfl)
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← stA_eq]; exact f.st y hy
    · exact f.bnd y hy
    · exact f.sc y hy
    · exact f.yld y hy
    · exact f.aff y hy
    · exact f.tmr y hy _ (by simp) (by simp) (by simp)
    · exact f.tmr y hy _ (by simp) (by simp) (by simp)
    · exact f.tmr y hy _ (by simp) (by simp) (by simp)

/-- **A step keeping every TCB field and every word of `Ω`** (the stall), with its heads kept. -/
theorem LvF.of_all {s' : S} (hk : L.ksb s' = L.ksb s) (hcp : L.cpu s' = L.cpu s)
    (hi : L.idleW s' = L.idleW s)
    (hh : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))
    (ht : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa y K) = L.mem s (wa y K))
    (hΩ : ∀ a ∈ Ω, L.mem s' a = L.mem s a) : LvF st T Cs Rp Scs Nt LvX.none s s' :=
  ⟨hk, hcp, hi, hh, fun y hy K hK _ => ht y hy K hK.lt.1 hK.lt.2,
    fun c hc o hO _ => hΩ _ (C.scO hc hO.lt.1 hO.lt.2), fun n hn o hO _ => hΩ _ (C.ntO hn hO),
    fun r hr o hO _ => hΩ _ (C.rpO hr hO.lt.1 hO.lt.2)⟩

end atom

/-! ## Frame helpers -/

/-- Inclusions of written sets by unfolding (the relations are disjunctions of equalities). -/
local macro "lvx_le" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a k hk <;>
    simp only [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none] at hk ⊢ <;> tauto))

theorem LvC.of_lv {s s' : S} {X : LvX} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (f : LvF st T Cs Rp Scs Nt X s s') :
    LvC st T Cs Ω Sg Rp Scs Nt Z s' :=
  C.of_ksb f.ksb f.cpu

theorem LvF.trans0 {s1 s2 s3 : S} (f : LvF st T Cs Rp Scs Nt LvX.none s1 s2)
    (g : LvF st T Cs Rp Scs Nt LvX.none s2 s3) : LvF st T Cs Rp Scs Nt LvX.none s1 s3 :=
  (f.trans g).mono ⟨fun _ _ h => Or.elim h False.elim False.elim, fun _ _ h => Or.elim h False.elim False.elim,
    fun _ _ h => Or.elim h False.elim False.elim, fun _ _ h => Or.elim h False.elim False.elim⟩

/-- A written set off the liveness offsets writes no liveness word. -/
theorem LvF.junk {s s' : S} {X : LvX} (f : LvF st T Cs Rp Scs Nt X s s')
    (ht : ∀ y k, X.t y k → ¬ LvO k) (hc : ∀ y k, X.c y k → ¬ LvSO k) (hn : ∀ y k, X.n y k → ¬ LvNO k)
    (hr : ∀ y k, X.r y k → ¬ LvRO k) : LvF st T Cs Rp Scs Nt LvX.none s s' :=
  ⟨f.ksb, f.cpu, f.idle, f.hd, fun y hy K hK _ => f.t y hy K hK fun h => ht _ _ h hK,
    fun y hy K hK _ => f.c y hy K hK fun h => hc _ _ h hK, fun y hy K hK _ => f.n y hy K hK fun h => hn _ _ h hK,
    fun y hy K hK _ => f.r y hy K hK fun h => hr _ _ h hK⟩

/-- A `Foot` footprint (no endpoints) keeps every core's `DEBUG_TCBS` head. -/
theorem LvC.foot_hd {s s' : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (f : Foot st T Cs Sg Scs Z ∅ s s') :
    ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) := by
  intro c hc
  have hN := C.nodes c hc
  have ho : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
  have hal := nodeAt_aligned hN ho (by rw [debug_val])
  rw [nodeAt_of_ksb f.1]
  refine f.mem_eq hal fun hk => ?_
  rcases hk with ⟨y, hy, K, -, hK, -, -, e⟩ | ⟨c', hc', o, ho', h88, e⟩ | hm | ⟨c', hc', hin⟩ | ⟨e', he', -⟩
  · exact node_ne_field hN ho hy (C.tcb y hy) hK e
  · exact node_ne_node hN (C.nodes c' hc') ho ho' (fun _ h => h88 (h.symm.trans debug_val)) (congrArg UScalar.val e)
  · exact out_ne_node (C.om _ (C.sub _ hm)) hc hN ho rfl
  · exact out_ne_node (C.om _ (C.obj.scW c' hc' _ hal hin)) hc hN ho rfl
  · exact absurd he' (Set.notMem_empty _)

/-! ## The SC finaliser's steps -/

section scfin
variable {A : Type _} {ar : machine.Arch A}

theorem smp.remote_tcb_stall.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (t : U64)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    smp.remote_tcb_stall st ar s a t ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (Fl4ProofsA64.P1.smp.remote_tcb_stall.blk hA s a t h)
    (smp.remote_tcb_stall.all hA s a t h0 hB hX hS hSg)) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨⟨h1, f1, -, -, ei⟩, ⟨-, -, -, -, -, -, -, -, -, kT, kΩ⟩⟩ := hr
  exact ⟨h1, LvF.of_all C f1.1 f1.2.1 ei (C.foot_hd f1) kT kΩ⟩

/-- (gen 84) **`unbind_tcb sc`, exactly**: the frame of `unbind_tcb.lv` and the bound thread's `SC` field null. -/
theorem schedcontext.unbind_tcb.lvv (s : S) (sc : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hsc : sc ∈ Scs) :
    schedcontext.unbind_tcb st s sc ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.tc (L.mem s (scTcbA sc)) 3464).u (LvX.sc sc 24)) s s' ∧
      (L.mem s (scTcbA sc) ≠ 0#u64 → L.mem s' (scA (L.mem s (scTcbA sc))) = 0#u64) ⦄ := by
  have C := LvC.of_blk h
  unfold schedcontext.unbind_tcb
  step with obj.Sc.tcb.spec as ⟨t, et⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun h0 => absurd (by rw [← et]; simpa [eb] using hb) h0⟩
  rename_i hb
  have ht0 : t ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  have htT : t ∈ T := by rw [et]; exact h.2.2.1.2.2.yt.1 sc hsc (by rw [← et]; exact ht0)
  step with sched.cur_thread.spec as ⟨t1, et1⟩
  step with tcb_eq.blk as ⟨b1, eb1⟩
  obtain ⟨⟨Q, R, h0⟩, hB, -, -, hSg⟩ := h
  refine WP.spec_bind (Pₘ := fun s1 => (∃ Q1 R1, SchedQueuesInv st T Cs Ω H s1 Q1 R1) ∧ BoundInv st T Ac s1 ∧
      SgOK st Ω Sg s1 ∧ Fr st T Sg s s1) ?_ ?_
  · split
    · refine WP.spec_mono (sched.reschedule_required.schX (Sg := Sg) s Q R h0 hB hSg) ?_
      rintro s1 ⟨q1, hB1, f1, -⟩
      exact ⟨q1, hB1, hSg.fr f1, f1⟩
    · exact (WP.spec_ok _).2 ⟨⟨Q, R, h0⟩, hB, hSg, Fr.refl _ _⟩
  rintro s1 ⟨⟨Q1, R1, h1⟩, hB1, hSg1, f1⟩
  refine WP.spec_bind (sched.dequeue.sch (Sg := Sg) s1 t Q1 R1 h1 hB1 hSg1 htT) ?_
  rintro s2 ⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, -, -⟩
  refine WP.spec_bind (sched.release_remove.sch (Sg := Sg) s2 t Q2 R2 h2 hB2 (hSg1.fr f2) htT) ?_
  rintro s3 ⟨⟨-, -, f3⟩, -, -, -⟩
  have f13 := (f1.trans f2).trans f3
  have C3 := C.of_ksb f13.ksb f13.cpu
  refine WP.spec_bind (obj.Tcb.set_sc.wr s3 t 0#u64) fun s4 e4 => ?_
  subst e4
  refine WP.spec_mono (obj.Sc.set_tcb.wr _ sc 0#u64) fun s5 e5 => ?_
  subst e5
  have g4 := LvF.wrT C3 (v := 0#u64) htT (K0 := 3464#u64) (by simp) (by simp) (j := 3464) (by simp)
  have g5 := LvF.wrC (C3.wr (scA t) 0#u64) (v := 0#u64) hsc (o0 := layout.sc.TCB) (by simp [layout.sc.TCB])
    (by simp [layout.sc.TCB]) (j := 24) (by simp [layout.sc.TCB])
  have v4 : L.mem (L.wr s3 (scA t) 0#u64) (scA t) = 0#u64 := L.mem_wr_same (scA_aligned (C3.tcb t htT))
  have v5 : L.mem (L.wr (L.wr s3 (scA t) 0#u64) (scTcbA sc) 0#u64) (scA t) = 0#u64 :=
    (g5.t t htT 3464#u64 (by unfold LvO; simp) False.elim).trans v4
  subst et
  exact ⟨(((LvF.of_fr C f13).trans g4).trans g5).mono (by lvx_le), fun _ => v5⟩

/-- **`unbind_tcb sc`** writes the bound thread's `SC` field and the SC's `TCB` word only. -/
theorem schedcontext.unbind_tcb.lv (s : S) (sc : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hsc : sc ∈ Scs) :
    schedcontext.unbind_tcb st s sc ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.tc (L.mem s (scTcbA sc)) 3464).u (LvX.sc sc 24)) s s' ⦄ :=
  WP.spec_mono (schedcontext.unbind_tcb.lvv s sc h hsc) fun _ h' => h'.1

/-- **`unbind_all_tcbs`**: the stall and `unbind_tcb`. -/
theorem schedcontext.unbind_all_tcbs.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hp : p ∈ Scs) :
    schedcontext.unbind_all_tcbs st ar s a p ⦃ s' _ =>
      LvF st T Cs Rp Scs Nt ((LvX.tc (L.mem s (scTcbA p)) 3464).u (LvX.sc p 24)) s s' ⦄ := by
  unfold schedcontext.unbind_all_tcbs
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  split
  · refine WP.spec_bind (smp.remote_tcb_stall.lv hA s a i h) ?_
    rintro ⟨s1, a1⟩ hh
    simp only [WP.uncurry'_pair] at hh
    try simp only [WP.uncurry'_pair]
    obtain ⟨h1, g1⟩ := hh
    refine WP.spec_bind (schedcontext.unbind_tcb.lv s1 p h1 hp) fun s2 g2 => ?_
    have e : L.mem s1 (scTcbA p) = L.mem s (scTcbA p) :=
      g1.c p hp layout.sc.TCB (Or.inl (by simp [layout.sc.TCB])) False.elim
    rw [e] at g2
    exact (WP.spec_ok _).2 ((g1.trans g2).mono (by lvx_le))
  · exact (WP.spec_ok _).2 (LvF.refl _ _)

/-- **`unbind_ntfn c`** writes the notification's `SC` word and the SC's `NTFN` word only. -/
theorem schedcontext.unbind_ntfn.lv (s : S) (c : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hc : c ≠ 0#u64 → c ∈ Scs) :
    schedcontext.unbind_ntfn st s c ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.nt (L.mem s (scNtfnA c)) 32).u (LvX.sc c 40)) s s' ∧
      (c ≠ 0#u64 → L.mem s (scNtfnA c) ≠ 0#u64 → L.mem s' (ntfnScA (L.mem s (scNtfnA c))) = 0#u64) ⦄ := by
  have C := LvC.of_blk h
  unfold schedcontext.unbind_ntfn
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun h0 _ => absurd (by simpa [eb] using hb) h0⟩
  rename_i hb
  have hcS : c ∈ Scs := hc (fun e => hb (by rw [eb, e]; rfl))
  step with obj.Sc.ntfn.val as ⟨j, ej⟩
  split
  · rename_i hj
    have hjN : j ∈ Nt := by rw [ej]; exact h.2.2.1.2.2.scn c hcS (by rw [← ej]; simpa using hj)
    refine WP.spec_bind (obj.Ntfn.set_sc.wr s j 0#u64) fun s1 e1 => ?_
    subst e1
    refine WP.spec_mono (obj.Sc.set_ntfn.wr _ c 0#u64) fun s2 e2 => ?_
    subst e2
    have g1 := LvF.wrN C (v := 0#u64) hjN (o0 := layout.ntfn.SC) (by simp [layout.ntfn.SC])
      (C.ntO hjN (Or.inr (by simp [layout.ntfn.SC]))) (j := 32) (by simp [layout.ntfn.SC])
    have g2 := LvF.wrC (C.wr (ntfnScA j) 0#u64) (v := 0#u64) hcS (o0 := layout.sc.NTFN) (by simp [layout.sc.NTFN])
      (by simp [layout.sc.NTFN]) (j := 40) (by simp [layout.sc.NTFN])
    have oS : LvNO layout.ntfn.SC.val := Or.inr (by simp [layout.ntfn.SC])
    have v2 : L.mem (L.wr (L.wr s (ntfnScA j) 0#u64) (scNtfnA c) 0#u64) (ntfnScA j) = 0#u64 :=
      (g2.n j hjN _ oS False.elim).trans (L.mem_wr_same (C.al_n hjN oS))
    subst ej
    exact ⟨(g1.trans g2).mono (by lvx_le), fun _ _ => v2⟩
  · rename_i hj
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun _ h0 => absurd (by rw [← ej]; apply UScalar.eq_of_val_eq; simpa using hj) h0⟩

/-- **`unbind_reply c`** writes the reply's `NEXT` word (null) and the SC's `REPLY` word only. -/
theorem schedcontext.unbind_reply.lv (s : S) (c : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hc : c ≠ 0#u64 → c ∈ Scs) :
    schedcontext.unbind_reply st s c ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.rp (L.mem s (scReplyA c)) 16).u (LvX.sc c 32)) s s' ∧
      (c ≠ 0#u64 → L.mem s (scReplyA c) ≠ 0#u64 → L.mem s' (rNextA (L.mem s (scReplyA c))) = 0#u64) ⦄ := by
  have C := LvC.of_blk h
  unfold schedcontext.unbind_reply
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun h0 _ => absurd (by simpa [eb] using hb) h0⟩
  rename_i hb
  have hcS : c ∈ Scs := hc (fun e => hb (by rw [eb, e]; rfl))
  refine WP.spec_bind (obj.Sc.reply.val s c) fun i ei => ?_
  split
  · rename_i hi
    have hiR : i ∈ Rp := by rw [ei]; exact h.2.2.1.2.1.screp c hcS (by rw [← ei]; simpa using hi)
    refine WP.spec_bind (obj.Reply.set_next.val0 s i 0#u64) fun s1 e1 => ?_
    rw [zero_link] at e1
    subst e1
    refine WP.spec_mono (obj.Sc.set_reply.spec _ c 0#u64) fun s2 e2 => ?_
    subst e2
    have hN : LvRO layout.reply.NEXT.val := Or.inr (Or.inr (by simp [layout.reply.NEXT]))
    have g1 := LvF.wrR C (v := 0#u64) hiR (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT])
      (by simp [layout.reply.NEXT]) (j := 16) (by simp [layout.reply.NEXT])
    have g2 := LvF.wrC (C.wr (rNextA i) 0#u64) (v := 0#u64) hcS (o0 := layout.sc.REPLY) (by simp [layout.sc.REPLY])
      (by simp [layout.sc.REPLY]) (j := 32) (by simp [layout.sc.REPLY])
    have v2 : L.mem (L.wr (L.wr s (rNextA i) 0#u64) (scReplyA c) 0#u64) (rNextA i) = 0#u64 :=
      (g2.r i hiR _ hN False.elim).trans (L.mem_wr_same (C.al_r hiR hN))
    subst ei
    exact ⟨(g1.trans g2).mono (by lvx_le), fun _ _ => v2⟩
  · rename_i hi
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun _ h0 => absurd (by rw [← ei]; apply UScalar.eq_of_val_eq; simpa using hi) h0⟩

theorem schedcontext.update_consumed.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (c : U64)
    (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (hc : c ∈ Scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => LvF st T Cs Rp Scs Nt LvX.none s r.2 ⦄ := by
  have g : ∀ v, LvF st T Cs Rp Scs Nt LvX.none s (L.wr s (wa c layout.sc.CONSUMED) v) := fun v =>
    (LvF.wrC C (v := v) hc (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED]) (j := 8)
      (by simp [layout.sc.CONSUMED])).junk (fun _ _ h => False.elim h)
      (fun _ _ h hO => by obtain ⟨-, e⟩ := h; unfold LvSO at hO; omega) (fun _ _ h => False.elim h)
      (fun _ _ h => False.elim h)
  unfold schedcontext.update_consumed
  step with obj.Sc.consumed.spec as ⟨x, _hx⟩
  split
  · step as ⟨y, hy⟩
    refine WP.spec_bind (obj.Sc.set_consumed.spec' s c y) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (hA.ticks_to_us a _) fun i _ => ?_
    exact (WP.spec_ok _).2 (g _)
  · refine WP.spec_bind (obj.Sc.set_consumed.spec' s c 0#u64) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (hA.ticks_to_us a _) fun i _ => ?_
    exact (WP.spec_ok _).2 (g _)

theorem regW_lv {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) {t r v : U64} (ht : t ∈ T) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.wrK s t r v (C.tcb t ht) hr) fun s' ⟨K, hK, e⟩ => by
    subst e
    exact (LvF.wrT C (v := v) ht (K0 := K) (by omega) (by omega) rfl).junk
      (fun _ _ h hO => by obtain ⟨-, e⟩ := h; unfold LvO at hO; omega) (fun _ _ h => False.elim h)
      (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)

/-- **`set_consumed`** writes no liveness word (the `CONSUMED` word and message registers). -/
theorem schedcontext.set_consumed.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (c t : U64) (wm : Bool)
    (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (hc : c ∈ Scs) (ht : t ∈ T) :
    schedcontext.set_consumed st ar s a c t wm ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  unfold schedcontext.set_consumed
  refine WP.spec_bind (schedcontext.update_consumed.lv hA s a c C hc) ?_
  rintro ⟨x, s1⟩ r1
  simp only at r1
  try simp only [WP.uncurry'_pair]
  have C1 := C.of_lv r1
  split
  · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s1 true t L.total) fun buf _ => ?_
    refine WP.spec_bind (regW_lv C1 ht (r := layout.reg.BADGE) (by simp [layout.reg.BADGE, layout.reg.X0]))
      fun s2 r2 => ?_
    have C2 := C1.of_lv r2
    unfold msg.set_mr
    simp only [show (0#u64 < msg.N_MSG_REGISTERS) = True from by simp [msg.N_MSG_REGISTERS], if_true]
    simp only [msg.msg_register, if_true, Aeneas.Std.bind_ok]
    refine WP.spec_bind (Pₘ := fun r : U64 × S => LvF st T Cs Rp Scs Nt LvX.none s r.2) ?_ ?_
    · refine WP.spec_bind (regW_lv C2 ht (r := layout.reg.X2) (by simp [layout.reg.X2])) fun s3 r3 => ?_
      simp only [lift, Aeneas.Std.bind_ok, WP.spec_ok]; exact (r1.trans0 r2).trans0 r3
    rintro ⟨len, s3⟩ r3
    simp only at r3
    try simp only [WP.uncurry'_pair]
    unfold msginfo.MessageInfo.new msg.set_msg_info
    simp only [Aeneas.Std.bind_ok]
    refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
    exact WP.spec_mono (regW_lv (C.of_lv r3) ht (r := layout.reg.MSG_INFO)
      (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s4 r4 => r3.trans0 r4
  · exact (WP.spec_ok _).2 r1

/-- **`cancel_yield_to t`** writes the SC's `YIELD_FROM` word and `t`'s `YIELD_TO` field only, both null. -/
theorem schedcontext.cancel_yield_to.lv (s : S) (t : U64) (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (ht : t ∈ T)
    (hy : L.mem s (yieldA t) ≠ 0#u64 → L.mem s (yieldA t) ∈ Scs) :
    schedcontext.cancel_yield_to st s t ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.sc (L.mem s (yieldA t)) 56).u (LvX.tc t 3472)) s s' ∧
      L.mem s' (yieldA t) = 0#u64 ∧
      (L.mem s (yieldA t) ≠ 0#u64 → L.mem s' (scYieldFromA (L.mem s (yieldA t))) = 0#u64) ⦄ := by
  have hYT : LvO (3472#u64).val := by unfold LvO; simp
  have hYS : LvSO layout.sc.YIELD_FROM.val := by unfold LvSO; simp [layout.sc.YIELD_FROM]
  unfold schedcontext.cancel_yield_to
  step with obj.Tcb.is_null.spec as ⟨b, b_post⟩
  split
  · rename_i hb
    exfalso
    have e : t = 0#u64 := by simpa [b_post] using hb
    exact (C.tcb t ht).ne0 (by rw [e]; rfl)
  step with obj.Tcb.yield_to.spec as ⟨yt, yt_post⟩
  split
  · rename_i _ hy0
    have hy0' : yt ≠ 0#u64 := by simpa using hy0
    have hyS : yt ∈ Scs := by rw [yt_post]; exact hy (by rw [← yt_post]; exact hy0')
    step with obj.Sc.set_yield_from.spec as ⟨s5, s5_post⟩
    subst s5_post
    refine WP.spec_mono (obj.Tcb.set_yield_to.spec _ t 0#u64) fun s6 e => ?_
    subst e
    have g1 := LvF.wrC C (v := 0#u64) hyS (o0 := layout.sc.YIELD_FROM) (by simp [layout.sc.YIELD_FROM])
      (by simp [layout.sc.YIELD_FROM]) (j := 56) (by simp [layout.sc.YIELD_FROM])
    have C1 := C.wr (scYieldFromA yt) 0#u64
    have g2 := LvF.wrT C1 (v := 0#u64) ht (K0 := 3472#u64) (by simp) (by simp) (j := 3472) (by simp)
    have v1 : L.mem (L.wr (L.wr s (scYieldFromA yt) 0#u64) (yieldA t) 0#u64) (scYieldFromA yt) = 0#u64 :=
      (g2.c yt hyS _ hYS False.elim).trans (L.mem_wr_same (C.al_c hyS hYS))
    have v2 : L.mem (L.wr (L.wr s (scYieldFromA yt) 0#u64) (yieldA t) 0#u64) (yieldA t) = 0#u64 :=
      L.mem_wr_same (C1.al_t (K := 3472#u64) ht hYT)
    subst yt_post
    exact ⟨(g1.trans g2).mono (by lvx_le), v2, fun _ => v1⟩
  · rename_i _ hy0
    have e : yt = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hy0
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, by rw [← yt_post]; exact e, fun h0 => absurd (by rw [← yt_post]; exact e) h0⟩

/-- **`complete_yield_to y`**: `set_consumed` and `cancel_yield_to`. -/
theorem schedcontext.complete_yield_to.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (y : U64)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hy : y ≠ 0#u64 → y ∈ T) :
    schedcontext.complete_yield_to st ar s a y ⦃ s' _ =>
      LvF st T Cs Rp Scs Nt ((LvX.sc (L.mem s (yieldA y)) 56).u (LvX.tc y 3472)) s s' ∧
      (y ≠ 0#u64 → L.mem s' (yieldA y) = 0#u64) ∧
      (y ≠ 0#u64 → L.mem s (yieldA y) ≠ 0#u64 → L.mem s' (scYieldFromA (L.mem s (yieldA y))) = 0#u64) ⦄ := by
  have C := LvC.of_blk h
  unfold schedcontext.complete_yield_to
  step with obj.Tcb.is_null.spec as ⟨b, b_post⟩
  split
  · rename_i hb
    have e : y = 0#u64 := by simpa [b_post] using hb
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun h0 => absurd e h0, fun h0 => absurd e h0⟩
  rename_i hb
  have hyT : y ∈ T := hy (fun e => hb (by rw [b_post, e]; rfl))
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  split
  · rename_i hi
    have hi0 : i ≠ 0#u64 := by simpa using hi
    have hiS : i ∈ Scs := by rw [ei]; exact h.2.2.1.2.2.yt.2.1 y hyT (by rw [← ei]; exact hi0)
    refine WP.spec_bind (WP.spec_and (schedcontext.set_consumed.blk hA s a i y true h hiS hyT)
      (schedcontext.set_consumed.lv hA s a i y true C hiS hyT)) fun s1 hh => ?_
    obtain ⟨⟨h1, -⟩, g1⟩ := hh
    have e1 : L.mem s1 (yieldA y) = i := by
      rw [ei]; exact g1.t y hyT 3472#u64 (by unfold LvO; simp) False.elim
    refine WP.spec_bind (schedcontext.cancel_yield_to.lv s1 y (LvC.of_blk h1) hyT
      (fun h0 => h1.2.2.1.2.2.yt.2.1 y hyT h0)) fun s2 hh2 => ?_
    obtain ⟨g2, v2, w2⟩ := hh2
    rw [e1] at g2 w2
    subst ei
    exact (WP.spec_ok _).2 ⟨(g1.trans g2).mono (by lvx_le), fun _ => v2, fun _ _ => w2 hi0⟩
  · rename_i hi
    have e : i = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hi
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, fun _ => by rw [← ei]; exact e, fun _ h0 => absurd (by rw [← ei]; exact e) h0⟩

end scfin

/-! ## The notification finaliser's unbinding steps -/

section ntfin
variable {A : Type _} {ar : machine.Arch A}

/-- **`maybe_unbind_ntfn n`** (`schedcontext.rs:93–98`): the notification's `SC` word and its SC's `NTFN` word only;
the notification's `SC` word ends null. -/
theorem schedcontext.maybe_unbind_ntfn.lv (s : S) (n : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hn : n ∈ Nt) :
    schedcontext.maybe_unbind_ntfn st s n ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.nt n 32).u (LvX.sc (L.mem s (ntfnScA n)) 40)) s s' ∧
      L.mem s' (ntfnScA n) = 0#u64 ⦄ := by
  unfold schedcontext.maybe_unbind_ntfn
  step with obj.Ntfn.sc.val as ⟨i, ei⟩
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb
    have e : i = 0#u64 := by simpa [eb] using hb
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, by rw [← ei]; exact e⟩
  · rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨hiS, hin⟩ := h.2.2.1.2.2.nsc n hn (by rw [← ei]; exact hi0)
    rw [← ei] at hiS hin
    refine WP.spec_mono (schedcontext.unbind_ntfn.lv s i h fun _ => hiS) fun s' ⟨g, v⟩ => ?_
    rw [hin] at g v
    subst ei
    exact ⟨g, v hi0 (h.2.2.1.1.nt0 n hn)⟩

/-- **`unbind_maybe_notification n`** (`notification.rs:227–234`): the notification's `BOUND_TCB` word and its
thread's `BOUND_NTFN` field only; the `BOUND_TCB` word ends null. -/
theorem notification.unbind_maybe_notification.lv (s : S) (n : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hn : n ∈ Nt) :
    notification.unbind_maybe_notification st s n ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.nt n 24).u (LvX.tc (L.mem s (ntfnBtA n)) 3368)) s s' ∧
      L.mem s' (ntfnBtA n) = 0#u64 ⦄ := by
  have C := LvC.of_blk h
  have oB : LvNO layout.ntfn.BOUND_TCB.val := Or.inl (by simp [layout.ntfn.BOUND_TCB])
  unfold notification.unbind_maybe_notification
  refine WP.spec_bind (obj.Ntfn.bound_tcb.val s n) fun i ei => ?_
  refine WP.spec_bind (obj.Tcb.is_null.spec i) fun b eb => ?_
  subst eb
  split
  · rename_i hb
    have e : i = 0#u64 := by simpa using hb
    exact (WP.spec_ok _).2 ⟨LvF.refl _ _, by rw [← ei]; exact e⟩
  · rename_i hb
    have hiT : i ∈ T := by
      rcases (show Tz T i by rw [ei]; exact h.2.2.1.2.2.ntb n hn) with e | e
      · exact absurd (by simp [e]) hb
      · exact e
    refine WP.spec_bind (obj.Ntfn.set_bound_tcb.wr s n 0#u64) fun s1 e1 => ?_
    subst e1
    refine WP.spec_mono (obj.Tcb.set_bound_ntfn.wr _ i 0#u64) fun s2 e2 => ?_
    subst e2
    have g1 := LvF.wrN C (v := 0#u64) hn (o0 := layout.ntfn.BOUND_TCB) (by simp [layout.ntfn.BOUND_TCB])
      (C.ntO hn oB) (j := 24) (by simp [layout.ntfn.BOUND_TCB])
    have C1 := C.wr (ntfnBtA n) 0#u64
    have g2 := LvF.wrT C1 (v := 0#u64) hiT (K0 := 3368#u64) (by simp) (by simp) (j := 3368) (by simp)
    have v2 : L.mem (L.wr (L.wr s (ntfnBtA n) 0#u64) (boundA i) 0#u64) (ntfnBtA n) = 0#u64 :=
      (g2.n n hn _ oB False.elim).trans (L.mem_wr_same (C.al_n hn oB))
    subst ei
    exact ⟨(g1.trans g2).mono (by lvx_le), v2⟩

end ntfin

/-! ## The SC finaliser -/

/-- **The SC finaliser's written set**, over the values at its start (module docstring). -/
def FinScX (st : machine.Store S) [L : LawfulStore st] (p : U64) (s : S) : LvX :=
  (((((((LvX.tc (L.mem s (scTcbA p)) 3464).u (LvX.sc p 24)).u ((LvX.nt (L.mem s (scNtfnA p)) 32).u (LvX.sc p 40))).u
    ((LvX.rp (L.mem s (scReplyA p)) 16).u (LvX.sc p 32))).u
    ((LvX.sc p 56).u (LvX.tc (L.mem s (scYieldFromA p)) 3472))).u (LvX.sc p 72)).u (LvX.sc p 64))

/-- **The SC finaliser's exact words**: the frame, `p`'s liveness words null, the unbound reply's `NEXT` and the
yielder's `YIELD_TO` null. -/
structure ScFinV (st : machine.Store S) [L : LawfulStore st] (T Cs Rp Scs Nt : Set U64) (p : U64) (s s' : S) :
    Prop where
  f : LvF st T Cs Rp Scs Nt (FinScX st p s) s s'
  tcb : L.mem s' (scTcbA p) = 0#u64
  ntfn : L.mem s' (scNtfnA p) = 0#u64
  reply : L.mem s' (scReplyA p) = 0#u64
  yf : L.mem s' (scYieldFromA p) = 0#u64
  rmax : L.mem s' (maxA p) = 0#u64
  rnext : L.mem s (scReplyA p) ≠ 0#u64 → L.mem s' (rNextA (L.mem s (scReplyA p))) = 0#u64
  yto : L.mem s (scYieldFromA p) ≠ 0#u64 → L.mem s' (yieldA (L.mem s (scYieldFromA p))) = 0#u64

/-- A liveness word off a written set (unfolding; the remaining disequalities from the context). -/
local macro "lvx_nm" : tactic =>
  `(tactic| (simp [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none, FinScX, layout.sc.TCB, layout.sc.NTFN,
    layout.sc.REPLY, layout.sc.YIELD_FROM, layout.sc.REFILL_MAX, layout.reply.NEXT, layout.reply.TCB,
    layout.reply.PREV, layout.ntfn.SC, layout.ntfn.BOUND_TCB]; try first | tauto |
      (intro hh; exact absurd (UScalar.eq_of_val_eq hh) ‹_›)))

section scfin2
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **The final SC cap's finalisation, exactly** (`objects.rs` `finalise_cap_object`, `SchedContext` arm):
`unbind_all_tcbs`, `unbind_ntfn`, `unbind_reply`, `complete_yield_to` of the yielder, `REFILL_MAX` and `SPORADIC`
cleared. -/
theorem fin_sc.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (p x : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hp : p ∈ Scs) (hp0 : p ≠ 0#u64)
    (hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p))
    (hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p)) (Y : YieldS st T Scs s) :
    objects.finalise_cap_object st ar s a (.SchedContext p x) true ⦃ r => ScFinV st T Cs Rp Scs Nt p s r.2.1 ⦄ := by
  have hYT := h.2.2.1.2.2.yt
  have oT : LvSO layout.sc.TCB.val := by unfold LvSO; simp [layout.sc.TCB]
  have oN : LvSO layout.sc.NTFN.val := by unfold LvSO; simp [layout.sc.NTFN]
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have oY : LvSO layout.sc.YIELD_FROM.val := by unfold LvSO; simp [layout.sc.YIELD_FROM]
  have oM : LvSO layout.sc.REFILL_MAX.val := by unfold LvSO; simp [layout.sc.REFILL_MAX]
  have oX : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oZ : LvO (3472#u64).val := by unfold LvO; simp
  unfold objects.finalise_cap_object
  dsimp only
  split
  swap
  · rename_i hf; exact absurd rfl hf
  refine WP.spec_bind (WP.spec_and (schedcontext.unbind_all_tcbs.blk hA s a p h hp hp0 hna hidle)
    (schedcontext.unbind_all_tcbs.lv hA s a p h hp)) ?_
  rintro ⟨s1, a1⟩ hh1
  simp only [WP.uncurry'_pair] at hh1
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨h1, -, -, -, t1, -⟩, g1⟩ := hh1
  refine WP.spec_bind (WP.spec_and (schedcontext.unbind_ntfn.blk s1 p h1 fun _ => hp)
    (schedcontext.unbind_ntfn.lv s1 p h1 fun _ => hp)) fun s2 hh2 => ?_
  obtain ⟨⟨h2, -, -, -, n2⟩, g2, -⟩ := hh2
  refine WP.spec_bind (WP.spec_and (schedcontext.unbind_reply.blk s2 p p h2 (fun _ => hp) hp)
    (schedcontext.unbind_reply.lv s2 p h2 (fun _ => hp))) fun s3 hh3 => ?_
  obtain ⟨⟨h3, -, -, r3⟩, g3, w3⟩ := hh3
  have e1n : L.mem s1 (scNtfnA p) = L.mem s (scNtfnA p) := g1.c p hp _ oN (by lvx_nm)
  have e2r : L.mem s2 (scReplyA p) = L.mem s (scReplyA p) :=
    (g2.c p hp _ oR (by lvx_nm)).trans (g1.c p hp _ oR (by lvx_nm))
  rw [e1n] at g2
  rw [e2r] at g3 w3
  have G3 := (g1.trans g2).trans g3
  refine WP.spec_bind (obj.Sc.yield_from.val s3 p) fun yf eyf => ?_
  have eyf' : yf = L.mem s (scYieldFromA p) := eyf.trans (G3.c p hp _ oY (by lvx_nm))
  subst eyf'
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧
      LvF st T Cs Rp Scs Nt ((LvX.sc p 56).u (LvX.tc (L.mem s (scYieldFromA p)) 3472)) s3 r.1 ∧
      L.mem r.1 (scYieldFromA p) = 0#u64 ∧
      (L.mem s (scYieldFromA p) ≠ 0#u64 → L.mem r.1 (yieldA (L.mem s (scYieldFromA p))) = 0#u64)) ?_ ?_
  · split
    · rename_i hb
      have e0 : L.mem s (scYieldFromA p) = 0#u64 := by simpa [eb] using hb
      exact (WP.spec_ok _).2 ⟨h3, LvF.refl _ _, (G3.c p hp _ oY (by lvx_nm)).trans e0, fun h0 => absurd e0 h0⟩
    · rename_i hb
      have hy0 : L.mem s (scYieldFromA p) ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      have hyT : L.mem s (scYieldFromA p) ∈ T := hYT.2.2 p hp hy0
      have ey : L.mem s3 (yieldA (L.mem s (scYieldFromA p))) = p :=
        (G3.t _ hyT 3472#u64 oZ (by lvx_nm)).trans (Y.fy p hp hy0)
      refine WP.spec_mono (WP.spec_and (schedcontext.complete_yield_to.blk hA s3 a1 _ h3 (fun _ => hyT))
        (schedcontext.complete_yield_to.lv hA s3 a1 _ h3 (fun _ => hyT))) ?_
      rintro ⟨s4, a4⟩ hh4
      simp only [WP.uncurry'_pair] at hh4 ⊢
      obtain ⟨⟨h4, -⟩, g4, v4, w4⟩ := hh4
      rw [ey] at g4 w4
      exact ⟨h4, g4, w4 hy0 hp0, fun _ => v4 hy0⟩
  rintro ⟨s4, a2⟩ hh5
  simp only at hh5
  try simp only [WP.uncurry'_pair]
  obtain ⟨h4, g4, y4, v4⟩ := hh5
  have C4 := LvC.of_blk h4
  refine WP.spec_bind (obj.Sc.set_refill_max.spec s4 p 0#u64) fun s5 e5 => ?_
  subst e5
  refine WP.spec_bind (obj.Sc.set_sporadic.wr _ p 0#u64) fun s6 e6 => ?_
  subst e6
  have g5 := LvF.wrC C4 (v := 0#u64) hp (o0 := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
    (by simp [layout.sc.REFILL_MAX]) (j := 72) (by simp [layout.sc.REFILL_MAX])
  have g6 := LvF.wrC (C4.wr (maxA p) 0#u64) (v := 0#u64) hp (o0 := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
    (by simp [layout.sc.SPORADIC]) (j := 64) (by simp [layout.sc.SPORADIC])
  have G := g5.trans g6
  refine (WP.spec_ok _).2 ⟨((G3.trans g4).trans G).mono (by simp only [FinScX]; lvx_le), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((g2.trans g3).trans g4).trans G).c p hp _ oT (by lvx_nm)).trans t1
  · exact (((g3.trans g4).trans G).c p hp _ oN (by lvx_nm)).trans (n2 hp0)
  · exact ((g4.trans G).c p hp _ oR (by lvx_nm)).trans (r3 hp0)
  · exact (G.c p hp _ oY (by lvx_nm)).trans y4
  · exact (g6.c p hp _ oM (by lvx_nm)).trans (L.mem_wr_same (C4.al_c hp oM))
  · intro h0
    exact ((g4.trans G).r _ (h.2.2.1.2.1.screp p hp h0) _ oX (by lvx_nm)).trans (w3 hp0 h0)
  · intro h0
    exact (G.t _ (hYT.2.2 p hp h0) 3472#u64 oZ (by lvx_nm)).trans (v4 h0)

end scfin2

/-! ## From the exact words to the invariants -/

/-- **`DbgS` over kept debug links, affinity words and heads.** -/
theorem DbgS.fr {s s' : S} (D : DbgS st T Cs s) (hz : DbgTz st T Cs s)
    (fn : ∀ y ∈ T, L.mem s' (dnA y) = L.mem s (dnA y)) (fp : ∀ y ∈ T, L.mem s' (dpA y) = L.mem s (dpA y))
    (fa : ∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y))
    (fh : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)) :
    DbgS st T Cs s' := by
  refine ⟨fun y hy h0 => ?_, fun y hy h0 => ?_, fun c hc h0 => ?_, fun y hy h0 => ?_⟩
  · rw [fn y hy] at h0 ⊢; rw [fp _ ((hz.dn y hy).ne0 h0)]; exact D.dn y hy h0
  · rw [fp y hy] at h0 ⊢; rw [fn _ ((hz.dp y hy).ne0 h0)]; exact D.dp y hy h0
  · rw [fh c hc] at h0 ⊢
    have hm := (hz.dh c hc).ne0 h0
    rw [fp _ hm, fa _ hm]; exact D.hd c hc h0
  · rw [fn y hy] at h0 ⊢; rw [fa _ ((hz.dn y hy).ne0 h0), fa y hy]; exact D.aff y hy h0

/-- `DbgS` along a frame whose written TCB fields are off the debug links and the affinity word. -/
theorem DbgS.lv {s s' : S} {X : LvX} (D : DbgS st T Cs s) (hz : DbgTz st T Cs s)
    (f : LvF st T Cs Rp Scs Nt X s s') (hX : ∀ y k, X.t y k → k ≠ 3576 ∧ k ≠ 3584 ∧ k ≠ 3520) :
    DbgS st T Cs s' :=
  D.fr hz (fun y hy => f.t y hy 3576#u64 (by unfold LvO; simp) fun h => (hX _ _ h).1 rfl)
    (fun y hy => f.t y hy 3584#u64 (by unfold LvO; simp) fun h => (hX _ _ h).2.1 rfl)
    (fun y hy => f.t y hy 3520#u64 (by unfold LvO; simp) fun h => (hX _ _ h).2.2 rfl) f.hd

section post
variable {p : U64} {s s' : S}

/-- **After the SC finaliser the yield links are symmetric again.** -/
theorem ScFinV.yld (V : ScFinV st T Cs Rp Scs Nt p s s') (Y : YieldS st T Scs s) (hy : YT st T Scs s)
    (hp : p ∈ Scs) (hT0 : ∀ t ∈ T, t ≠ 0#u64) : YieldS st T Scs s' := by
  have oY : LvSO layout.sc.YIELD_FROM.val := by unfold LvSO; simp [layout.sc.YIELD_FROM]
  have oZ : LvO (3472#u64).val := by unfold LvO; simp
  refine ⟨fun c hc h0 => ?_, fun t ht h0 => ?_⟩
  · by_cases ecp : c = p
    · subst ecp; exact absurd V.yf h0
    have ec : L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c) := V.f.c c hc _ oY (by lvx_nm)
    rw [ec] at h0 ⊢
    have hyT := hy.2.2 c hc h0
    by_cases eyf : L.mem s (scYieldFromA c) = L.mem s (scYieldFromA p)
    · exfalso
      have a1 := Y.fy c hc h0
      have a2 := Y.fy p hp (by rw [← eyf]; exact h0)
      rw [eyf] at a1
      exact ecp (a1.symm.trans a2)
    have et : L.mem s' (yieldA (L.mem s (scYieldFromA c))) = L.mem s (yieldA (L.mem s (scYieldFromA c))) :=
      V.f.t _ hyT 3472#u64 oZ (by lvx_nm)
    rw [et]; exact Y.fy c hc h0
  · by_cases ety : t = L.mem s (scYieldFromA p)
    · exfalso
      have h1 : L.mem s (scYieldFromA p) ≠ 0#u64 := by rw [← ety]; exact hT0 t ht
      have := V.yto h1
      rw [← ety] at this
      exact h0 this
    have et : L.mem s' (yieldA t) = L.mem s (yieldA t) := V.f.t t ht 3472#u64 oZ (by lvx_nm)
    rw [et] at h0 ⊢
    have hcS := hy.2.1 t ht h0
    by_cases ecp : L.mem s (yieldA t) = p
    · exfalso
      have := Y.yf t ht h0
      rw [ecp] at this
      exact ety this.symm
    exact (V.f.c _ hcS _ oY (by lvx_nm)).trans (Y.yf t ht h0)

/-- (gen 80) **A frame writing no `STATE` word keeps every thread blocked on reply.** -/
theorem BorK.of_lv {X : LvX} {s s' : S} (f : LvF st T Cs Rp Scs Nt X s s') (hT : ∀ y k, X.t y k → k ≠ 3328) :
    BorK st T s s' := fun t ht e => by
  rw [stA_eq] at e ⊢
  rw [f.t t ht 3328#u64 (by unfold LvO; simp) fun h => hT _ _ h (by simp)]
  exact e

/-- (gen 105) **The part of `ScFinV` the reply stacks read**: the frame, `p`'s `REPLY` word null, the unbound reply's
`NEXT` null (also met by SchedContext Unbind's `unbind_all_tcbs` / `unbind_ntfn` / `unbind_reply`). -/
structure ScRV (st : machine.Store S) [L : LawfulStore st] (T Cs Rp Scs Nt : Set U64) (p : U64) (s s' : S) :
    Prop where
  f : LvF st T Cs Rp Scs Nt (FinScX st p s) s s'
  reply : L.mem s' (scReplyA p) = 0#u64
  rnext : L.mem s (scReplyA p) ≠ 0#u64 → L.mem s' (rNextA (L.mem s (scReplyA p))) = 0#u64

/-- (gen 105) **After an `ScRV` step the reply stacks are valid again** (`ScFinV.vr`'s proof, moved). -/
theorem ScRV.vr (V : ScRV st H.tcbs Cs H.replies H.scs Nt p s s') (VR : ValidReplies st H s)
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (h0 : H 0#u64 = none) (hp : p ∈ H.scs) :
    ValidReplies st H s' := by
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have o0 : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  have o8 : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  have o16 : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have kt : ∀ r ∈ H.replies, L.mem s' (rTcbA r) = L.mem s (rTcbA r) := fun r hr =>
    V.f.r r hr _ o0 (by lvx_nm)
  have hB : BorK st H.tcbs s s' := BorK.of_lv V.f fun y k hk e => by
    subst e; simp [FinScX, LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none] at hk
  have kn : ∀ r ∈ H.replies, ¬ r = L.mem s (scReplyA p) → L.mem s' (rNextA r) = L.mem s (rNextA r) :=
    fun r hr er => V.f.r r hr _ o16 (by lvx_nm)
  have kp : ∀ r ∈ H.replies, L.mem s' (rPrevA r) = L.mem s (rPrevA r) := fun r hr => V.f.r r hr _ o8 (by lvx_nm)
  have kc : ∀ c ∈ H.scs, ¬ c = p → L.mem s' (scReplyA c) = L.mem s (scReplyA c) := fun c hc ecp =>
    V.f.c c hc _ oR (by lvx_nm)
  have z0 : ∀ r ∈ H.replies, r = L.mem s (scReplyA p) → L.mem s' (rNextA r) = 0#u64 := fun r hr er => by
    have hn : L.mem s (scReplyA p) ≠ 0#u64 := by rw [← er]; exact ne0_of_heap h0 hr
    rw [er]; exact V.rnext hn
  have hd : ∀ r, r ≠ 0#u64 → r = L.mem s (scReplyA p) →
      headBit (L.mem s (rNextA r)) = true ∧ L.mem s (rNextA r) &&& ~~~1#u64 = p := fun r r0 e => by
    subst e; exact VR.schd p hp r0
  have kB : ∀ r ∈ H.replies, r ≠ 0#u64 → RBlk st s r → RBlk st s' r := fun r hr _ hb =>
    hb.keep hRI.toReplyInv0 hr (kt r hr) hB
  obtain ⟨f, hf⟩ := VR.rank
  refine ⟨fun c hc hc0 => ?_, fun r hr hr0 hb => ?_, fun r hr hr0 => ?_, fun c hc hc0 => ?_,
    fun r hr hr0 hb => ?_, fun r hr hr0 => ?_, ⟨f, fun r hr hr0 hb => ?_⟩⟩
  · by_cases ecp : c = p
    · subst ecp; exact absurd V.reply hc0
    rw [kc c hc ecp] at hc0 ⊢
    exact kB _ (hRI.screp c hc hc0) hc0 (VR.screp c hc hc0)
  · by_cases er : r = L.mem s (scReplyA p)
    · rw [z0 r hr er] at hr0; exact (hr0 (by decide)).elim
    rw [kn r hr er] at hr0 hb ⊢
    exact kB _ ((hRI.next r hr hr0).2 hb) hr0 (VR.rnext r hr hr0 hb)
  · rw [kp r hr] at hr0 ⊢
    exact kB _ (hRI.prev r hr hr0) hr0 (VR.rprev r hr hr0)
  · by_cases ecp : c = p
    · subst ecp; exact absurd V.reply hc0
    rw [kc c hc ecp] at hc0 ⊢
    have hne : ¬ L.mem s (scReplyA c) = L.mem s (scReplyA p) := fun e =>
      ecp ((VR.schd c hc hc0).2.symm.trans (hd _ hc0 e).2)
    rw [kn _ (hRI.screp c hc hc0) hne]
    exact VR.schd c hc hc0
  · by_cases er : r = L.mem s (scReplyA p)
    · rw [z0 r hr er] at hr0; exact (hr0 (by decide)).elim
    rw [kn r hr er] at hr0 hb ⊢
    rw [kp _ ((hRI.next r hr hr0).2 hb)]
    exact VR.nxpv r hr hr0 hb
  · rw [kp r hr] at hr0 ⊢
    have hne : ¬ L.mem s (rPrevA r) &&& ~~~1#u64 = L.mem s (scReplyA p) := fun e =>
      absurd ((hd _ hr0 e).1.symm.trans (VR.pvnx r hr hr0).1) (by decide)
    rw [kn _ (hRI.prev r hr hr0) hne]
    exact VR.pvnx r hr hr0
  · by_cases er : r = L.mem s (scReplyA p)
    · rw [z0 r hr er] at hr0; exact (hr0 (by decide)).elim
    rw [kn r hr er] at hr0 hb ⊢
    exact hf r hr hr0 hb

/-- **After the SC finaliser the reply stacks are valid again**; (gen 82) with MdbLive's stack symmetry and rank
(`p ∈ H.scs`: S1 at `p` names the unbound head, so no other SC's top and no `PREV` link is that head); (gen 105)
`ScRV.vr`. -/
theorem ScFinV.vr (V : ScFinV st H.tcbs Cs H.replies H.scs Nt p s s') (VR : ValidReplies st H s)
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (h0 : H 0#u64 = none) (hp : p ∈ H.scs) :
    ValidReplies st H s' :=
  ScRV.vr ⟨V.f, V.reply, V.rnext⟩ VR hRI h0 hp

/-- **After the SC finaliser `p` is dead.** -/
theorem ScFinV.dead (V : ScFinV st H.tcbs Cs Rp H.scs Nt p s s') (Y : YieldS st H.tcbs H.scs s)
    (hp : p ∈ H.scs) (hp0 : p ≠ 0#u64) (h0 : H 0#u64 = none) : ¬ LiveQ st H Cs s' p := by
  obtain ⟨z, hz⟩ := hp
  have oZ : LvO (3472#u64).val := by unfold LvO; simp
  rintro (⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, hl⟩)
  · rw [hz] at hk; cases hk
  · rw [hz] at hk; cases hk
  · rw [hz] at hk; cases hk
  · rw [hz] at hk; cases hk
  unfold LiveS LawfulStore.rmax at hl
  rcases hl with a | a | a | a | a | ⟨t, ht, a⟩
  · exact a V.tcb
  · exact a V.reply
  · exact a V.ntfn
  · exact a V.yf
  · exact a V.rmax
  · by_cases ety : t = L.mem s (scYieldFromA p)
    · have h1 : L.mem s (scYieldFromA p) ≠ 0#u64 := by rw [← ety]; exact ne0_of_heap h0 ht
      have := V.yto h1
      rw [← ety, a] at this
      exact hp0 this
    · have et : L.mem s' (yieldA t) = L.mem s (yieldA t) := V.f.t t ht 3472#u64 oZ (by lvx_nm)
      rw [et] at a
      have := Y.yf t ht (by rw [a]; exact hp0)
      rw [a] at this
      exact ety this.symm

end post

/-! ## The SC finaliser keeps `SymL`, `ValidReplies` and `A64Layout`, and kills the SC -/

section scTop
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

/-- **A final SC cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the SC dead** (Architect
ruling of 2026-11-28 15:59Z, (a), first finaliser). -/
theorem fin_sc.live (hA : P0.ArchTotal ar) (s : S) (a : A) (p x : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hp : p ∈ H.scs)
    (hp0 : p ≠ 0#u64)
    (hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p))
    (hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p))
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.SchedContext p x) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hT0 : ∀ t ∈ H.tcbs, t ≠ 0#u64 := fun t ht => ne0_of_heap Ly.h0 ht
  refine WP.spec_mono (WP.spec_and (fin_sc.lv hA s a p x h hp hp0 hna hidle Y.yld)
    (K8.fin_sc.blk hA s a p x true h hp hp0 hna hidle)) ?_
  rintro r ⟨V, -, -, -, f⟩
  have k : OSKeep st OS s r.2.1 := OSKeep.of_kw7 hOS h.1.choose_spec.choose_spec h.2.2.2.2.sub hSA
    (fun _ he => absurd he (Set.notMem_empty _)) (WritesIn.mono f fun _ hb => K8.KW.to7 hb)
  have hiT : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have hsi : ¬ (FinScX st p s).t (L.idleW s) 3464 := by
    simp only [FinScX, LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none, or_false, false_or, and_true]
    rintro (e | ⟨-, e⟩)
    · by_cases h0 : L.mem s (scTcbA p) = 0#u64
      · exact hT0 _ hiT (e.trans h0)
      · exact hidle h0 e
    · omega
  refine ⟨⟨Y.dbg.lv hz V.f ?_, V.yld Y.yld hX.2.2.yt hp hT0⟩, V.vr VR hX.2.1 Ly.h0 hp,
    Ly.of_ub V.f.ksb V.f.idle (V.f.idleSc hiT hsi) (UBm.keepO k), V.dead Y.yld hp hp0 Ly.h0⟩
  intro y k hk
  simp only [FinScX, LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none] at hk
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hk

end scTop

end ST
end R
end W7

end

end Fl4ProofsA64.P1
