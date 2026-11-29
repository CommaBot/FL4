/-
P1 (aarch64, gen 88): **liveness monotonicity of the finalisers and `LiveNamed` across the deletion's steps**
(Architect ruling of 2026-11-28 21:26Z, items 2 and 3), over MdbLive's `NamesA` without Zombies (F1).

* **`LvM H Cs p s s'`**: every object other than `p` live at `s'` was live at `s` (`refl`, `trans`; **`LvM.ofAg`**
  from MdbLiveC's agreeing words `LiveAg`).
* **The monotone words** **`NzM H Cs p s s'`** (record): off `p`, a `STATE` word not `INACTIVE` after was not
  `INACTIVE` before; every other own liveness word of a TCB / SC / notification / reply nonzero after was nonzero
  before (**`NzW`**); an endpoint not idle after was not idle before, a notification waiting after was waiting
  before; a core's `DEBUG_TCBS` head after is a debug member before. **`LvM.ofNzM`**: `NzM` with `SymL` at both
  ends gives `LvM` — the incoming clauses of `LiveQ` (debug links, yield links) are turned into own words by the
  symmetry at the end state (`DbgS`, `YieldS`) and back by the symmetry at the start (`DbgTz` types the debug
  links). A written word whose old value was nonzero (a link of an object the finaliser unbinds from `p`) is
  `NzW` whatever is written (**`NzW.old`**).
* **Endpoint words** (`epTSA`, not liveness words of `LvF`): **`ep_kept`** — a step writing only words of `Ω`, TCB
  words, node words and words apart from every endpoint / notification keeps every endpoint / notification state
  word (QueueSchedInv's `EpsWit`: the endpoint objects lie off `Ω`, the TCBs and the nodes); **`ep_kept_kw`**: the
  K8 footprint `KW` with no endpoint (`Es = ∅`). **`LiveAg.ofLv`**: an `LvF` step writing no liveness word, endpoint
  words kept, is a `LiveAg` step. (MdbLiveE's `epS_mono` gives the endpoint states without a footprint.)
* **The SC finaliser**: **`fin_sc.lvm`** — `fin_sc.live`'s post and `LvM p` (`ScFinV`'s frame `FinScX`: the bound
  thread's `SC` field, the bound notification's `SC` word and the yielder's `YIELD_TO` were nonzero — `TSc`, `BndS`,
  `YieldS` —; the other words kept; K8's footprint has no endpoint word).
* **The endpoint finaliser**: **`NzM.ofSt`** (`cancel_all_ipc`'s frame `LvX.stR` and MdbLiveE's monotone record
  `EpFM`: restarted threads were blocked, unlinked replies named their thread, the other endpoints' states follow
  their blocked threads, `epS_mono`), **`fin_ep.lvm`** (`fin_ep.live`'s post and `LvM ep`).
* **The VCPU finaliser**: **`NzM.ofCw`** (an `LvF` step writing only `STATE` words of threads not `INACTIVE` before),
  **`ep_kept_vw`** (QueueVsWs's `VW` footprint keeps the endpoint words), **`vcpu.unbind.nzm`** and
  **`fin_vcpu.lvm`** (any finality: `fin_vcpu.live`'s post and `LvM v`).
* **`LiveNamed` across a step**: **`LiveNamed.lvm`** (an `LvM p` step that kills `p` and keeps the names);
  **`EmL H Cs OS s x`** (every live object `x`'s cap names has another `OS` slot naming it), **`EmL.null`**,
  **`LiveNamed.emp`** (a `LiveAg` step that changes only the slot `x`, at an `EmL` state).

Named premises: none. Case facts: none new (`fin_sc.lvm` takes `fin_sc.live`'s hypotheses).
(gen 89, Architect ruling of 2026-11-28 21:58Z, item 2) Record **`NzX H Cs E`** (`NzM` off a set `E`) and
**`LvM.ofNzX`** (gen 88's `LvM.ofNzM` proof, moved; `LvM.ofNzM` its instance at `E = {p}`), **`LiveQ.ne0`**,
**`LvM.ofNzXL`** (`E` = `p`, the null address and the objects live before: dead objects stay dead),
**`NzX.ofLvK`** (MdbLiveR's `LvK` with monotone endpoint states), **`ep_kept_kwd`** (the K8 footprint with the
debug words; `ep_kept_kw` its instance, proof moved).
(gen 90) `ep_kept` moved to MdbLiveT and `ep_kept_vw` to MdbLiveV (over any sets) for the TCB finaliser's walk;
their text here is gone, the users unchanged.
-/
import Fl4ProofsA64.P1.MdbLiveK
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

variable {OS : Set U64}

/-! ## Liveness monotone off one object -/

/-- **Every object other than `p` live at `s'` was live at `s`** (module docstring). -/
def LvM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (p : U64) (s s' : S) : Prop :=
  ∀ q, q ≠ p → LiveQ st H Cs s' q → LiveQ st H Cs s q

theorem LvM.refl (p : U64) (s : S) : LvM st H Cs p s s := fun _ _ h => h

theorem LvM.trans {p : U64} {s1 s2 s3 : S} (h1 : LvM st H Cs p s1 s2) (h2 : LvM st H Cs p s2 s3) :
    LvM st H Cs p s1 s3 := fun q hq h => h1 q hq (h2 q hq h)

theorem LvM.ofAg {p : U64} {s s' : S} (g : LiveAg st H Cs s s') : LvM st H Cs p s s' :=
  fun _ _ h => LiveQ.ag g h

/-- **A word nonzero after was nonzero before.** -/
def NzW (st : machine.Store S) [L : LawfulStore st] (s s' : S) (a : U64) : Prop :=
  L.mem s' a ≠ 0#u64 → L.mem s a ≠ 0#u64

theorem NzW.old {s s' : S} {a : U64} (h : L.mem s a ≠ 0#u64) : NzW st s s' a := fun _ => h

theorem NzW.eq {s s' : S} {a : U64} (h : L.mem s' a = L.mem s a) : NzW st s s' a := fun h' => by
  rw [← h]; exact h'

/-- **The monotone liveness words off `p`** (module docstring). -/
structure NzM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (p : U64) (s s' : S) :
    Prop where
  sta : ∀ t ∈ H.tcbs, t ≠ p → L.mem s' (stA t) ≠ sched.TS_INACTIVE → L.mem s (stA t) ≠ sched.TS_INACTIVE
  tcb : ∀ t ∈ H.tcbs, t ≠ p → NzW st s s' (scA t) ∧ NzW st s s' (boundA t) ∧ NzW st s s' (yieldA t) ∧
    NzW st s s' (tdA t) ∧ NzW st s s' (dnA t) ∧ NzW st s s' (dpA t)
  sc : ∀ c ∈ H.scs, c ≠ p → NzW st s s' (scTcbA c) ∧ NzW st s s' (scReplyA c) ∧ NzW st s s' (scNtfnA c) ∧
    NzW st s s' (scYieldFromA c) ∧ NzW st s s' (maxA c)
  ep : ∀ e, H e = some .ep → e ≠ p → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64
  nst : ∀ n, H n = some .ntfn → n ≠ p → L.epState s' n = 1#u64 → L.epState s n = 1#u64
  ntfn : ∀ n ∈ H.ntfns, n ≠ p → NzW st s s' (ntfnBtA n) ∧ NzW st s s' (ntfnScA n)
  reply : ∀ r ∈ H.replies, r ≠ p → NzW st s s' (rTcbA r)
  hd : ∀ c ∈ Cs, ∀ q, q ≠ p → q ≠ 0#u64 → L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = q →
    DbgIn st H Cs s q

/-- (gen 89) **The monotone liveness words off a set `E`** (`NzM` with the one object `p` replaced by any `E`; with
`E` the objects live before, it says that dead objects stay dead). -/
structure NzX (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (E : U64 → Prop) (s s' : S) :
    Prop where
  sta : ∀ t ∈ H.tcbs, ¬ E t → L.mem s' (stA t) ≠ sched.TS_INACTIVE → L.mem s (stA t) ≠ sched.TS_INACTIVE
  tcb : ∀ t ∈ H.tcbs, ¬ E t → NzW st s s' (scA t) ∧ NzW st s s' (boundA t) ∧ NzW st s s' (yieldA t) ∧
    NzW st s s' (tdA t) ∧ NzW st s s' (dnA t) ∧ NzW st s s' (dpA t)
  sc : ∀ c ∈ H.scs, ¬ E c → NzW st s s' (scTcbA c) ∧ NzW st s s' (scReplyA c) ∧ NzW st s s' (scNtfnA c) ∧
    NzW st s s' (scYieldFromA c) ∧ NzW st s s' (maxA c)
  ep : ∀ e, H e = some .ep → ¬ E e → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64
  nst : ∀ n, H n = some .ntfn → ¬ E n → L.epState s' n = 1#u64 → L.epState s n = 1#u64
  ntfn : ∀ n ∈ H.ntfns, ¬ E n → NzW st s s' (ntfnBtA n) ∧ NzW st s s' (ntfnScA n)
  reply : ∀ r ∈ H.replies, ¬ E r → NzW st s s' (rTcbA r)
  hd : ∀ c ∈ Cs, ∀ q, ¬ E q → q ≠ 0#u64 → L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = q →
    DbgIn st H Cs s q

set_option maxHeartbeats 1000000 in
/-- (gen 89) **`NzX` with the symmetry at both ends: an object off `E` live after was live before** (gen 88's
`LvM.ofNzM` proof, moved here). -/
theorem LvM.ofNzX {E : U64 → Prop} {s s' : S} (M : NzX st H Cs E s s') (Y : SymL st H Cs s)
    (Y' : SymL st H Cs s') (hz : DbgTz st H.tcbs Cs s) (h0 : H 0#u64 = none) :
    ∀ q, ¬ E q → LiveQ st H Cs s' q → LiveQ st H Cs s q := by
  intro q hqp hl
  rcases hl with ⟨hk, hT⟩ | ⟨hk, he⟩ | ⟨hk, hn⟩ | ⟨hk, hr⟩ | ⟨hk, hS⟩
  · have hq0 : q ≠ 0#u64 := ne0_of_heap h0 hk
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := M.tcb q hk hqp
    refine LiveQ.tcb hk ?_
    rcases hT with a | a | a | a | a | a | ⟨c, hc, a⟩
    · exact Or.inl (M.sta q hk hqp a)
    · exact Or.inr (Or.inl (e1 a))
    · exact Or.inr (Or.inr (Or.inl (e2 a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e3 a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e4 a)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rcases a with ⟨y, hy, a | a⟩ | ⟨c, hc, a⟩
      · have hy0 : y ≠ 0#u64 := ne0_of_heap h0 hy
        have b1 : L.mem s' (dpA q) = y := by
          have := Y'.dbg.dn y hy (by rw [a]; exact hq0)
          rwa [a] at this
        have b2 : L.mem s (dpA q) ≠ 0#u64 := e6 (by rw [b1]; exact hy0)
        have b3 := Y.dbg.dp q hk b2
        rcases hz.dp q hk with z | z
        · exact absurd z b2
        · exact Or.inl ⟨_, z, Or.inl b3⟩
      · have hy0 : y ≠ 0#u64 := ne0_of_heap h0 hy
        have b1 : L.mem s' (dnA q) = y := by
          have := Y'.dbg.dp y hy (by rw [a]; exact hq0)
          rwa [a] at this
        have b2 : L.mem s (dnA q) ≠ 0#u64 := e5 (by rw [b1]; exact hy0)
        have b3 := Y.dbg.dn q hk b2
        rcases hz.dn q hk with z | z
        · exact absurd z b2
        · exact Or.inl ⟨_, z, Or.inr b3⟩
      · exact M.hd c hc q hqp hq0 a
    · have hc0 : c ≠ 0#u64 := by obtain ⟨z, hz'⟩ := hc; exact ne0_of_heap h0 hz'
      have b1 : L.mem s' (yieldA q) = c := by
        have := Y'.yld.fy c hc (by rw [a]; exact hq0)
        rwa [a] at this
      exact Or.inr (Or.inr (Or.inr (Or.inl (e3 (by rw [b1]; exact hc0)))))
  · exact Or.inr (Or.inl ⟨hk, M.ep q hk hqp he⟩)
  · obtain ⟨n1, n2⟩ := M.ntfn q hk hqp
    refine LiveQ.ntfn hk ?_
    rcases hn with a | a | a
    · exact Or.inl (M.nst q hk hqp a)
    · exact Or.inr (Or.inl (n1 a))
    · exact Or.inr (Or.inr (n2 a))
  · exact LiveQ.reply hk (M.reply q hk hqp hr)
  · obtain ⟨c1, c2, c3, c4, c5⟩ := M.sc q hk hqp
    have hq0 : q ≠ 0#u64 := by obtain ⟨z, hz'⟩ := hk; exact ne0_of_heap h0 hz'
    refine LiveQ.sc hk ?_
    unfold LiveS LawfulStore.rmax at hS ⊢
    rcases hS with a | a | a | a | a | ⟨t, ht, a⟩
    · exact Or.inl (c1 a)
    · exact Or.inr (Or.inl (c2 a))
    · exact Or.inr (Or.inr (Or.inl (c3 a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (c4 a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (c5 a)))))
    · have ht0 : t ≠ 0#u64 := ne0_of_heap h0 ht
      have b1 : L.mem s' (scYieldFromA q) = t := by
        have := Y'.yld.yf t ht (by rw [a]; exact hq0)
        rwa [a] at this
      exact Or.inr (Or.inr (Or.inr (Or.inl (c4 (by rw [b1]; exact ht0)))))

/-- **`NzM` with the symmetry at both ends gives `LvM`** (module docstring; (gen 89) `LvM.ofNzX` at `E = {p}`). -/
theorem LvM.ofNzM {p : U64} {s s' : S} (M : NzM st H Cs p s s') (Y : SymL st H Cs s) (Y' : SymL st H Cs s')
    (hz : DbgTz st H.tcbs Cs s) (h0 : H 0#u64 = none) : LvM st H Cs p s s' :=
  LvM.ofNzX (E := fun q => q = p) ⟨M.sta, M.tcb, M.sc, M.ep, M.nst, M.ntfn, M.reply, M.hd⟩ Y Y' hz h0

/-- A live object is not the null address. -/
theorem LiveQ.ne0 {s : S} {q : U64} (h0 : H 0#u64 = none) (h : LiveQ st H Cs s q) : q ≠ 0#u64 := by
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨⟨z, hk⟩, -⟩ <;> exact ne0_of_heap h0 hk

/-- (gen 89) **`LvM p` from `NzX` off `p`, the null address and the objects live before.** -/
theorem LvM.ofNzXL {p : U64} {s s' : S}
    (M : NzX st H Cs (fun q => q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s') (Y : SymL st H Cs s)
    (Y' : SymL st H Cs s') (hz : DbgTz st H.tcbs Cs s) (h0 : H 0#u64 = none) : LvM st H Cs p s s' := by
  intro q hqp hl
  by_cases hq : LiveQ st H Cs s q
  · exact hq
  · exact LvM.ofNzX M Y Y' hz h0 q (fun e => e.elim hqp fun e => e.elim (LiveQ.ne0 h0 hl) hq) hl

/-! ## Endpoint words -/

/-- (gen 120) `ep_kept_kwd` from a `BlkOKX` state (its proof, moved). -/
theorem ep_kept_kwdX {Xq : Set U64} {s s' : S} (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s)
    (f : K8.FootD st T Cs Sg Scs Z ∅ s s') :
    ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) := by
  have hO := h.2.2.1.1
  have hSg : ∀ b ∈ Sg, b ∈ Ω := h.2.2.2.2.sub
  refine ep_keptX h f fun b ha hb => ?_
  rcases hb with (⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | hb | ⟨c, hc, hb⟩ | ⟨e, he, -⟩) |
    (⟨y, hy, rfl | rfl⟩ | ⟨c, hc, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, K, hK, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, rfl⟩))
  · exact Or.inl (hSg b hb)
  · exact Or.inl (hO.scW c hc b ha hb)
  · exact absurd he (Set.notMem_empty _)
  · exact Or.inr (Or.inl ⟨y, hy, 3576#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3584#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, layout.node.DEBUG_TCBS, by rw [debug_val]; omega, s, rfl, rfl⟩))

/-- (gen 89) **The K8 footprint with the debug words and no endpoint keeps the endpoint / notification state
words** (gen 88's `ep_kept_kw` proof with the debug words: TCB and node words). -/
theorem ep_kept_kwd {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (f : K8.FootD st T Cs Sg Scs Z ∅ s s') :
    ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) :=
  ep_kept_kwdX h f

/-- **The K8 footprint with no endpoint keeps the endpoint / notification state words** ((gen 89) `ep_kept_kwd`'s
instance). -/
theorem ep_kept_kw {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (f : K8.Foot st T Cs Sg Scs Z ∅ s s') :
    ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) :=
  ep_kept_kwd h (K8.Foot.d f)

/-- **An `LvF` step writing no liveness word, the endpoint words kept, agrees on every liveness word.** -/
theorem LiveAg.ofLv {s s' : S} (f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e)) :
    LiveAg st H Cs s s' where
  ksb := f.ksb
  idle := f.idle
  st t ht h := by
    rw [stA_eq] at h ⊢
    rwa [f.t t ht 3328#u64 (by unfold LvO; simp) fun e => False.elim e] at h
  tcb t ht := ⟨f.t t ht 3464#u64 (by unfold LvO; simp) fun e => False.elim e,
    f.t t ht 3368#u64 (by unfold LvO; simp) fun e => False.elim e,
    f.t t ht 3472#u64 (by unfold LvO; simp) fun e => False.elim e,
    f.t t ht 3528#u64 (by unfold LvO; simp) fun e => False.elim e,
    f.t t ht 3576#u64 (by unfold LvO; simp) fun e => False.elim e,
    f.t t ht 3584#u64 (by unfold LvO; simp) fun e => False.elim e⟩
  sc c hc := ⟨f.c c hc _ (by unfold LvSO; simp [layout.sc.TCB]) fun e => False.elim e,
    f.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) fun e => False.elim e,
    f.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) fun e => False.elim e,
    f.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => False.elim e,
    f.c c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) fun e => False.elim e⟩
  ep := he
  ntfn n hn := ⟨f.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) fun e => False.elim e,
    f.n n hn _ (by unfold LvNO; simp [layout.ntfn.SC]) fun e => False.elim e⟩
  reply r hr := ⟨f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e,
    f.r r hr _ (by unfold LvRO; simp [layout.reply.NEXT]) fun e => False.elim e,
    f.r r hr _ (by unfold LvRO; simp [layout.reply.PREV]) fun e => False.elim e⟩
  dbg := f.hd

/-- (gen 89) **An `LvK E` step with the endpoint / notification states monotone off `E` is an `NzX E` step.** -/
theorem NzX.ofLvK {E : U64 → Prop} {s s' : S} (K : LvK st H.tcbs Cs H.replies H.scs H.ntfns E s s')
    (hep : ∀ e, H e = some .ep → ¬ E e → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64)
    (hnt : ∀ n, H n = some .ntfn → ¬ E n → L.epState s' n = 1#u64 → L.epState s n = 1#u64) :
    NzX st H Cs E s s' := by
  refine ⟨fun t ht hE hs => ?_, fun t ht hE => ⟨NzW.eq (K.t t ht hE 3464#u64 (by unfold LvO; simp)),
      NzW.eq (K.t t ht hE 3368#u64 (by unfold LvO; simp)), NzW.eq (K.t t ht hE 3472#u64 (by unfold LvO; simp)),
      NzW.eq (K.t t ht hE 3528#u64 (by unfold LvO; simp)), NzW.eq (K.t t ht hE 3576#u64 (by unfold LvO; simp)),
      NzW.eq (K.t t ht hE 3584#u64 (by unfold LvO; simp))⟩,
    fun c hc hE => ⟨NzW.eq (K.c c hc hE _ (by unfold LvSO; simp [layout.sc.TCB])),
      NzW.eq (K.c c hc hE _ (by unfold LvSO; simp [layout.sc.REPLY])),
      NzW.eq (K.c c hc hE _ (by unfold LvSO; simp [layout.sc.NTFN])),
      NzW.eq (K.c c hc hE _ (by unfold LvSO; simp [layout.sc.YIELD_FROM])),
      NzW.eq (K.c c hc hE _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]))⟩, hep, hnt,
    fun n hn hE => ⟨NzW.eq (K.n n hn hE _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB])),
      NzW.eq (K.n n hn hE _ (by unfold LvNO; simp [layout.ntfn.SC]))⟩,
    fun r hr hE => NzW.eq (K.r r hr hE), fun c hc q hq _ e => Or.inr ⟨c, hc, K.hd c hc q hq e⟩⟩
  rw [stA_eq] at hs ⊢
  rwa [K.t t ht hE 3328#u64 (by unfold LvO; simp)] at hs

/-! ## `LiveNamed` across a step -/

section ln
variable {ia ie : Nat}

/-- **`LiveNamed` across an `LvM p` step that kills `p` and keeps the names.** -/
theorem LiveNamed.lvm {p : U64} {s s' : S} (LN : LiveNamed st H Cs OS ia ie s) (M : LvM st H Cs p s s')
    (hp : ¬ LiveQ st H Cs s' p) (hk : NamesKept st OS s s') : LiveNamed st H Cs OS ia ie s' :=
  LiveNamed.transfer LN (fun q _ hq hl _ => by
      by_cases e : q = p
      · subst e; exact absurd hl hp
      · exact Or.inl ⟨hq, M q e hl⟩) hk

/-- **The slot `x` may be emptied, for `LiveNamed`**: every live object its cap names is named by another `OS`
slot. -/
def EmL (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s : S) (x : U64) : Prop :=
  ∀ q k, H q = some k → LiveQ st H Cs s q → NamesA (capA st s x) q k →
    ∃ y ∈ OS, y ≠ x ∧ NamesA (capA st s y) q k

theorem EmL.null {s : S} {x : U64} (h : capA st s x = .Null) : EmL st H Cs OS s x := fun _ _ _ _ hn => by
  rw [h] at hn; exact absurd hn.1 RngKeyA.not_null

/-- **`LiveNamed` across a step agreeing on the liveness words and changing only the slot `x`, at an `EmL`
state.** -/
theorem LiveNamed.emp {s s' : S} {x : U64} (LN : LiveNamed st H Cs OS ia ie s) (E : EmL st H Cs OS s x)
    (g : LiveAg st H Cs s s') (hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) :
    LiveNamed st H Cs OS ia ie s' := by
  intro q k hq hl hia
  have hl0 := LiveQ.ag g hl
  obtain ⟨y, hy, hn⟩ := LN q k hq hl0 hia
  by_cases e : y = x
  · subst e
    obtain ⟨z, hz, hzx, hzn⟩ := E q k hq hl0 hn
    exact ⟨z, hz, by rw [hk z hz hzx]; exact hzn⟩
  · exact ⟨y, hy, by rw [hk y hy e]; exact hn⟩

end ln

/-! ## The SC finaliser -/

/-- A liveness word off the SC finaliser's written set (unfolding; the remaining disequalities from the context). -/
local macro "lvx_sc" : tactic =>
  `(tactic| (simp [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none, FinScX, layout.sc.TCB, layout.sc.NTFN,
    layout.sc.REPLY, layout.sc.YIELD_FROM, layout.sc.REFILL_MAX, layout.reply.NEXT, layout.reply.TCB,
    layout.reply.PREV, layout.ntfn.SC, layout.ntfn.BOUND_TCB]; try first | tauto |
      (intro hh; exact absurd (UScalar.eq_of_val_eq hh) ‹_›)))

section scfin
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat}

set_option maxHeartbeats 2000000 in
/-- **The final SC cap's finalisation is liveness-monotone off the SC** (module docstring), beside `fin_sc.live`'s
post. -/
theorem fin_sc.lvm (hA : P0.ArchTotal ar) (s : S) (a : A) (p x : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hp : p ∈ H.scs)
    (hp0 : p ≠ 0#u64)
    (hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p))
    (hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p))
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.SchedContext p x) true ⦃ r =>
      SVL st H Cs OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ∧ LvM st H Cs p s r.2.1 ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have h0 := Ly.h0
  refine WP.spec_mono (WP.spec_and (WP.spec_and (fin_sc.live hA s a p x h hp hp0 hna hidle hOS hSA Y VR Ly)
    (fin_sc.lv hA s a p x h hp hp0 hna hidle Y.yld)) (K8.fin_sc.blk hA s a p x true h hp hp0 hna hidle)) ?_
  rintro r ⟨⟨⟨y', v', l', d'⟩, V⟩, -, -, -, f⟩
  have ek := ep_kept_kw h f
  refine ⟨⟨y', v', l'⟩, d', LvM.ofNzM ?_ Y y' hz h0⟩
  have oT : LvO (3464#u64).val := by unfold LvO; simp
  have oY : LvO (3472#u64).val := by unfold LvO; simp
  refine ⟨fun t ht _ hs => ?_, fun t ht _ => ?_, fun c hc hcp => ?_, fun e he _ hs => ?_, fun n hn _ hs => ?_,
    fun n hn _ => ?_, fun r hr _ => ?_, fun c hc q _ _ e => ?_⟩
  · rw [stA_eq] at hs ⊢
    rwa [V.f.t t ht 3328#u64 (by unfold LvO; simp) (by lvx_sc)] at hs
  · have ht0 : t ≠ 0#u64 := ne0_of_heap h0 ht
    refine ⟨?_, NzW.eq (V.f.t t ht 3368#u64 (by unfold LvO; simp) (by lvx_sc)), ?_,
      NzW.eq (V.f.t t ht 3528#u64 (by unfold LvO; simp) (by lvx_sc)),
      NzW.eq (V.f.t t ht 3576#u64 (by unfold LvO; simp) (by lvx_sc)),
      NzW.eq (V.f.t t ht 3584#u64 (by unfold LvO; simp) (by lvx_sc))⟩
    · by_cases et : t = L.mem s (scTcbA p)
      · have b := hX.2.2.tsc p hp hp0 (by rw [← et]; exact ht0)
        rw [← et] at b
        exact NzW.old (by rw [b]; exact hp0)
      · exact NzW.eq (V.f.t t ht 3464#u64 oT (by lvx_sc))
    · by_cases et : t = L.mem s (scYieldFromA p)
      · have b := Y.yld.fy p hp (by rw [← et]; exact ht0)
        rw [← et] at b
        exact NzW.old (by rw [b]; exact hp0)
      · exact NzW.eq (V.f.t t ht 3472#u64 oY (by lvx_sc))
  · exact ⟨NzW.eq (V.f.c c hc _ (by unfold LvSO; simp [layout.sc.TCB]) (by lvx_sc)),
      NzW.eq (V.f.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) (by lvx_sc)),
      NzW.eq (V.f.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) (by lvx_sc)),
      NzW.eq (V.f.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) (by lvx_sc)),
      NzW.eq (V.f.c c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) (by lvx_sc))⟩
  · unfold LawfulStore.epState at hs ⊢
    rwa [ek e (Or.inl he)] at hs
  · unfold LawfulStore.epState at hs ⊢
    rwa [ek n (Or.inr hn)] at hs
  · have hn0 : n ≠ 0#u64 := ne0_of_heap h0 hn
    refine ⟨NzW.eq (V.f.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) (by lvx_sc)), ?_⟩
    by_cases en : n = L.mem s (scNtfnA p)
    · have b := hX.2.2.bs.sn p hp hp0 (by rw [← en]; exact hn0)
      rw [← en] at b
      exact NzW.old (by rw [b]; exact hp0)
    · exact NzW.eq (V.f.n n hn _ (by unfold LvNO; simp [layout.ntfn.SC]) (by lvx_sc))
  · exact NzW.eq (V.f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) (by lvx_sc))
  · rw [V.f.hd c hc] at e
    exact Or.inr ⟨c, hc, e⟩

end scfin

/-! ## The endpoint finaliser -/

/-- **`NzM` across a `cancel_all_ipc` frame** (`LvF` over every `STATE` word and reply `TCB` word, MdbLiveE's
monotone record `EpFM`). -/
theorem NzM.ofSt {p : U64} {s s' : S} (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.stR s s')
    (M : EpFM st H p s s') (h0 : H 0#u64 = none) : NzM st H Cs p s s' := by
  have k : ∀ t ∈ H.tcbs, ∀ K : U64, LvO K.val → K.val ≠ 3328 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K hK h3 => g.t t ht K hK h3
  refine ⟨fun t ht _ hs => M.sta t ht hs, fun t ht _ => ⟨NzW.eq (k t ht 3464#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (k t ht 3368#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (k t ht 3472#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (k t ht 3528#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (k t ht 3576#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (k t ht 3584#u64 (by unfold LvO; simp) (by simp))⟩,
    fun c hc _ => ⟨NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.TCB]) fun e => False.elim e),
      NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) fun e => False.elim e),
      NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) fun e => False.elim e),
      NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => False.elim e),
      NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) fun e => False.elim e)⟩,
    fun e he hp hs => M.ep e he hp hs, fun n hn hp hs => M.nst n hn hp hs,
    fun n hn _ => ⟨NzW.eq (g.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) fun e => False.elim e),
      NzW.eq (g.n n hn _ (by unfold LvNO; simp [layout.ntfn.SC]) fun e => False.elim e)⟩,
    fun r hr _ => M.rtcb r hr (ne0_of_heap h0 hr), fun c hc q _ _ e => ?_⟩
  rw [g.hd c hc] at e
  exact Or.inr ⟨c, hc, e⟩

section epfin
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat}

/-- **The final endpoint cap's finalisation is liveness-monotone off the endpoint** (`cancel_all_ipc`: the
restarted threads were blocked, the unlinked replies named them, the other endpoints' states follow their blocked
threads), beside `fin_ep.live`'s post. -/
theorem fin_ep.lvm (s : S) (a : A) (ep b0 : U64) (b1 b2 b3 b4 : Bool)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hH : H ep = some .ep)
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Endpoint ep b0 b1 b2 b3 b4) true ⦃ r =>
      SVL st H Cs OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 ep ∧ LvM st H Cs ep s r.2.1 ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hN : objects.finalise_cap_object st ar s a (.Endpoint ep b0 b1 b2 b3 b4) true ⦃ r =>
      NzM st H Cs ep s r.2.1 ⦄ := by
    unfold objects.finalise_cap_object
    dsimp only
    split
    swap
    · rename_i hf; exact absurd rfl hf
    refine WP.spec_bind (endpoint.cancel_all_ipc.lvm s ep h hH VR) fun s1 h1 => ?_
    exact (WP.spec_ok _).2 (NzM.ofSt h1.2.1 h1.2.2.2.2 Ly.h0)
  refine WP.spec_mono (WP.spec_and (fin_ep.live s a ep b0 b1 b2 b3 b4 h hH hOS hSA Y VR Ly) hN) ?_
  rintro r ⟨⟨y', v', l', d'⟩, M⟩
  exact ⟨⟨y', v', l'⟩, d', LvM.ofNzM M Y y' hz Ly.h0⟩

end epfin

/-! ## The VCPU finaliser -/

/-- **`NzM` across an `LvF` step writing only `STATE` words of `Cw`, each not `INACTIVE` before, the endpoint
words kept.** -/
theorem NzM.ofCw {Cw : U64 → Prop} {p : U64} {s s' : S}
    (f : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.cw Cw) s s')
    (hCw : ∀ y, Cw y → L.mem s (stA y) ≠ sched.TS_INACTIVE)
    (he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e)) :
    NzM st H Cs p s s' := by
  have g : ∀ t ∈ H.tcbs, ∀ K : U64, LvO K.val → K.val ≠ 3328 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K hK h3 => f.t t ht K hK fun e => h3 e.2
  refine ⟨fun t ht _ hs => ?_, fun t ht _ => ⟨NzW.eq (g t ht 3464#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (g t ht 3368#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (g t ht 3472#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (g t ht 3528#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (g t ht 3576#u64 (by unfold LvO; simp) (by simp)),
      NzW.eq (g t ht 3584#u64 (by unfold LvO; simp) (by simp))⟩,
    fun c hc _ => ⟨NzW.eq (f.c c hc _ (by unfold LvSO; simp [layout.sc.TCB]) fun e => False.elim e),
      NzW.eq (f.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) fun e => False.elim e),
      NzW.eq (f.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) fun e => False.elim e),
      NzW.eq (f.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => False.elim e),
      NzW.eq (f.c c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) fun e => False.elim e)⟩,
    fun e he' _ hs => ?_, fun n hn _ hs => ?_,
    fun n hn _ => ⟨NzW.eq (f.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) fun e => False.elim e),
      NzW.eq (f.n n hn _ (by unfold LvNO; simp [layout.ntfn.SC]) fun e => False.elim e)⟩,
    fun r hr _ => NzW.eq (f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e),
    fun c hc q _ _ e => ?_⟩
  · by_cases hc : Cw t
    · exact hCw t hc
    · rw [stA_eq] at hs ⊢
      rwa [f.t t ht 3328#u64 (by unfold LvO; simp) fun e => hc e.1] at hs
  · unfold LawfulStore.epState at hs ⊢
    rwa [he e (Or.inl he')] at hs
  · unfold LawfulStore.epState at hs ⊢
    rwa [he n (Or.inr hn)] at hs
  · rw [f.hd c hc] at e
    exact Or.inr ⟨c, hc, e⟩

section vc
variable {A : Type _} {ar : machine.Arch A} {Vc Ub : Set U64} {ia ie : Nat}

/-- **`vcpu::unbind v` is liveness-monotone**: its only liveness word is the `STATE` word of `v`'s `RUN_CALLER`, in
`TS_RUNNING_VM` before (`UbCw`), and it writes no endpoint word. -/
theorem vcpu.unbind.nzm (hA : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S}
    (h : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s) (a : A) (v p : U64) (hvV : v ∈ Vc) :
    vcpu.unbind st ar s a v ⦃ s' _ => NzM st H Cs p s s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (vcpu.unbind.vw hA hO hV h hv a v hvV) (vcpu.unbind.ubV hA hO hV h hv a v hvV)) ?_
  rintro ⟨s', a'⟩ ⟨w, F, -⟩
  exact NzM.ofCw (LvF.ofVWc h hv w F.idle) (fun y e => by rw [e.2]; exact runnable_ne_inactive (Or.inr (Or.inr rfl)))
    (ep_kept_vw h hv w)

/-- **`vcpu::finalise v` is liveness-monotone** (`unbind`, then the `Arch` flush). -/
theorem vcpu.finalise.nzm (hA : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S}
    (h : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s) (a : A) (v p : U64) (hvV : v ∈ Vc) :
    vcpu.finalise st ar s a v ⦃ s' _ => NzM st H Cs p s s' ⦄ := by
  unfold vcpu.finalise
  refine WP.spec_bind (vcpu.unbind.nzm hA hO hV h hv a v p hvV) ?_
  rintro ⟨s1, a1⟩ F1
  try simp only [WP.uncurry'_pair, uncurry_apply_pair] at F1 ⊢
  refine WP.spec_bind (hA.vcpu_flush_spec a1 v) fun a2 _ => ?_
  exact (WP.spec_ok _).2 F1

/-- **A VCPU cap's finalisation is liveness-monotone** (any finality; `vcpu::finalise` = `unbind`, then the `Arch`
flush), beside `fin_vcpu.live`'s post. -/
theorem fin_vcpu.lvm (hA : P0.ArchTotal ar) {s0 : S} (s : S) (a : A) (v : U64) (fin : Bool)
    (h : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub)
    (hvV : v ∈ Vc) (hOS : OSOK H.tcbs H.omega H.frame OS) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Vcpu v) fin ⦃ r =>
      SVL st H Cs OS ia ie r.2.1 ∧ LvM st H Cs v s r.2.1 ⦄ := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  have hX := hb1.blk.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hN : objects.finalise_cap_object st ar s a (.Vcpu v) fin ⦃ r => NzM st H Cs v s r.2.1 ⦄ := by
    cases fin
    · unfold objects.finalise_cap_object
      dsimp only
      split
      · rename_i hf; exact absurd hf (by simp)
      · exact (WP.spec_ok _).2 (NzM.ofCw (Cw := fun _ => False) (LvF.refl _ s) (fun _ e => e.elim)
          (fun _ _ => rfl))
    unfold objects.finalise_cap_object
    dsimp only
    split
    swap
    · rename_i hf; exact absurd rfl hf
    refine WP.spec_bind (vcpu.finalise.nzm hA hOS hV h hv a v v hvV) ?_
    rintro ⟨s1, a1⟩ F1
    try simp only [WP.uncurry'_pair, uncurry_apply_pair]
    exact (WP.spec_ok _).2 F1
  refine WP.spec_mono (WP.spec_and (fin_vcpu.live hA s a v fin h hv hV hvV hOS Y VR Ly) hN) ?_
  rintro r ⟨⟨y', v', l'⟩, M⟩
  exact ⟨⟨y', v', l'⟩, LvM.ofNzM M Y y' hz Ly.h0⟩

end vc

end ST
end R
end W7

end

end Fl4ProofsA64.P1
