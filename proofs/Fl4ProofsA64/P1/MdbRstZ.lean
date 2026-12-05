/-
P1 (aarch64, gen 67): **the chunked RAM reset keeps `StZ ∧ FrameOK ∧ CoverZ`** (Architect ruling of 2026-11-28
09:52Z) — `untyped::reset_untyped` (untyped.rs:225–262) takes the bundle over `H` / `OS` at its start to the flat
bundle `StZ ∧ FrameOK ∧ CoverZ` over the reset's shrunk sets — the heap `H.drop (RegionD H p (p + 2^b))` and the slots
`OffR p (p + 2^b) OS` (MdbVUS's model) — at **every exit**: the chunk loop's preemption / restart exits (the cap read
back not an untyped, or `preemption_point` returning `Err`: the slot's free index is the last chunk's `offset`, every
byte of `[offset, 2^b)` reads 0) and the completion exit (free index 0), as well as the untouched `free_index = 0`
case, the device case and the small (`b < 16`) RAM case.

* **The reset's frame from its start** (**`RstF`**): the state block base and core kept, every `OffR` cap but the
  reset slot's kept, every `OffR` link word kept. Along it the bundle is read off the start (**`RstF.bn`**): the tree
  on the start's ghost with the slot's free index lowered (MdbTreeL's `TreeA.lower`, the ghost without descendants of
  the slot by the reset's premise; **`TreeA.sub`**: the ghost over `OffR`, the region's slots null by `reset_startS`),
  `MdbS` by `MdbS.alike` (two `Untyped` caps are alike), `ValidUntypedA` / `FrameOK` by MdbVUS's / MdbFrC's
  `.reset` (any final free index), `UtRev` / `CoverA` / `CoverZ` / `ZombiesFinal` / `KsOffA` with the one cap an
  `Untyped` before and after (**`.recapU`**; coverage over `OffR` by **`CoverR.sub`**). Only `UtZeroA` is carried
  along the loop.
* **`UtZeroA` along the loop.** `clear_free` writes zeros (**`UtZeroA.zr`**); the slot rewrite (**`UtZeroA.lowerW`**)
  lowers the slot's free index to `offset` once `[offset, 2^b)` reads 0 — the chunk `[offset, offset + 2^16)` was just
  cleared and `[offset + 2^16, 2^b)` lay above the previous free index (the first `offset` is
  `(free_index − 1) & !(2^16 − 1)`, so `free_index ≤ offset + 2^16`, **`mask_chunk_div`**); its two words lie off
  every other RAM free part (MdbUZ's `capw_off`, `ValidUntypedA` at the start) and off the region (`OffR`); the
  preemption point's words (`WORK_UNITS`, the core's `CUR_TIME` / `CONSUMED`, QueueKeeps's `PPW`) are no `OffR` slot
  word (`WuApart`, `capw_ne_node`) and lie off every RAM untyped's region (`KsOffA` at the start, **`RstF.region`**):
  **`rst_pp`**.
* **The loop** (**`untyped.reset_untyped_loop.loopR`**): `reset_untyped_loop` for any invariant pair (before / after
  the chunk's rewrite) — the generic form of QueueReset's `rinv` loop. The heap side rides along as QueueReset's
  `RInv` (`BlkOK` over the dropped heap: what the preemption point's frame lemma `sched.preemption_point.pp` needs).
* **The top** **`untyped.reset_untyped.stZFC`**: hypotheses QueueUtRetype's `ResetOK` (P3's reset facts, as
  `ResetP1Step`), `BlkOK` at the start, the slot's placement, `StZ ∧ FrameOK ∧ CoverZ` over `H` / `OS`, no MDB
  descendants of the slot (`cdt.ensure_no_children.noDesc`), `WuApart` (the deletion tops' case hypothesis).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbCovZD
import Fl4ProofsA64.P1.MdbUtA
import Fl4ProofsA64.P1.QueueReset
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

/-- **The chunk mask** (`offset & !(2^16 − 1)`) rounds down to a multiple of `2^16`. -/
theorem mask_chunk_div (v : U64) : (v &&& ~~~65535#u64).val = v.val / 65536 * 65536 := by
  rw [UScalar.val_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  have hv : v.val < 2 ^ 64 := v.hBounds
  have h1 : (~~~65535#u64).val.testBit i = (~~~65535#u64).bv.getLsbD i := rfl
  rw [h1, UScalar.bv_not, BitVec.getLsbD_not]
  have h2 : (65535#u64).bv.getLsbD i = (65535 : Nat).testBit i := by
    simp [BitVec.getLsbD_ofNat]
    intro h
    rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one] at h
    simp at h; omega
  rw [h2, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 16
  · simp [hi]
  · by_cases h64 : i < 64
    · simp [hi, h64, show i - 16 + 16 = i by omega]
      omega
    · have : v.val.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hi, h64, show i - 16 + 16 = i by omega, this]

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The generic loop -/

/-- **`reset_untyped_loop` for any invariant pair** (module docstring): `I s off` before a chunk, `K s off` after its
clear and the slot's rewrite; the exits `Q`. -/
theorem untyped.reset_untyped_loop.loopR {A : Type _} {ar : machine.Arch A} {x p sb : U64} {dev : Bool}
    (I K : S → U64 → Prop) (Q : core.result.Result Unit error.Exc × S × A → Prop)
    (hset : ∀ s off, I s off → obj.Slot.set_cap st x (L.zr s (wa p off) untyped.RESET_CHUNK)
      (.Untyped p sb off dev) ⦃ s' => K s' off ⦄)
    (hdone : ∀ s a, K s 0#u64 → Q (.Ok (), s, a))
    (hpre : ∀ s a off, K s off → Q (.Err .Preempted, s, a))
    (hpp : ∀ s a off, K s off → off ≠ 0#u64 → sched.preemption_point st ar s a ⦃ r =>
      (r.1 = .Ok () → I r.2.1 (core.num.U64.saturating_sub off untyped.RESET_CHUNK)) ∧
      ∀ e, r.1 = .Err e → Q (.Err e, r.2.1, r.2.2) ⦄)
    {s : S} (a : A) {off : U64} (h : I s off) :
    untyped.reset_untyped_loop st ar s a x p sb dev off ⦃ r => Q r ⦄ := by
  unfold untyped.reset_untyped_loop
  apply loop.spec_decr_nat (measure := fun y : S × A × U64 => y.2.2.val) (inv := fun y => I y.1 y.2.2)
  · rintro ⟨s2, a2, o2⟩ h2
    simp only at h2
    dsimp only
    unfold untyped.reset_untyped_loop.body
    simp only [lift, bind_ok]
    refine WP.spec_bind (LawfulStore.clear_free_spec s2 _ _) fun s3 e3 => ?_
    subst e3
    refine WP.spec_bind (hset s2 o2 h2) fun s4 h4 => ?_
    split
    · rename_i h0
      subst h0
      exact (WP.spec_ok _).2 (hdone s4 a2 h4)
    rename_i hne
    refine WP.spec_bind (P0.obj.Slot.cap.p0 st x s4 LawfulStore.total) fun c _ => ?_
    refine WP.spec_bind (P0.untyped.as_untyped.p0 c) fun o _ => ?_
    refine p0_if _ _ _ _ (fun _ => (WP.spec_ok _).2 (hpre s4 a2 o2 h4)) (fun _ => ?_)
    refine WP.spec_bind (hpp s4 a2 o2 h4 hne) ?_
    rintro ⟨r, s5, a5⟩ ⟨h5, q5⟩
    simp only at h5 q5
    try simp only [uncurry_apply_pair]
    rcases r with ⟨⟩ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok]
      have hne' : o2.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by simpa using h))
      have hc : untyped.RESET_CHUNK.val = 65536 := by simp [untyped.RESET_CHUNK]
      refine ⟨h5 rfl, ?_⟩
      simp only [P0.saturating_sub_u64_val, hc]
      omega
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      exact (WP.spec_ok _).2 (q5 e rfl)
  · exact h

/-! ## The reset's frame from its start -/

/-- **The reset's frame from its start `s0`** (module docstring). -/
def RstF (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (x : U64) (s0 s : S) : Prop :=
  L.ksb s = L.ksb s0 ∧ L.cpu s = L.cpu s0 ∧ (∀ y ∈ OS, y ≠ x → capA st s y = capA st s0 y) ∧
    ∀ y ∈ OS, L.mem s (wa y 16#u64) = L.mem s0 (wa y 16#u64) ∧ L.mem s (wa y 24#u64) = L.mem s0 (wa y 24#u64)

theorem RstF.refl (s : S) {x : U64} : RstF st OS x s s :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Along a step keeping every `OS` word. -/
theorem RstF.keepO {x : U64} {s0 s s' : S} (h : RstF st OS x s0 s) (k : OSKeep st OS s s')
    (hk : L.ksb s' = L.ksb s) (hc : L.cpu s' = L.cpu s) : RstF st OS x s0 s' :=
  ⟨hk.trans h.1, hc.trans h.2.1, fun y hy hyx => (k.capA hy).trans (h.2.2.1 y hy hyx),
    fun y hy => ⟨(k y hy).2.2.1.trans (h.2.2.2 y hy).1, (k y hy).2.2.2.trans (h.2.2.2 y hy).2⟩⟩

/-- Along the two-word rewrite of `x`. -/
theorem RstF.wr2 (hO : OSOK T Ω Sg OS) {x : U64} (hx : x ∈ OS) {s0 s : S} (h : RstF st OS x s0 s) (w0 w1 : U64) :
    RstF st OS x s0 (L.wr (L.wr s x w0) (wa x 8#u64) w1) := by
  refine ⟨by simp only [LawfulStore.ksb_wr]; exact h.1, by simp only [LawfulStore.cpu_wr]; exact h.2.1,
    fun y hy hyx => (capA_wr2_other hO hx hy hyx).trans (h.2.2.1 y hy hyx), fun y hy => ?_⟩
  have e := set_cap_links (st := st) (s := s) (w0 := w0) (w1 := w1) hO hx y hy
  exact ⟨e.1.trans (h.2.2.2 y hy).1, e.2.trans (h.2.2.2 y hy).2⟩

/-- **Every RAM untyped region of the frame's slots misses the state block and the nodes at the start** (the slot's
region the same, `KsOffA` at the start). -/
theorem RstF.region {OS' : Set U64} (hs : OS' ⊆ OS) {s0 s : S} (hK : KsOffA st Cs OS s0) {x p b i i' : U64}
    {d : Bool} (hcx : capA st s0 x = .Untyped p b i d) (hcx' : capA st s x = .Untyped p b i' d)
    (hk : ∀ y ∈ OS', y ≠ x → capA st s y = capA st s0 y) :
    ∀ y ∈ OS', ∀ p' b' i'', capA st s y = .Untyped p' b' i'' false →
      RegionOffNodes st Cs s0 p'.val (p'.val + 2 ^ b'.val) := by
  intro y hy p' b' i'' hc
  by_cases e : y = x
  · rw [e, hcx'] at hc
    injection hc with c1 c2 c3 c4
    subst c1 c2 c4
    exact hK x (e ▸ hs hy) p b i hcx
  · rw [hk y hy e] at hc
    exact hK y (hs hy) p' b' i'' hc

/-! ## Transfers with one `Untyped` cap rewritten -/

/-- **Coverage by `R` over `OS` shrunk by null slots** (`reset_startS`'s argument for any `R` no `Null` satisfies). -/
theorem CoverR.sub {R : capability.Cap → U64 → Prop} (hR0 : ∀ y, ¬ R .Null y) {OS' : Set U64} {s : S}
    (h : CoverR R st OS s) (hs : OS' ⊆ OS) (hn : ∀ x ∈ OS, x ∉ OS' → capA st s x = .Null) : CoverR R st OS' s := by
  intro y hy hI hny
  obtain ⟨z, hz, hc⟩ := h y (hs hy) hI hny
  by_cases hzO : z ∈ OS'
  · exact ⟨z, hzO, hc⟩
  · rw [hn z hz hzO] at hc; exact (hR0 y hc).elim

/-- **Coverage with every cap but an `Untyped` at `x` kept** (no untyped cap covers). -/
theorem CoverR.recapU {R : capability.Cap → U64 → Prop} (hR : ∀ c y, R c y → isUtA c = false) {s s' : S}
    {x : U64} (h : CoverR R st OS s) (hx : isUtA (capA st s x) = true)
    (hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) (hks : L.ksb s' = L.ksb s) : CoverR R st OS s' := by
  intro y hy hI hn
  have hn0 : capA st s y ≠ .Null := by
    by_cases e : y = x
    · rw [e]; intro h0; rw [h0] at hx; simp [isUtA] at hx
    · rwa [← hk y hy e]
  obtain ⟨z, hz, hc⟩ := h y hy (hks ▸ hI) hn0
  have hzx : z ≠ x := fun e => by rw [e] at hc; have := hR _ _ hc; rw [hx] at this; cases this
  exact ⟨z, hz, by rw [hk z hz hzx]; exact hc⟩

theorem ZombiesFinal.sub {OS' : Set U64} {s : S} (h : ZombiesFinal st OS s) (hs : OS' ⊆ OS) :
    ZombiesFinal st OS' s :=
  fun z hz p t n hc y hy hyz hky => h z (hs hz) p t n hc y (hs hy) hyz hky

/-- **`ZombiesFinal` with every cap but an `Untyped` at `x` kept.** -/
theorem ZombiesFinal.recapU {s s' : S} {x : U64} (h : ZombiesFinal st OS s) (hx' : isUtA (capA st s' x) = true)
    (hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) : ZombiesFinal st OS s' := by
  intro z hz p t n hcz y hy hyz hky
  have hzx : z ≠ x := fun e => by rw [← e, hcz] at hx'; simp [isUtA] at hx'
  have hyx : y ≠ x := fun e => by rw [e] at hky; have := hky.2.1; rw [hx'] at this; cases this
  rw [hk z hz hzx] at hcz
  rw [hk y hy hyx] at hky ⊢
  exact h z hz p t n hcz y hy hyz hky

/-- **`UtRev` with every cap but an `Untyped` at `x` kept, the revocable words kept.** -/
theorem UtRev.recapU {s s' : S} {x : U64} (h : UtRev st OS s) (hx : isUtA (capA st s x) = true)
    (hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y)
    (hl : ∀ y ∈ OS, L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) : UtRev st OS s' := by
  intro u hu hc
  rw [revocable_congr (hl u hu)]
  by_cases e : u = x
  · rw [e] at hu ⊢; exact h x hu hx
  · rw [hk u hu e] at hc; exact h u hu hc

/-- **`MdbLk` over `OS` shrunk by null slots** (the ghost kept; `MdbST.sub`'s argument). -/
theorem MdbLk.sub {OS' : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s) (hs : OS' ⊆ OS)
    (hn : ∀ x ∈ OS, x ∉ OS' → capA st s x = .Null) : MdbLk st OS' G s := by
  refine ⟨hM.nodup, hM.ne_nil, hM.chain, hM.head, hM.last, fun x => ?_⟩
  rw [hM.members x]
  constructor
  · rintro ⟨hx, hc⟩
    by_cases h' : x ∈ OS'
    · exact ⟨h', hc⟩
    · exact absurd (hn x hx h') hc
  · rintro ⟨hx, hc⟩; exact ⟨hs hx, hc⟩

/-- **`TreeA` over `OS` shrunk by null slots** (the ghosts kept). -/
theorem TreeA.sub {OS' : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (h : TreeA st OS G par s) (hs : OS' ⊆ OS) (hn : ∀ x ∈ OS, x ∉ OS' → capA st s x = .Null) :
    TreeA st OS' G par s :=
  ⟨h.lk.sub hs hn, h.tree, h.ut.shrink hs⟩

/-! ## `UtZeroA` along the loop -/

/-- **Zeroing keeps `UtZeroA`** (caps kept). -/
theorem UtZeroA.zr {s : S} (h : UtZeroA st OS s) {a n : U64} (ha : Aligned a) (hn : n.val % 8 = 0)
    (hw : a.val + n.val ≤ 2 ^ 64) (k : OSKeep st OS s (L.zr s a n)) : UtZeroA st OS (L.zr s a n) := by
  intro u hu p b i hc w hw' h1 h2
  rw [k.capA hu] at hc
  rw [L.mem_zr _ _ _ _ ha hn hw hw']
  split
  · rfl
  · exact h u hu p b i hc w hw' h1 h2

/-- **The slot's free index lowered in place** (module docstring): its new free part reads 0, its words lie off the
region and (`capw_off` at the start) off every other RAM free part. -/
theorem UtZeroA.lowerW (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {s0 s : S} (hV : ValidUntypedA st H OS s0)
    (h : UtZeroA st OS s) {x p b i' : U64} {d : Bool} (hx : x ∈ OS)
    (hk : ∀ y ∈ OS, y ≠ x → capA st s y = capA st s0 y) (hxo : x.val + 32 ≤ p.val ∨ p.val + 2 ^ b.val ≤ x.val)
    (hZ : d = false → ∀ a : U64, Aligned a → p.val + i'.val ≤ a.val → a.val < p.val + 2 ^ b.val →
      L.mem s a = 0#u64)
    {w0 w1 : U64} (hd : capability.Cap.decode w0 w1 = ok (.Untyped p b i' d)) :
    UtZeroA st OS (L.wr (L.wr s x w0) (wa x 8#u64) w1) := by
  intro u hu p' b' i'' hcu a ha h1 h2
  have a0 := hO.al0 hx
  have a8 := hO.al hx (k := 8#u64) (by simp) (by simp)
  have v8 : (wa x 8#u64).val = x.val + 8 := wv (hO.fit x hx) (by simp)
  by_cases e : u = x
  · rw [e, capA_wr2_self hO hx hd] at hcu
    injection hcu with c1 c2 c3 c4
    subst c1 c2 c3 c4
    rw [L.mem_wr_ne a8 ha (by omega), L.mem_wr_ne a0 ha (by omega)]
    exact hZ rfl a ha h1 h2
  · rw [capA_wr2_other hO hx hu e] at hcu
    have hc0 : capA st s0 u = .Untyped p' b' i'' false := by rw [← hk u hu e]; exact hcu
    have g0 := capw_off hH hV hu hc0 (hO.cw0 hx)
    have g8 := capw_off hH hV hu hc0 (hO.cw hx (k := 8#u64) (by simp) (by simp))
    rw [v8] at g8
    rw [L.mem_wr_ne a8 ha (by omega), L.mem_wr_ne a0 ha (by omega)]
    exact h u hu p' b' i'' hcu a ha h1 h2

/-! ## The bundle at an exit -/

set_option maxHeartbeats 1000000 in
/-- **The bundle over the shrunk sets at any state of the reset's frame** (module docstring). -/
theorem RstF.bn (hO : OSOK T Ω Sg OS) {s0 s : S} (hSt : StZ st H Cs OS s0) (hF : FrameOK st H OS s0)
    (hCZ : CoverZ st OS s0) {x p b i i' : U64} {d : Bool} (hx : x ∈ OS) (hcx : capA st s0 x = .Untyped p b i d)
    (hnd : ∀ G par, TreeA st OS G par s0 → ∀ y, ¬ Mdb.Desc par y x) (hRin : RegionIn H p.val (p.val + 2 ^ b.val))
    (hf : RstF st (OffR p.val (p.val + 2 ^ b.val) OS) x s0 s) (hcx' : capA st s x = .Untyped p b i' d)
    (hi' : i'.val ≤ 2 ^ b.val) (hUZ : UtZeroA st (OffR p.val (p.val + 2 ^ b.val) OS) s)
    (hNI : ∀ y ∈ OS, ¬ (y.val + 32 ≤ p.val ∨ p.val + 2 ^ b.val ≤ y.val) → ¬ IslN (L.ksb s0) y) :
    StZ st (H.drop (RegionD H p.val (p.val + 2 ^ b.val))) Cs (OffR p.val (p.val + 2 ^ b.val) OS) s ∧
      FrameOK st (H.drop (RegionD H p.val (p.val + 2 ^ b.val))) (OffR p.val (p.val + 2 ^ b.val) OS) s ∧
      CoverZ st (OffR p.val (p.val + 2 ^ b.val) OS) s := by
  obtain ⟨hA, hz, hK⟩ := hSt
  obtain ⟨hxO, hS', hR', -, -, hC', hn⟩ := reset_startS hA hx hcx hnd hNI
  obtain ⟨hS, -, hV, -, -⟩ := hA
  obtain ⟨G, par, hT, -, -⟩ := hS.tree
  have hnd' := hnd G par hT
  obtain ⟨hks, -, hk, hl⟩ := hf
  have hut0 : isUtA (capA st s0 x) = true := by rw [hcx]; rfl
  have hut : isUtA (capA st s x) = true := by rw [hcx']; rfl
  have hT' := (hT.sub OffR.sub hn).lower hxO hcx hcx' hi' hnd' hk hl
  have hM : MdbS st (OffR p.val (p.val + 2 ^ b.val) OS) s := by
    refine hS'.mdbS.alike hl (fun y hy => ?_) (fun y hy => ?_)
    · by_cases e : y = x
      · rw [e, hcx, hcx']; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · rw [hk y hy e]
    · by_cases e : y = x
      · rw [e, hcx, hcx']; exact AlikeA.ut _ _ _ _ _ _ _ _
      · rw [hk y hy e]; exact AlikeA.refl _
  refine ⟨⟨⟨MdbST.of hO.offR.nz hM ⟨G, par, hT'⟩, hR'.recapU hut0 hk (fun y hy => (hl y hy).2),
    ValidUntypedA.reset hV OffR.sub hcx' hk, hUZ, CoverR.recapU (R := CovBy) (fun _ _ h => h.ut) hC' hut0 hk hks⟩,
    ((hz.sub OffR.sub).recapU hut hk), fun u hu p' b' i'' hc => ?_⟩,
    hF.reset hT.ut hx hcx hnd' hRin OffR.sub hcx' hk,
    CoverR.recapU (R := CovZ) (fun _ _ h => h.ut) (CoverR.sub CovZ.null hCZ OffR.sub hn) hut0 hk hks⟩
  have g := RstF.region (OS := OS) OffR.sub hK hcx hcx' hk u hu p' b' i'' hc
  unfold RegionOffNodes LawfulStore.nodeBase at g ⊢
  rw [hks]; exact g

/-! ## The steps -/

set_option maxHeartbeats 1000000 in
/-- **The slot's rewrite with a lower free index** (module docstring). -/
theorem rst_set (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {s0 s : S} (hV : ValidUntypedA st H OS s0)
    {x p sb i off : U64} {d : Bool} (hx : x ∈ OffR p.val (p.val + 2 ^ sb.val) OS)
    (hf : RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s0 s) (hcx : capA st s x = .Untyped p sb i d)
    (hUZ : UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s)
    (hZ : d = false → ∀ a : U64, Aligned a → p.val + off.val ≤ a.val → a.val < p.val + 2 ^ sb.val →
      L.mem s a = 0#u64) :
    obj.Slot.set_cap st x s (.Untyped p sb off d) ⦃ s' => RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s0 s' ∧
      capA st s' x = .Untyped p sb off d ∧ UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s' ⦄ := by
  have hO' : OSOK H.tcbs H.omega Sg (OffR p.val (p.val + 2 ^ sb.val) OS) := hO.offR
  have wf : CapRt.EncWf (.Untyped p sb off d) := by
    have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
    have e' : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Untyped p sb i d := hcx
    rw [e'] at w; exact w
  obtain ⟨w0, w1, he, hd⟩ := CapRt.decode_encode _ wf
  rw [set_cap_eq he, WP.spec_ok]
  exact ⟨hf.wr2 hO' hx w0 w1, capA_wr2_self hO' hx hd,
    UtZeroA.lowerW hH hO' (hV.sub OffR.sub) hUZ hx hf.2.2.1 hx.2 hZ hd⟩

set_option maxHeartbeats 1000000 in
/-- **A chunk: clear `[c, c + n)` (`c = p + off`), then rewrite the slot with free index `off`** (module docstring). -/
theorem rst_clrset (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {s0 s : S} (hV : ValidUntypedA st H OS s0)
    {x p sb i off c n : U64} (hx : x ∈ OffR p.val (p.val + 2 ^ sb.val) OS)
    (hf : RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s0 s) (hcx : capA st s x = .Untyped p sb i false)
    (hUZ : UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s) (hc : Aligned c) (hcv : c.val = p.val + off.val)
    (hn : n.val % 8 = 0) (hon : off.val + n.val ≤ 2 ^ sb.val) (hi : i.val ≤ off.val + n.val)
    (hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64) :
    obj.Slot.set_cap st x (L.zr s c n) (.Untyped p sb off false) ⦃ s' =>
      RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s0 s' ∧ capA st s' x = .Untyped p sb off false ∧
        UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s' ⦄ := by
  have hw : WritesIn st s (L.zr s c n) (fun b => c.val ≤ b.val ∧ b.val < c.val + n.val) :=
    writesIn_zr' hc hn (by omega)
  have k : OSKeep st (OffR p.val (p.val + 2 ^ sb.val) OS) s (L.zr s c n) :=
    OSKeep.clearR hO hw fun b hb => by omega
  refine rst_set hH hO hV hx (hf.keepO k (L.ksb_zr _ _ _) (L.cpu_zr _ _ _)) (by rw [k.capA hx]; exact hcx)
    (hUZ.zr hc hn (by omega) k) fun _ a ha h1 h2 => ?_
  by_cases hlt : a.val < c.val + n.val
  · exact LawfulStore.mem_zr_in hc hn (by omega) ha ⟨by omega, hlt⟩
  · rw [LawfulStore.mem_zr_out hc hn (by omega) ha (Or.inr (by omega))]
    exact hUZ x hx p sb i hcx a ha (by omega) h2

set_option maxHeartbeats 1000000 in
/-- **A preemption point keeps the reset's frame and `UtZeroA`** (module docstring): its words are no `OS` slot word
and lie off every RAM untyped region. -/
theorem rst_pp {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega Sg OS)
    {s0 s : S} {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q0 : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hW : WuApart OS (L.ksb s0))
    (hK : KsOffA st Cs OS s0) {OS' : Set U64} (hs : OS' ⊆ OS) {x p b i i' : U64} {d : Bool}
    (hcx0 : capA st s0 x = .Untyped p b i d) (hcx : capA st s x = .Untyped p b i' d) (hf : RstF st OS' x s0 s)
    (hUZ : UtZeroA st OS' s) {T' Cs' Ω' Sg' Rp' Scs' Nt' Ac' : Set U64} {H' : Heap} {Z' : U64 → Nat}
    (hb : BlkOK st T' Cs' Ω' H' Sg' Rp' Scs' Nt' Z' Ac' s) (a : A) :
    sched.preemption_point st ar s a ⦃ r => OSKeep st OS' s r.2.1 ∧ RstF st OS' x s0 r.2.1 ∧
      UtZeroA st OS' r.2.1 ⦄ := by
  refine WP.spec_mono (Fl4ProofsA64.P1.sched.preemption_point.pp hA s a hb) ?_
  rintro r ⟨-, w⟩
  obtain ⟨hks, hcp, hk3, hl4⟩ := hf
  have hN := q0.nodes _ q0.cur
  have ne : ∀ o : U64, L.nodeA s o = L.nodeAt s0 (L.cpu s0) o := fun o => by
    unfold LawfulStore.nodeA; rw [hcp, nodeAt_of_ksb hks]
  have nos : ∀ y ∈ OS, ∀ k : U64, k.val < 32 → k.val % 8 = 0 → ¬ PPW st s (wa y k) := by
    intro y hy k hk h8 hp
    have hcw := hO.cw hy hk h8
    have hv : (wa y k).val = y.val + k.val := wv (hO.fit y hy) hk
    rcases hp with e | e | e
    · rw [hks] at e; exact hW y hy ⟨by rw [← e, hv]; omega, by rw [← e, hv]; omega⟩
    · rw [ne] at e
      exact capw_ne_node q0 hcw q0.cur (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) e
    · rw [ne] at e
      exact capw_ne_node q0 hcw q0.cur (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) e
  have k : OSKeep st OS' s r.2.1 := fun y hy => by
    have m := fun (k : U64) (hk : k.val < 32) (h8 : k.val % 8 = 0) =>
      w.2.2 _ (hO.al (hs hy) hk h8) (nos y (hs hy) k hk h8)
    have m0 := m 0#u64 (by simp) (by simp)
    rw [SFF.wadd0'] at m0
    exact ⟨m0, m 8#u64 (by simp) (by simp), m 16#u64 (by simp) (by simp), m 24#u64 (by simp) (by simp)⟩
  have hf' : RstF st OS' x s0 s := ⟨hks, hcp, hk3, hl4⟩
  refine ⟨k, hf'.keepO k w.1 w.2.1, hUZ.writes w (fun y0 hy0 p' b' i'' hc w' hw' => ?_) (UBm.keepO k)⟩
  have g := RstF.region hs hK hcx0 hcx hf'.2.2.1 y0 hy0 p' b' i'' hc
  unfold RegionOffNodes at g
  rcases hw' with e | e | e
  · rw [e, hks, ks_val q0 (o := layout.ks.WORK_UNITS) (by simp [layout.ks.WORK_UNITS])]
    have : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
    rcases g.2 with g | g
    · left; omega
    · right; omega
  · rw [e, ne, nodeAt_val hN (by simp [layout.node.CUR_TIME])]
    have : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]
    rcases g.1 _ q0.cur with g | g
    · left; omega
    · right; omega
  · rw [e, ne, nodeAt_val hN (by simp [layout.node.CONSUMED])]
    have : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
    rcases g.1 _ q0.cur with g | g
    · left; omega
    · right; omega

/-! ## The top -/

section arch
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`untyped::reset_untyped` keeps `StZ ∧ FrameOK ∧ CoverZ`** over the shrunk sets at every exit (module
docstring): the slot then holds its untyped with some free index `i` (`0` on `Ok`), every byte of `[i, 2^b)` reading
0 for RAM (`UtZeroA`). -/
theorem untyped.reset_untyped.stZFC (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {Ac : Set U64} {s : S}
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {x p sb fi : U64} {dev : Bool} (hxs : CapSlotW H.tcbs H.omega H.frame x)
    (hRk : ResetOK st H Cs s x p sb fi dev) (hSt : StZ st H Cs OS s) (hF : FrameOK st H OS s)
    (hCZ : CoverZ st OS s) (hx : x ∈ OS) (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y x)
    (hRin : RegionIn H p.val (p.val + 2 ^ sb.val)) (hW : WuApart OS (L.ksb s)) (a : A) :
    untyped.reset_untyped st ar s a x ⦃ r =>
      (StZ st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
        FrameOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
        CoverZ st (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1) ∧
      ∃ i : U64, capA st r.2.1 x = .Untyped p sb i dev ∧ (r.1 = .Ok () → i = 0#u64) ⦄ := by
  obtain ⟨hcap, hpal, hfit, P, hnode, hfi, hsb4, hsb64⟩ := hRk
  have hcx : capA st s x = .Untyped p sb fi dev := okinj ((capA_eq s x).symm.trans hcap)
  have q0 := hb.1.choose_spec.choose_spec
  have hNI := not_islN_region (OS := OS) q0 hnode
  obtain ⟨hxO, -, -, -, hUZ0, -, -⟩ := reset_startS hSt.1 hx hcx hnd hNI
  have hV0 := hSt.1.2.2.1
  have EX := fun (s' : S) (i' : U64) hf hc hi hz =>
    RstF.bn hO hSt hF hCZ hx hcx hnd hRin (s := s') (i' := i') hf hc hi hz hNI
  have hcn : untyped.RESET_CHUNK.val = 65536 := by simp [untyped.RESET_CHUNK]
  have hdv : 8 ∣ 2 ^ sb.val := by
    have : 2 ^ sb.val = 2 ^ 3 * 2 ^ (sb.val - 3) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
  have hp8 : p.val % 8 = 0 := by have := Nat.mod_mod_of_dvd p.val hdv; omega
  unfold untyped.reset_untyped
  rw [hcap]
  simp only [bind_ok, untyped.as_untyped]
  split
  · rename_i h0
    exact (WP.spec_ok _).2 ⟨EX s fi (RstF.refl s) hcx hfi hUZ0, fi, hcx, fun _ => h0⟩
  split
  · rename_i hd
    subst hd
    simp only [↓reduceIte, bind_ok]
    refine WP.spec_bind (rst_set hH hO hV0 hxO (RstF.refl s) hcx hUZ0 (off := 0#u64) fun h => by cases h)
      fun s2 h2 => ?_
    exact (WP.spec_ok _).2 ⟨EX s2 0#u64 h2.1 h2.2.1 (by simp) h2.2.2, 0#u64, h2.2.1, fun _ => rfl⟩
  rename_i hd
  have hd' : dev = false := by simpa using hd
  subst hd'
  split
  · simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun s1 => ∃ n : U64, n.val = 2 ^ sb.val ∧ s1 = L.zr s p n)
      (WP.spec_bind (shl1_val (x := sb) hsb64) fun n hn =>
        WP.spec_mono (LawfulStore.clear_free_spec s p n) fun s1 e1 => ⟨n, hn, e1⟩) ?_
    rintro s1 ⟨n, hn, rfl⟩
    refine WP.spec_bind (rst_clrset hH hO hV0 hxO (RstF.refl s) hcx hUZ0 (off := 0#u64) hp8 (by simp)
      (by rw [hn]; exact Nat.mod_eq_zero_of_dvd hdv) (by simp [hn]) (by simp [hn]; omega) hfit) fun s2 h2 => ?_
    exact (WP.spec_ok _).2 ⟨EX s2 0#u64 h2.1 h2.2.1 (by simp) h2.2.2, 0#u64, h2.2.1, fun _ => rfl⟩
  rename_i hfi0 hsmall
  have hsb16 : 16 ≤ sb.val := by
    have : ¬ sb.val < 16 := fun h => hsmall (by simpa [untyped.RESET_CHUNK_BITS] using h)
    omega
  have hfi0' : fi.val ≠ 0 := fun h => hfi0 (UScalar.eq_of_val_eq (by simpa using h))
  obtain ⟨kc, hkc⟩ : 65536 ∣ 2 ^ sb.val := by
    have : 2 ^ sb.val = 2 ^ 16 * 2 ^ (sb.val - 16) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have h1 : i1 = 65535#u64 := UScalar.eq_of_val_eq (by simp [untyped.RESET_CHUNK] at hi1; simpa using hi1)
  subst h1
  have hoV := mask_chunk_div i
  refine WP.spec_mono (untyped.reset_untyped_loop.loopR (st := st) (ar := ar) (x := x) (p := p) (sb := sb) (dev := false)
    (fun s' o => RInv st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s s' ∧
      RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s s' ∧ UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s' ∧
      (∃ j : U64, capA st s' x = .Untyped p sb j false ∧ j.val ≤ o.val + 65536) ∧ o.val % 65536 = 0 ∧
      o.val + 65536 ≤ 2 ^ sb.val)
    (fun s' o => RInv st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s s' ∧
      RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s s' ∧ UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s' ∧
      capA st s' x = .Untyped p sb o false ∧ o.val % 65536 = 0 ∧ o.val + 65536 ≤ 2 ^ sb.val)
    (fun r => (StZ st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
        FrameOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
        CoverZ st (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1) ∧
      ∃ i : U64, capA st r.2.1 x = .Untyped p sb i false ∧ (r.1 = .Ok () → i = 0#u64))
    ?_ ?_ ?_ ?_ a ⟨RInv.start P hb, RstF.refl s, hUZ0, ⟨fi, hcx, by rw [hoV]; omega⟩, by rw [hoV]; omega,
      by rw [hoV]; omega⟩) fun r h => ?_
  rotate_right
  · exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  · rintro s1 o ⟨I1, f1, z1, ⟨j, hj, hjo⟩, hm1, ho1⟩
    have hv : (wa p o).val = p.val + o.val := by rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
    have hal : Aligned (wa p o) := by unfold Aligned; rw [hv]; omega
    have I2 := I1.clear P.heap hnode (base := wa p o) (n := untyped.RESET_CHUNK) hal (by simp [hcn])
      (by rw [hv, hcn]; omega) (by rw [hv]; omega) (by rw [hv, hcn]; omega)
    exact WP.spec_mono (WP.spec_and (I2.setcap P hxs _) (rst_clrset hH hO hV0 hxO f1 hj z1 hal hv
      (by simp [hcn]) (by rw [hcn]; omega) (by rw [hcn]; omega) hfit))
      fun s2 ⟨r2, f2, c2, z2⟩ => ⟨r2, f2, z2, c2, hm1, ho1⟩
  · rintro s2 a2 ⟨-, f2, z2, c2, -, -⟩
    dsimp only
    exact ⟨EX s2 0#u64 f2 c2 (by simp) z2, 0#u64, c2, fun _ => rfl⟩
  · rintro s2 a2 o ⟨-, f2, z2, c2, -, ho⟩
    dsimp only
    exact ⟨EX s2 o f2 c2 (by omega) z2, o, c2, fun h => by cases h⟩
  · rintro s2 a2 o ⟨I2, f2, z2, c2, hm2, ho2⟩ hne
    obtain ⟨Ac', hb'⟩ := I2.blk
    refine WP.spec_mono (WP.spec_and (I2.pp hA P.heap a2)
      (rst_pp hA hO q0 hW hSt.2.2 OffR.sub hcx c2 f2 z2 hb' a2)) ?_
    rintro r ⟨I3, k3, f3, z3⟩
    have c3 : capA st r.2.1 x = .Untyped p sb o false := by rw [k3.capA hxO]; exact c2
    have hne' : o.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by simpa using h))
    refine ⟨fun _ => ⟨I3, f3, z3, ⟨o, c3, ?_⟩, ?_, ?_⟩,
      fun e _ => ⟨EX r.2.1 o f3 c3 (by omega) z3, o, c3, fun h => (by cases h)⟩⟩ <;>
      simp only [P0.saturating_sub_u64_val, hcn] <;> omega

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1
