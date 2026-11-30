/-
P1 (aarch64, gen 97): **the deletion swap over IPC-buffer positions** — step 2 of the Architect's ruling of
2026-11-29 (option (A)): the `Fp → BufS` change of the Zombie loops' domain class (QueueZombieQ's `ZQ`, QueueZombieP's
`ZP`), here the two pieces the swap and the thread tops need, before the in-place sweep.

* **`cdt.cap_swap_for_delete.jvB`**: `cap_swap_for_delete p y` of two distinct canonical slots of `D` over **any**
  slot-indexed class `Q` (`∀ z ∈ D, cap z = c → Q z c` before and after): it needs only that each moved cap is no
  frame cap or lands off `BufS T` (QueueVsWs's `cdt.swap.jvoB`) and that `Q` holds of each cap at its new slot.
  Post: `JV`, the class, `OKD`, the idle word, `ScK` and the `OS`-slot write set (so both QueueZombieP's `VsZ`
  (`vsz_cw`) and QueueZombieQ's `VsKeep` (`vsk_cw`) posts follow). QueueZombieQ's `cdt.cap_swap_for_delete.zqG` and
  QueueZombieP's `.zp` are to become its instances at `Q := ZQ''` / `ZP''`.
* **`swapB_of`** (the `ZQ''` step, pure logic): with the class `ZQ'' y c = (Zs c ∧ ∀ q, Op c q → q ∉ BufS T ∧
  y ∉ BufS T) ∨ K c` (`Zs` non-frame, `Op` = QueueZombieP's `ObjPtr`), a slot `p` holding any `ZQ''` cap and a slot
  `y` holding a `ZQ''`-`Zs` cap whose object is `p` (the remainder `Zombie p …` of the deferred round) give the four
  premises of `jvB` at `Q := ZQ''`: `y ∉ BufS T` and `p ∉ BufS T` come from the `Zombie`'s own clause, so no
  `p ∉ Fp` (no frame-position set) is read.
* **`tcb_notBufS`** (the placement fact for `Thread p`): `HeapOK H`, `p ∈ H.tcbs` ⇒ `p ∉ BufS H.tcbs` (TCBs are
  `2^12`-aligned, `t + 64` is not).

No named premise; new file, no existing statement changed.
-/
import Fl4ProofsA64.P1.QueueVsWs
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

section zb
variable {OS Vc Ub D : Set U64}

set_option maxHeartbeats 4000000 in
/-- **`cap_swap_for_delete` of two slots of `D` over a slot-indexed class `Q`** (module docstring). -/
theorem cdt.cap_swap_for_delete.jvB (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS)
    (hDC : DCan D) {s0 s : S} {kb' : U64} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    {Q : U64 → capability.Cap → Prop} (hD : ∀ z ∈ D, ∀ c, obj.Slot.cap st z s = ok c → Q z c) {p y : U64}
    (hp : p ∈ D) (hy : y ∈ D) (hne : p ≠ y)
    (hpy : ∀ c1 c2, obj.Slot.cap st p s = ok c1 → obj.Slot.cap st y s = ok c2 →
      (NoFrame c1 ∨ y ∉ BufS T) ∧ (NoFrame c2 ∨ p ∉ BufS T) ∧ Q p c2 ∧ Q y c1) :
    cdt.cap_swap_for_delete st s p y ⦃ s' => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s' ∧
      (∀ z ∈ D, ∀ c, obj.Slot.cap st z s' = ok c → Q z c) ∧ OKD st OS D kb' s s' ∧ L.idleW s' = L.idleW s ∧
      ScK st T s s' ∧ WritesIn st s s' (W7.CapW T {b | InOS OS b} ∅) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · rename_i he; exfalso; apply hne; simpa using he
  obtain ⟨c1, hc1⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st p s hS)
  obtain ⟨c2, hc2⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st y s hS)
  rw [hc1, bind_ok, hc2, bind_ok]
  obtain ⟨f1, f2, q2, q1⟩ := hpy c1 c2 hc1 hc2
  refine WP.spec_mono (cdt.swap.jvoB hO hV h (hDO hp) (hDO hy) hne (hDC p hp) (hDC y hy) hc1 hc2 f1 f2) ?_
  rintro s' ⟨⟨⟨h', e1, e2, ek⟩, w⟩, o⟩
  refine ⟨h', fun z hz c hc => ?_,
    fun z hz hzD => Or.inl (ek z hz (fun e => hzD (e ▸ hp)) (fun e => hzD (e ▸ hy))), JV.idle_cw h w,
    JV.sik_cw h w, o⟩
  by_cases e1' : z = p
  · subst e1'; rw [e1] at hc; rw [← okinj hc]; exact q2
  · by_cases e2' : z = y
    · subst e2'; rw [e2] at hc; rw [← okinj hc]; exact q1
    · rw [ek z (hDO hz) e1' e2'] at hc; exact hD z hz c hc

/-- **The `ZQ''` swap step** (module docstring): the premises of `cdt.cap_swap_for_delete.jvB` at
`Q := fun z c => (Zs c ∧ ∀ q, Op c q → q ∉ BufS T ∧ z ∉ BufS T) ∨ K c`, for a slot `p` holding any such cap and a slot
`y` holding a non-frame `Zs` cap whose object is `p`. -/
theorem swapB_of {Zs K : capability.Cap → Prop} {Op : capability.Cap → U64 → Prop}
    (hnf : ∀ c, Zs c → NoFrame c) {p y : U64} {c1 c2 : capability.Cap}
    (h1 : (Zs c1 ∧ ∀ q, Op c1 q → q ∉ BufS T ∧ p ∉ BufS T) ∨ K c1)
    (h2 : Zs c2 ∧ ∀ q, Op c2 q → q ∉ BufS T ∧ y ∉ BufS T) (hp2 : Op c2 p) :
    (NoFrame c1 ∨ y ∉ BufS T) ∧ (NoFrame c2 ∨ p ∉ BufS T) ∧
      ((Zs c2 ∧ ∀ q, Op c2 q → q ∉ BufS T ∧ p ∉ BufS T) ∨ K c2) ∧
      ((Zs c1 ∧ ∀ q, Op c1 q → q ∉ BufS T ∧ y ∉ BufS T) ∨ K c1) := by
  obtain ⟨hpB, hyB⟩ := h2.2 p hp2
  refine ⟨Or.inr hyB, Or.inl (hnf c2 h2.1), Or.inl ⟨h2.1, fun q hq => ⟨(h2.2 q hq).1, hpB⟩⟩, ?_⟩
  rcases h1 with ⟨z1, o1⟩ | k1
  · exact Or.inl ⟨z1, fun q hq => ⟨(o1 q hq).1, hyB⟩⟩
  · exact Or.inr k1

end zb

/-- **A TCB is no IPC-buffer slot** (module docstring): TCBs are `2^12`-aligned, `t + 64` is not. -/
theorem tcb_notBufS (hH : HeapOK H) {p : U64} (hp : p ∈ H.tcbs) : p ∉ BufS H.tcbs := by
  rintro ⟨t, ht, e⟩
  have a1 := hH.align p .tcb hp
  have a2 := hH.align t .tcb ht
  rw [sbWordA_eq] at e
  have ev : (t.val + 64) % 2 ^ 64 = p.val := by
    have := congrArg UScalar.val e
    first
    | simpa [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits] using this
    | (simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits] at this; omega)
  simp only [HKind.bits] at a1 a2
  omega

end ST
end R
end W7

end

end Fl4ProofsA64.P1
