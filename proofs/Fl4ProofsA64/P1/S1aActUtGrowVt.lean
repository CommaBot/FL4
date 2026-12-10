import Fl4ProofsA64.P1.S1aActUtGrow
import Fl4ProofsA64.P1.MdbSspTail

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 4): **`VcTy` over the grown heap at an Endpoint / Notification creation without a reset.**

`VcTy` reads the heap through `T` (the TCBs), `Ω` (`H.omega`), `Sg` (`H.frame`), `Scs`/`Z` (the SCs) and `UsrW`'s `H` (endpoint and notification positions). With `nt = 2 ∨ 3`
and `H1 = H` the TCBs and the SCs are those of `H`, `Ω` only grows, and the new objects (Endpoints, Notifications in the creation window, inside the hole) lie apart from
every kept object:
* `UtEnd.tcbs_en`: `H'.tcbs = H.tcbs`;
* `UtEnd.frame_en`: an `Ω` word off `H.frame` is off `H'.frame` (a new notification's frame words are in the window);
* `UtEnd.eps_en`: a word `b` of an `H.omega` object is apart (8 / 16 bytes) from every new endpoint or notification;
* **`VcTy.heap_en`**: `VcTy` at `(H, q)` gives `VcTy` at `(H', q)`, for the user words `Ub ⊆ H.omega`.
* **`VcTy.grow_en`**: with the kept `BOUND_VCPU`/`RUN_VCPU`/VCPU words (`keepTcbWords`, `keepVcpuWords`) and `S1aRtIn.sbCap`, `VcTy` at `(H, s)` gives `VcTy` at `(H', q)`.

No premise beyond the start's facts (`hub : ∀ b ∈ Ub, b ∈ H.omega` is `DelS.ub`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **An Endpoint / Notification creation without a reset keeps the TCB set.** -/
theorem UtEnd.tcbs_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) (hr1 : H1 = H) : H'.tcbs = H.tcbs := by
  ext t
  constructor
  · intro ht
    have ht' : H' t = some .tcb := ht
    rcases U.ex t .tcb ht' with h1 | ⟨-, j, -, -, hk⟩
    · exact U.sub t .tcb h1
    · have := (newKind_kind hk).1 rfl
      omega
  · intro ht
    exact U.grow t .tcb (by rw [hr1]; exact ht)

/-- **A word of `Ω` off `H.frame` is off `H'.frame`** (the new notifications' frame words are in the window, inside the hole). -/
theorem UtEnd.frame_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hr1 : H1 = H) {b : U64} (hbo : b ∈ H.omega) (hbf : b ∉ H.frame) : b ∉ H'.frame := by
  intro hf
  obtain ⟨hal, p', k', hp', hk', hin'⟩ := hf
  rcases U.ex p' k' hp' with h1 | ⟨hd, j, hj, rfl, hk⟩
  · exact hbf ⟨hal, p', k', by rw [← hr1]; exact h1, hk', hin'⟩
  · obtain ⟨-, p0, k0, hp0, -, hin0⟩ := hbo
    have hp1 : H1 p0 = some k0 := by rw [hr1]; exact hp0
    have hole := U.hole p0 k0 hp1
    have hb' := newKind_bitsA hk U.A.hn X.us64
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨e1, e2⟩ := bj_facts hj hfit
    obtain ⟨l1, l2⟩ := U.whR hd
    unfold InObj at hin0 hin'
    rw [hb'] at hin'
    omega

/-- **A word of an `Ω` object is apart from every new endpoint or notification.** -/
theorem UtEnd.eps_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hr1 : H1 = H) (hheap : HeapOK H') {b : U64} (hbo : b ∈ H.omega)
    (heps : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val) :
    ∀ e, (H' e = some .ep ∨ H' e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val := by
  intro e he
  have hk : ∃ k, (k = HKind.ep ∨ k = HKind.ntfn) ∧ H' e = some k := by
    rcases he with h | h
    · exact ⟨.ep, Or.inl rfl, h⟩
    · exact ⟨.ntfn, Or.inr rfl, h⟩
  obtain ⟨k, hkk, hek⟩ := hk
  rcases U.ex e k hek with h1 | ⟨hd, j, hj, rfl, hk'⟩
  · have h0 : H e = some k := U.sub e k h1
    exact heps e (by rcases hkk with rfl | rfl; exact Or.inl h0; exact Or.inr h0)
  · obtain ⟨hal, p0, k0, hp0, -, hin0⟩ := hbo
    have hp1 : H1 p0 = some k0 := by rw [hr1]; exact hp0
    have hole := U.hole p0 k0 hp1
    have hb' := newKind_bitsA hk' U.A.hn X.us64
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨e1, e2⟩ := bj_facts hj hfit
    obtain ⟨l1, l2⟩ := U.whR hd
    have ha := hheap.align (bjA aligned (zA nt.val us) j) k hek
    unfold InObj at hin0
    unfold Aligned at hal
    rcases hkk with rfl | rfl <;> simp only [HKind.bits] at hb' ha <;> rw [← hb'] at e1 e2 l2 <;> omega

/-- **`VcTy` over the grown heap** (module docstring). -/
theorem VcTy.heap_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 2 ∨ nt.val = 3) (hr1 : H1 = H) (hheap : HeapOK H') {Vc Ub : Set U64} {q : S}
    (hub : ∀ b ∈ Ub, b ∈ H.omega)
    (h : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub q) :
    VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Ub q := by
  have hT := U.tcbs_en hnt hr1
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  refine
    { obj := fun v hv => ?_
      bnd := fun t ht => by rw [hT] at ht; exact h.bnd t ht
      run := fun t ht => by rw [hT] at ht; exact h.run t ht
      usr := fun b hb => ?_
      buf := fun t ht hne => by rw [hT] at ht; exact h.buf t ht hne
      ks := h.ks }
  · obtain ⟨hw, h1, h2⟩ := h.obj v hv
    refine And.intro (fun o ho h8 => ?_) (And.intro (by rw [hT]; exact h1) (by rw [hT]; exact h2))
    obtain ⟨c1, c2, c3⟩ := hw o ho h8
    exact ⟨c1, Heap.omega_mono g c2, U.frame_en X hr1 c2 c3⟩
  · have u := h.usr b hb
    have hbo := hub b hb
    refine
      { out := by rw [hT]; exact u.out
        eps := U.eps_en X hr1 hheap hbo u.eps
        sg := U.frame_en X hr1 hbo u.sg
        ks := u.ks
        sc := ?_ }
    · intro c hc
      obtain ⟨hc0, hz⟩ := U.scs_en hnt hc
      rw [hz]
      exact u.sc c hc0

/-- **`VcTy` after an Endpoint / Notification creation without a reset, from the kept words**: the `VKeepO` words of the decode
(`keepTcbWords`, `keepVcpuWords`: the `BOUND_VCPU`, `RUN_VCPU` and VCPU object words; `S1aRtIn.sbCap`: the buffer slot caps) give `VcTy` at
`(H, q)` (`VcTy.keepO`), and `VcTy.heap_en` moves it to `(H', q)`. -/
theorem VcTy.grow_en {U0 Ac : Set U64} {s q : S} {ia ie : Nat} {fi : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) (hr1 : H1 = H) {Vc Ub : Set U64}
    (hvty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (hvc : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hub : ∀ b ∈ Ub, b ∈ H.omega)
    (hbnd : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hrun : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t))
    (hvcw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o)) :
    VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Ub q := by
  have k : VKeepO st H.tcbs Vc s q :=
    { ksb := E.creation.ksb
      vc := fun v hv o ho h8 _ => hvcw v hv o ho h8
      bnd := hbnd
      run := hrun
      cap := fun t ht => Or.inl (by
        have ht1 : H1 t = some .tcb := by rw [hr1]; exact ht
        have e := E.sbCap ht1 (hvc.bcov t ht)
        rw [capA_eq q (sbWordA t), capA_eq s (sbWordA t), e]) }
  exact VcTy.heap_en E.creation E.kept hnt hr1 E.heapOK hub (hvty.keepO k)

end ends

end ST
end R
end W7
end

end Fl4ProofsA64.P1
