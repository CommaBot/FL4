/-
P1 (aarch64, gen 134): **`UserOffUt` and `NtOffU` across `untyped::decode`** (Architect ruling of gen 134, item 2:
the `Ub`-compatible free-region form; crates/fl4-core/src/untyped.rs).

* **`UserOffUt st OS U s`** (ruled case fact): (i) the user words are off every RAM untyped's free region
  `[ptr + free_index, ptr + 2^size_bits)`; (ii) off the full region of a RAM untyped with no CDT children
  (`¬ InU … (NxA u)`, what `cdt.ensure_no_children.out` gives).
  Derivation of (ii) checked first (the ruling): it does **not** derive. A64 P1's CDT containment
  (MdbUt's `UtRangeOrd`, `FreeFresh`, `ensure_no_children.noKey`) covers `RngKeyA` caps only, which exclude frames
  (`isFrA`); `UbFr` / `FrameOK` put a user word in a live frame cap's heap object, and nothing ties a frame cap
  (or its object) to an untyped's CDT subtree; for a general `U` no fact relates `U` to untypeds at all. So both
  clauses are case facts (the ruled form).
* **`UserOffUt.noCh`**: at a childless RAM untyped (`ensure_no_children` = Ok) the user words are off its full region
  (also MakePool's "user words off the new ASID pool", `PlaceA.poolU`).
* **`UtEnd.ntOffU`**: `NtOffU` at a creation's end (MdbLiveU's `sysLY` hands over `UtArgs`): kept objects by the
  decode's `NtOffU`; a new notification lies in `[aligned, aligned + win·2^z) ⊆ [p + (reset ? 0 : fi), p + 2^sb)`
  (`UtArgs.arithA`, `CrtA.aw`, `bj_facts`): without a reset (i), with a reset (`ensure_no_children` = Ok) (ii).
* Tops **`untyped.decode.ntOffU`** / **`syscall.decode_invocation.untyped_ntOffU`**.
* (gen 134 finding) **`vrOK_heapKsOff_false`**: `VrOK H.omega …` at the state block `kb` (the decode's / `DelIn`'s
  `hvr`) and `HeapKsOff H kb` (`PlaceA.ks`, gen 132) contradict each other: `VrOK.om` puts the ASID-table words
  (inside `[kb, kb + 788736)`) into `H.omega`, i.e. inside a heap object.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `untyped.decode.s1a`). Case facts: **`UserOffUt`**
(ruled, gen 134 item 2), S1aPlace's `NtOffU` (ruled gen 132).
-/
import Fl4ProofsA64.P1.S1aRetype
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **[case fact, ruled 2026-11-30 01:52Z, gen 134 item 2] `UserOffUt`**: the user words `U` are off every RAM
untyped's free region, and off the full region of a RAM untyped with no CDT children (module docstring). -/
def UserOffUt (st : machine.Store S) [L : LawfulStore st] (OS U : Set U64) (s : S) : Prop :=
  (∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false → ∀ w ∈ U,
    ¬ (p.val + i.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val)) ∧
  (∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false → ¬ InU st OS s (.Untyped p b i false) (NxA st s u) →
    ∀ w ∈ U, ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val))

/-- **At a childless RAM untyped the user words are off its full region** (`ensure_no_children` = Ok; MdbUt's
`ensure_no_children.out` with the slot's revocability `UtRev`). -/
theorem UserOffUt.noCh {T Ω Sg U : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (h : UserOffUt st OS U s)
    (hR : UtRev st OS s) {u p b i : U64} (hu : u ∈ OS) (hc : capA st s u = .Untyped p b i false)
    (he : cdt.ensure_no_children st s u = ok (core.result.Result.Ok ())) :
    ∀ w ∈ U, ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val) :=
  h.2 u hu p b i hc (cdt.ensure_no_children.out hO hc (hR u hu (by rw [hc]; rfl)) he)

section ends
variable {s0 s1 s' : S} {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap}
  {OS1 : Set U64} {lo hi : Nat}

/-- **`NtOffU` at a creation's end** (module docstring). -/
theorem UtEnd.ntOffU {Sg U : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev)
    (E : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hY : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hUO : UserOffUt st OS U s0) (h : NtOffU H U) : NtOffU H' U := by
  intro b hb q hq hin
  rcases E.ex q .ntfn hq with h1 | ⟨hd, j, hj, rfl, hk⟩
  · exact h b hb q (E.sub q _ h1) hin
  subst hd
  have hk6 := newKind_bitsA hk E.A.hn X.us64
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans E.A.aw E.A.pf
  obtain ⟨e1, e2⟩ := bj_facts hj hfit
  have hw : 64 ≤ 2 ^ (zA nt.val us).val := by rw [← hk6]; simp [HKind.bits]
  have g3 := E.A.aw
  have g4 := E.A.pa
  obtain ⟨i1, i2⟩ := hin
  rcases hY with h0 | ⟨reset, hU⟩
  · omega
  cases reset
  · obtain ⟨-, -, -, hA0, -⟩ := UtArgs.arithA R.ty R.ext R.cap R.utv hU
    rw [if_neg (by simp)] at hA0
    exact hUO.1 slot R.src p sb fi R.cap b hb ⟨by omega, by omega⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hrs, -⟩ := id hU
    obtain ⟨v, he⟩ := hrs.1 rfl
    cases v
    exact hUO.noCh R.os R.stz.1.2.1 R.src R.cap he b hb ⟨by omega, by omega⟩

end ends

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` keeps `SysL` and carries `NtOffU`** under `UserOffUt` (module docstring; MdbLiveU's `sysLY`). -/
theorem untyped.decode.ntOffU (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) {Uw : Set U64} (hUO : UserOffUt st OS Uw s0) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (NtOffU H Uw → NtOffU H' Uw) ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  exact untyped.decode.sysLY hA D P B hcap hfm a lbl len buf (fun H' _ _ => NtOffU H Uw → NtOffU H' Uw) id
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X hY => fun h => E.ntOffU R X hY hUO h

/-- **The untyped arm of `decode_invocation` carries `NtOffU`** under `UserOffUt`. -/
theorem syscall.decode_invocation.untyped_ntOffU (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) {Uw : Set U64} (hUO : UserOffUt st OS Uw s0) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (NtOffU H Uw → NtOffU H' Uw) ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.ntOffU hA D P B hcap hfm a lbl len buf hUO

end top

/-! ## Finding (gen 134): `HeapKsOff` contradicts `VrOK` at the heap's `Ω` -/

/-- (gen 134 finding) **`VrOK` over `H.omega` and `HeapKsOff H kb` cannot both hold** (with the block in range):
`VrOK.om` puts the ASID-table words (`AsW kb`, offsets 772352..773376 of the state block) into `H.omega`, i.e. inside
a heap object, which `HeapKsOff` (`PlaceA.ks`) keeps off `[kb, kb + 788736)`. Every lemma taking `DelIn`'s / the
decode's `VrOK H.omega …` together with `HeapKsOff` is vacuous. -/
theorem vrOK_heapKsOff_false {Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {kb : U64}
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub kb Pt) (hks : HeapKsOff H kb) (hkw : kb.val + 788736 ≤ 2 ^ 64) : False := by
  obtain ⟨-, p, k, hp, -, hin⟩ := hvr.om _ (Or.inr (asW_at kb 0#u64))
  have h1 := (AtOff.v 0#u64).1
  have h2 := (AtOff.v 0#u64).2.1
  have hv : (wa kb (AtOff 0#u64)).val = kb.val + (AtOff 0#u64).val := wadd_val (by omega)
  obtain ⟨i1, i2⟩ := hin
  rcases hks p k hp with h | h <;> omega

end ST
end R
end W7

end

end Fl4ProofsA64.P1
