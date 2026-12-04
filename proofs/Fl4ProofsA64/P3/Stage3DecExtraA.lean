/-
P3 (aarch64, A64-P3 Stage-3 T3 item G3, part 4): **`DecPre.extra` under the narrowed `NodeW`** (record edit #6,
item 10: `NodeW` excludes `IDLE_THREAD`).

* `JStage3A.offNode`: an `Ω` word or a TCB low word is no word of the current core's node (`out_ne_node`,
  `W7.tlow_ne_node`);
* `JStage3A.slot_keepNode`: a `NodeW` step keeps every `OS` slot's cap (its words are `CapW` words, `OSOK.slot`);
* `JStage3A.idle_keepNode`: it keeps the idle-thread word (`IDLE_THREAD`, offset 8, is no `NodeW` word);
* `JStage3A.scTcb_keepNode`: it keeps every SC's `TCB` word (an `Ω` word of the SC object);
* **`JStage3A.decExtra`**: `DecPre.extra` for extra caps in `OS` slots (the decode site's lookup results), from
  `JStage3A.capOK` at the decode state;
* **`JStage3EntryA.decPreA`**: `DecPre` at the decode site with `extra` discharged (the G4 facts remain hypotheses
  until `JSyscallA` lands on this branch).

Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3SysPlaceA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section rows
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- An `Ω` word or a TCB low word is no current-node word. -/
theorem JStage3A.offNode (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {b : U64} (hb : b ∈ H.omega ∨ W7.TLow H.tcbs b) : ¬ NodeW st s b := by
  have q := J.sq
  rintro ⟨o, ho, -, -, e⟩
  rcases hb with hb | hb
  · exact out_ne_node (q.omega _ hb) q.cur (q.nodes _ q.cur) ho (by rw [e])
  · exact W7.tlow_ne_node q.tcbs (q.nodes _ q.cur) ho hb e.symm

/-- **A `NodeW` step keeps every `OS` slot's cap.** -/
theorem JStage3A.slot_keepNode (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {s' : S} (w : WritesIn st s s' (NodeW st s)) {x : U64} (hx : x ∈ OS) : capA st s' x = capA st s x := by
  have hsw := J.sys.ent.os.slot x hx
  have hfit := J.sys.ent.os.fit x hx
  have keepw : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa x o) = L.mem s (wa x o) := by
    intro o h1 h2
    have cw := hsw.2 o h1 h2
    have al : Aligned (wa x o) := by
      have := hsw.1
      unfold Aligned at this ⊢
      rw [wa_val, Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 2 ^ 64)]; omega
    exact w.2.2 _ al (J.offNode (cw.elim (fun t => Or.inr t) (fun h => Or.inl h.1)))
  have k0 := keepw 0#u64 (by simp) (by simp)
  rw [wa_zeroVcA] at k0
  unfold capA
  rw [k0, keepw 8#u64 (by simp) (by simp)]

/-- **A `NodeW` step keeps the idle-thread word.** -/
theorem JStage3A.idle_keepNode (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {s' : S} (w : WritesIn st s s' (NodeW st s)) : L.idleW s' = L.idleW s := by
  have q := J.sq
  have hN := q.nodes _ q.cur
  have h8 : layout.node.IDLE_THREAD.val = 8 := idle8
  unfold LawfulStore.idleW
  rw [w.2.1, nodeAt_of_ksb w.1]
  refine w.2.2 _ (nodeAt_aligned hN (by rw [h8]; omega) (by rw [h8])) ?_
  rintro ⟨o, ho, -, h8', e⟩
  have := congrArg UScalar.val e
  rw [nodeAt_val hN (by rw [h8]; omega), nodeAt_val hN ho, h8] at this
  omega

/-- **A `NodeW` step keeps every SC's `TCB` word** (an `Ω` word of the SC object). -/
theorem JStage3A.scTcb_keepNode (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {s' : S} (w : WritesIn st s s' (NodeW st s)) {p : U64} (hp : p ∈ H.scs) :
    L.mem s' (scTcbA p) = L.mem s (scTcbA p) := by
  obtain ⟨z, hz⟩ := hp
  have hH := J.sys.ent.heap
  have hf := hH.fits p _ hz
  have hal := hH.align p _ hz
  have hmin := hH.scmin p z hz
  simp only [show (HKind.sc z).bits = z from rfl] at hf hal
  have h128 : 128 ≤ 2 ^ z := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hmin
  have h8 : p.val % 8 = 0 := by
    have : (8 : Nat) ∣ 2 ^ z := by
      have : 2 ^ z = 2 ^ 3 * 2 ^ (z - 3) := by rw [← pow_add]; congr 1; omega
      rw [this]; exact Dvd.intro _ rfl
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hal))
  have ev : (scTcbA p).val = p.val + 24 := by
    unfold scTcbA
    rw [wa_val, Fl4ProofsA64.P0.Consts.layout.sc.TCB.val_eq]; exact Nat.mod_eq_of_lt (by omega)
  have al : Aligned (scTcbA p) := by unfold Aligned; rw [ev]; omega
  refine w.2.2 _ al (J.offNode (Or.inl ⟨al, p, _, hz, Or.inr (Or.inl ⟨z, rfl⟩), ?_⟩))
  unfold InObj; simp only [show (HKind.sc z).bits = z from rfl]; omega

/-- **`DecPre.extra`** for extra caps in `OS` slots (module docstring). -/
theorem JStage3A.decExtra (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    ∀ s', WritesIn st s s' (NodeW st s) → ∀ sl ∈ extra.val, sl ≠ 0#u64 →
      obj.Slot.cap st sl s' ⦃ c => CapOK st H.tcbs H.replies H.scs H.ntfns H s' c ⦄ := by
  intro s' w sl hsl h0
  have hx := hext sl hsl h0
  have C := J.capOK hx
  rw [capA_eq, WP.spec_ok, J.slot_keepNode w hx]
  refine ⟨C.1, C.2.1, fun p b e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := C.2.2 p b e
  exact ⟨h1, h2, by rw [J.scTcb_keepNode w h1, J.idle_keepNode w]; exact h3⟩

/-- **`DecPre` at the decode site**, `extra` discharged (module docstring). -/
theorem JStage3EntryA.decPreA
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hact : L.actionW s = 0#u64) (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64)
    {x : U64} (hx : x ∈ OS) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ y ∈ extra.val, y ≠ 0#u64 → y ∈ OS) :
    DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (capA st s x) extra :=
  J.decPre hact hrun hcsc hcur hx (J.toJStage3A.decExtra hext)

end rows

end

end Fl4ProofsA64.P3
