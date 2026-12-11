import Fl4ProofsA64.P1.S1aActUtPlaceN
import Fl4ProofsA64.P1.S1aActUtGrowCh
import Fl4ProofsA64.P1.S1aActUtEnd

/-!
P1 (aarch64, Wave 36 slot 1): **the creation of a Scheduling Context (`new_type = 5`) and of a Reply (`new_type = 6`)** — the pieces `S1aActUtFam` dispatches to.

For a creation record `S1aRtIn` of a RAM Retype that drops nothing (`H1 = H`) with `nt = 5` (SC): no TCB, no VCPU, no table, no new slot; the grown heap has `win` new SCs in the window, inside the hole.
The Endpoint / Notification lemmas (`S1aActUtGrow*`, `S1aActUtPlace`) say `H'.scs = H.scs`; these say the new SCs are the window's, and carry `DelS`, `VcTy`, the slot typing, `SysPlace` and the chain over them.

Premises: none beyond the start's facts and the creation record. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s0 s1 s' q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- A Scheduling Context creation makes no slots. -/
theorem NewSl.sc_false {nt us aligned win y : U64} (hnt : nt.val = 5)
    (hy : y ∈ NewSl dev nt us aligned win) : False := by
  obtain ⟨-, j, -, i, hk, -⟩ := hy
  rcases hk with ⟨h1, -⟩ | ⟨h4, -⟩ <;> omega

section ends

/-- **An SC creation without a reset keeps the TCB set.** -/
theorem UtEnd.tcbs_sc
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) (hr1 : H1 = H) : H'.tcbs = H.tcbs := by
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

/-- **An SC creation without a reset: the SCs of the grown heap are the old ones or one of the window's, of the size `us`.** -/
theorem UtEnd.scs_sc
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) {c : U64} (hc : c ∈ H'.scs) :
    (c ∈ H.scs ∧ H'.scBits c = H.scBits c) ∨ (dev = false ∧ ∃ j, j < win.val ∧ c = bjA aligned (zA nt.val us) j ∧ H'.scBits c = us.val) := by
  obtain ⟨z, hcz⟩ := hc
  rcases U.ex c (.sc z) hcz with h1 | ⟨hd, j, hj, rfl, hk⟩
  · have h0 := U.sub c _ h1
    exact Or.inl ⟨⟨z, h0⟩, by rw [Heap.scBits_eq hcz, Heap.scBits_eq h0]⟩
  · obtain ⟨-, hzu⟩ := newKind_sc hk
    exact Or.inr ⟨hd, j, hj, rfl, by rw [Heap.scBits_eq hcz, hzu]⟩

/-- **A word of an `Ω` object of the kept heap is apart from every object of the creation's window.** -/
theorem UtEnd.newObj_apart
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (hr1 : H1 = H)
    {b : U64} (hbo : b ∈ H.omega) {j : Nat} (hj : j < win.val) (hd : dev = false) :
    b.val < (bjA aligned (zA nt.val us) j).val ∨
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ b.val := by
  obtain ⟨-, p0, k0, hp0, -, hin0⟩ := hbo
  have hole := U.hole p0 k0 (by rw [hr1]; exact hp0)
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  obtain ⟨e1, e2⟩ := bj_facts hj hfit
  obtain ⟨l1, l2⟩ := U.whR hd
  unfold InObj at hin0
  omega

/-- **`VcOK` at an SC creation's end** (`Vc` and `Ub` kept; the VCPU words lie in kept objects, off the window). -/
theorem UtEnd.vcOK_sc
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (hnt : nt.val = 5)
    (hr1 : H1 = H) {Vc Ub : Set U64} (hvw : ∀ b, VcW Vc b → b ∈ H.omega)
    (h : VcOK H.tcbs H.scs H.scBits OS Vc Ub) :
    VcOK H'.tcbs H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) Vc Ub := by
  have mem : ∀ y, y ∈ OS1 ∪ NewSl dev nt us aligned win → y ∈ OS := fun y hy =>
    hy.elim (U.os y) fun hy' => (NewSl.sc_false hnt hy').elim
  have hT := U.tcbs_sc hnt hr1
  refine
    { os := fun b hb ⟨y, hy, hl⟩ => h.os b hb ⟨y, mem y hy, hl⟩
      sc := fun b hb c hc => ?_
      ubos := fun b hb ⟨y, hy, hl⟩ => h.ubos b hb ⟨y, mem y hy, hl⟩
      ubv := h.ubv
      bcov := fun t ht => ?_
      fit := h.fit
      disj := h.disj }
  · rcases U.scs_sc hnt hc with ⟨hc0, hz⟩ | ⟨hd, j, hj, rfl, hz⟩
    · rw [hz]
      exact h.sc b hb c hc0
    · rw [hz]
      rintro ⟨i1, i2⟩
      have hz' : (zA nt.val us).val = us.val := by rw [hnt]; simp [zA]
      have := U.newObj_apart hr1 (hvw b hb) hj hd
      rw [hz'] at this
      omega
  · rw [hT] at ht
    have ht' : H' t = some .tcb := U.grow t .tcb (by rw [hr1]; exact ht)
    have hfit := U.hp1.fits t .tcb (by rw [hr1]; exact ht)
    have hole := U.hole t .tcb (by rw [hr1]; exact ht)
    simp only [HKind.bits] at hfit hole
    refine Or.inl (U.kin _ (h.bcov t ht) ?_)
    rw [sbWordA_eq, wa_val, Nat.mod_eq_of_lt (by simp only [show (64#u64 : U64).val = 64 from rfl]; omega),
      show (64#u64 : U64).val = 64 from rfl]
    omega

/-- **`VrOK` at an SC creation's end without a reset.** -/
theorem UtEnd.vrOK_sc
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 5) (hr1 : H1 = H) {Vc Ub Pt : Set U64} {kb : U64}
    (h : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) :
    VrOK H'.omega H'.frame H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) Vc Ub kb Pt := by
  have mem : ∀ y, y ∈ OS1 ∪ NewSl dev nt us aligned win → y ∈ OS := fun y hy =>
    hy.elim (U.os y) fun hy' => (NewSl.sc_false hnt hy').elim
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  refine
    { al := h.al
      om := fun b hb => Heap.omega_mono g (h.om b hb)
      sg := fun b hb => U.frame_en X hr1 (h.om b hb) (h.sg b hb)
      sc := fun b hb c hc => ?_
      os := fun b hb ⟨y, hy, hl⟩ => h.os b hb ⟨y, mem y hy, hl⟩
      vc := h.vc
      ub := h.ub
      ks := h.ks }
  rcases U.scs_sc hnt hc with ⟨hc0, hz⟩ | ⟨hd, j, hj, rfl, hz⟩
  · rw [hz]
    exact h.sc b hb c hc0
  · rw [hz]
    rintro ⟨i1, i2⟩
    have hz' : (zA nt.val us).val = us.val := by rw [hnt]; simp [zA]
    have := U.newObj_apart hr1 (h.om b hb) hj hd
    rw [hz'] at this
    omega

/-- **`DelS` at an SC creation's end without a reset.** -/
theorem UtEnd.delS_sc {A : Type _} {ar : machine.Arch A}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 5) (hr1 : H1 = H) {Vc Ub Pt : Set U64} {kb : U64}
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hP : SlotPlaced H OS) (hK : HeapKsOff H kb)
    (hheap : HeapOK H') (hos : OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win))
    (hvw : ∀ b, VcW Vc b → b ∈ H.omega)
    (hd : DelS ar H OS (OSN OS kb) Vc Ub Pt kb) :
    DelS ar H' (OS1 ∪ NewSl dev nt us aligned win) (OSN (OS1 ∪ NewSl dev nt us aligned win) kb) Vc Ub Pt kb := by
  have mem : ∀ y, y ∈ OS1 ∪ NewSl dev nt us aligned win → y ∈ OS := fun y hy =>
    hy.elim (U.os y) fun hy' => (NewSl.sc_false hnt hy').elim
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  exact
    { arch := hd.arch
      heap := hheap
      os := hos
      sca := U.scApart X hP hd.sca
      vc := U.vcOK_sc hnt hr1 hvw hd.vc
      dom := fun y hy => hy.1
      dcan := fun y hy => hd.dcan y ⟨mem y hy.1, hy.2⟩
      ub := fun b hb => Heap.omega_mono g (hd.ub b hb)
      vr := U.vrOK_sc X hnt hr1 hd.vr
      wu := fun y hy => hd.wu y (mem y hy)
      irq := ⟨U.irqSlots X (Or.inl hr1) hks hkw hP hK hd.irq.1, fun y hy => hy.2⟩
      irqSt := U.irqStApart X hks hkw hd.irqSt }

end ends

section place
variable
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
  (hnt : nt.val = 5) (h1 : H1 = H)
include E hnt h1

/-- **An SC creation that drops nothing keeps the slot set.** -/
theorem S1aRtIn.slots_sc (hsp : SlotPlaced H OS) : s1aRtSlots OS1 dev nt us aligned win = OS := by
  apply Set.Subset.antisymm
  · rintro x (h | h)
    · exact E.creation.os x h
    · exact (NewSl.sc_false hnt h).elim
  · intro x hx
    obtain ⟨-, t, k, obj, low, high, -⟩ := hsp x hx
    have off := E.creation.hole t k (by rw [h1]; exact obj)
    refine Or.inl (E.creation.kin x hx ?_)
    generalize (2 : Nat) ^ k.bits = K at off high
    omega

/-- An object of the grown heap is an old one, or a new SC of the size `us`. -/
theorem S1aRtIn.new_sc {t : U64} {k : HKind} (h : H' t = some k) :
    H t = some k ∨ k = .sc us.val := by
  rcases E.creation.ex t k h with old | ⟨-, j, -, -, new⟩
  · exact Or.inl (by rw [← h1]; exact old)
  rw [hnt] at new
  exact Or.inr (Option.some.inj (by simpa [newKind] using new)).symm

theorem S1aRtIn.tcbs_sc : H'.tcbs = H.tcbs := by
  ext t
  constructor
  · intro h
    rcases E.new_sc hnt h1 h with old | e
    · exact old
    · cases e
  · exact E.grow_en h1

theorem S1aRtIn.replies_sc : H'.replies = H.replies := by
  ext t
  constructor
  · intro h
    rcases E.new_sc hnt h1 h with old | e
    · exact old
    · cases e
  · exact E.grow_en h1

theorem S1aRtIn.slotW_sc {x : U64} (h : W7.SlotW H.tcbs H.omega H.frame x) :
    W7.SlotW H'.tcbs H'.omega H'.frame x := by
  rw [E.tcbs_sc hnt h1]
  exact ⟨h.1, fun o a b => (h.2 o a b).imp id fun g => ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩⟩

/-- **Every slot is typed over the grown heap at the end state** (an SC creation; as `slotTy_en`). -/
theorem S1aRtIn.slotTy_sc (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SlotTy st H'.tcbs H'.omega H'.frame H' H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q := by
  have eOS := E.slots_sc hnt h1 hsp
  intro x hx
  refine ⟨fun c hc => ?_, ?_⟩
  · have cap : capA st q x = c := okinj ((CapRt.decode_eq _ _).symm.trans hc)
    by_cases null : c = .Null
    · rw [null]; exact CapTy.null
    by_cases untyped : ∃ a b d e, c = .Untyped a b d e
    · obtain ⟨a, b, d, e, rfl⟩ := untyped
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> contradiction
    rcases E.capAt hx cap null (fun a b d e h => untyped ⟨a, b, d, e, h⟩) with ⟨old, -, kept⟩ | ⟨j, hj, -, new⟩
    · have typed := (E.place.ty x old).1 c (by rw [CapRt.decode_eq]; exact congrArg ok kept)
      obtain ⟨⟨ht, hirq, hio, hcn, hz, hth⟩, hin⟩ := typed  -- audit:anon-ok `A5.I.DelCapOK` is a `def` of conjunctions
      refine ⟨⟨⟨?_, ?_, ?_⟩, hirq, hio, ?_, ?_, ?_⟩, ?_⟩  -- audit:anon-ok `A5.I.DelCapOK` / `CapTyped` are `def`s of conjunctions
      · exact fun p b x y z w e => E.grow_en h1 (ht.1 p b x y z w e)
      · exact fun p b x y e => ⟨E.grow_en h1 (ht.2.1 p b x y e).2, E.grow_en h1 (ht.2.1 p b x y e).2⟩
      · intro p g e
        rw [E.replies_sc hnt h1]
        exact ht.2.2 p g e
      · exact fun p r g b e => ⟨E.slotW_sc hnt h1 (hcn p r g b e).1, fun i hi => E.slotW_sc hnt h1 ((hcn p r g b e).2 i hi)⟩
      · exact fun p t n e => ⟨E.slotW_sc hnt h1 (hz p t n e).1, fun i hi => E.slotW_sc hnt h1 ((hz p t n e).2 i hi)⟩
      · intro p e
        rw [E.tcbs_sc hnt h1]
        exact hth p e
      · rw [eOS]; exact hin
    · have isSc : c = .SchedContext (bjA aligned (zA nt.val us) j) us := by
        rw [new, hnt]; rfl
      rw [isSc]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> contradiction
  · obtain ⟨G, links, -, -, nulls, -⟩ := B.sys.stz.1.1.mdbS
    by_cases null : capA st q x = .Null
    · obtain ⟨prev, next⟩ := nulls x hx null
      refine ⟨Or.inl prev, fun n e => Or.inl ?_⟩
      exact (okinj ((sext48_eq _).symm.trans e)).symm.trans next
    have member : x ∈ G.flatten := (links.members x).2 ⟨hx, null⟩
    refine ⟨?_, fun n e => ?_⟩
    · by_cases zero : L.mem q (wa x 16#u64) = 0#u64
      · exact Or.inl zero
      exact Or.inr ((links.members _).1 (links.prev_linkA member zero).1).1
    · have en : n = NxA st q x := (okinj ((sext48_eq _).symm.trans e)).symm
      rw [en]
      by_cases zero : NxA st q x = 0#u64
      · exact Or.inl zero
      exact Or.inr ((links.members _).1 (links.next_linkA member zero).1).1

end place

/-- **`SysPlace` over the grown heap after a Scheduling Context creation, when the source Untyped lies in the kernel window.** -/
theorem S1aRtIn.sysPlace_sc
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q)
    (inWin : RtWin p sb) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  unfold RtWin at inWin
  have eOS := E.slots_sc hnt h1 hsp
  have eT := E.tcbs_sc hnt h1
  have omegaWin : ∀ b ∈ H'.omega, layout.PPTR_BASE.val ≤ b.val ∧ b.val < layout.PPTR_TOP.val := by
    rintro b ⟨al, t, k, obj, kind, inside⟩
    rcases E.creation.ex t k obj with old | ⟨-, j, hj, base, new⟩
    · rw [h1] at old
      exact E.place.win.omega b ⟨al, t, k, old, kind, inside⟩
    have bits := newKind_bitsA new E.creation.A.hn E.kept.us64
    have at_j := bj_facts hj (E.creation.A.aw.trans E.creation.A.pf)
    rw [← base] at at_j
    unfold InObj at inside
    rw [bits] at inside
    have low := E.creation.A.pa
    have high := E.creation.A.aw
    have top : layout.PPTR_BASE.val + 2 ^ 44 ≤ layout.PPTR_TOP.val := by
      rw [layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq]; norm_num
    omega
  have ty := E.slotTy_sc hnt h1 hd hsp B
  rw [eOS] at ty ⊢
  exact
    { heap := E.heapOK
      os :=
        { slot := fun x hx => E.slotW_sc hnt h1 (E.place.os.slot x hx)
          fit := E.place.os.fit
          disj := E.place.os.disj
          nz := E.place.os.nz }
      win := ⟨fun t ht => E.place.win.tcb t (by rw [eT] at ht; exact ht), omegaWin⟩
      ty := ty
      core0 := E.place.core0
      ext := E.place.ext
      src := E.place.src
      slotw := by
        rw [eT]
        exact ⟨E.place.slotw.1, fun o a b => (E.place.slotw.2 o a b).imp id fun g =>
          ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩⟩
      wu := by rw [E.ksb]; exact E.place.wu }



section growset
variable {Pt Tb Te : Set U64} {aligned nt us win : U64}

theorem s1aNewT_sc {kind : Nat} (hnt : nt.val = 5) (hk : kind = 8 ∨ kind = 14) :
    s1aNewT aligned nt us win kind = ∅ := by
  ext t
  simp only [s1aNewT, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  omega

theorem s1aNewT_ne {kind : Nat} (hn : nt.val ≠ kind) : s1aNewT aligned nt us win kind = ∅ := by
  ext t
  simp only [s1aNewT, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  exact hn h

/-- **`s1aRtPt` is `Pt` for every type that makes no table** (`nt` is none of `8, 11, 13, 14`): the one proof behind the SC and Thread instances. -/
theorem s1aRtPt_gen (hn : nt.val ≠ 8 ∧ nt.val ≠ 11 ∧ nt.val ≠ 13 ∧ nt.val ≠ 14)
    (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val) :
    s1aRtPt Pt lo hi aligned nt us win = Pt := by
  have h8 := s1aNewT_ne (aligned := aligned) (us := us) (win := win) hn.1
  have h14 := s1aNewT_ne (aligned := aligned) (us := us) (win := win) hn.2.2.2
  have hP : NewPt nt aligned us win = ∅ := by
    ext t
    simp only [NewPt, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    omega
  have hE : NewEpt nt aligned us win = ∅ := by
    ext t
    simp only [NewEpt, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    omega
  have hG : ∀ (A : Set U64) (f : U64 → Nat), A = ∅ → Gran A f = ∅ := by
    intro A f e
    subst e
    ext t
    simp [Gran]
  have off : PtOffR Pt lo hi = Pt := by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, hoff p h⟩⟩
  unfold s1aRtPt
  rw [h8, h14, hP, hG _ _ hE, hG _ _ rfl, off]
  simp

/-- **`s1aRtTb` is `Tb` for every type that makes no HighVSpace root** (`nt ≠ 14`). -/
theorem s1aRtTb_gen (hn : nt.val ≠ 14) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val)
    (htb : Tb ⊆ Pt) : s1aRtTb Tb Pt lo hi aligned nt us win = Tb := by
  have h14 := s1aNewT_ne (aligned := aligned) (us := us) (win := win) hn
  unfold s1aRtTb
  rw [h14]
  ext t
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_empty_iff_false, or_false]
  exact ⟨fun h => h.1, fun h => ⟨h, htb h, hoff t (htb h)⟩⟩

/-- **`s1aRtLv` is `Lv` for every type that makes no HighVSpace root** (`nt ≠ 14`). -/
theorem s1aRtLv_gen {Lv : U64 → Nat} (hn : nt.val ≠ 14) :
    s1aRtLv Lv aligned nt us win = Lv := by
  have h14 := s1aNewT_ne (aligned := aligned) (us := us) (win := win) hn
  funext t
  unfold s1aRtLv
  rw [h14]
  simp

/-- **`s1aRtPt` is `Pt` (SC creation).** -/
theorem s1aRtPt_sc (hnt : nt.val = 5) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val) :
    s1aRtPt Pt lo hi aligned nt us win = Pt :=
  s1aRtPt_gen (by omega) hoff

/-- **`s1aRtTb` is `Tb` (SC creation).** -/
theorem s1aRtTb_sc (hnt : nt.val = 5) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val)
    (htb : Tb ⊆ Pt) : s1aRtTb Tb Pt lo hi aligned nt us win = Tb :=
  s1aRtTb_gen (by omega) hoff htb

/-- **`s1aRtLv` is `Lv` (SC creation).** -/
theorem s1aRtLv_sc {Lv : U64 → Nat} (hnt : nt.val = 5) :
    s1aRtLv Lv aligned nt us win = Lv :=
  s1aRtLv_gen (by omega)

end growset

section more
variable {s0 : S}

/-- **An SC creation adds no endpoint or notification** (`hk'`: the new kind). -/
theorem UtEnd.eps_sc
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (hnt : nt.val = 5)
    (hr1 : H1 = H) {b : U64}
    (heps : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val) :
    ∀ e, (H' e = some .ep ∨ H' e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val := by
  intro e he
  have hk : ∃ k, (k = HKind.ep ∨ k = HKind.ntfn) ∧ H' e = some k := by
    rcases he with h | h
    · exact ⟨.ep, Or.inl rfl, h⟩
    · exact ⟨.ntfn, Or.inr rfl, h⟩
  obtain ⟨k, hkk, hek⟩ := hk
  rcases U.ex e k hek with h1 | ⟨-, j, -, rfl, hk'⟩
  · have h0 : H e = some k := U.sub e k h1
    exact heps e (by rcases hkk with rfl | rfl; exact Or.inl h0; exact Or.inr h0)
  · have nk := newKind_kind hk'
    rcases hkk with rfl | rfl
    · have := nk.2.1 rfl
      omega
    · have := nk.2.2.1 rfl
      omega

/-- **`VcTy` over the grown heap after an SC creation without a reset** (as `VcTy.heap_en`). -/
theorem VcTy.heap_sc
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 5) (hr1 : H1 = H) (hheap : HeapOK H') {Vc Ub : Set U64} {q : S}
    (hub : ∀ b ∈ Ub, b ∈ H.omega)
    (h : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub q) :
    VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Ub q := by
  have hT := U.tcbs_sc hnt hr1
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
        eps := U.eps_sc hnt hr1 u.eps
        sg := U.frame_en X hr1 hbo u.sg
        ks := u.ks
        sc := ?_ }
    intro c hc
    rcases U.scs_sc hnt hc with ⟨hc0, hz⟩ | ⟨hd, j, hj, rfl, hz⟩
    · rw [hz]
      exact u.sc c hc0
    · rw [hz]
      rintro ⟨i1, i2⟩
      have hz' : (zA nt.val us).val = us.val := by rw [hnt]; simp [zA]
      have := U.newObj_apart hr1 hbo hj hd
      rw [hz'] at this
      omega

/-- **`VcTy` after an SC creation without a reset, from the kept words** (as `VcTy.grow_en`). -/
theorem VcTy.grow_sc {U0 Ac : Set U64} {fi : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) (hr1 : H1 = H) {Vc Ub : Set U64}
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
  exact VcTy.heap_sc E.creation E.kept hnt hr1 E.heapOK hub (hvty.keepO k)

/-- **`FrUb` at an SC creation's end** (`Uq` kept: no new frame cap). -/
theorem S1aRtIn.frUb_sc {U0 Ac : Set U64} {fi : U64}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) {Uq : Set U64} (h : FrUb st Uq OS s) :
    FrUb st Uq (s1aRtSlots OS1 dev nt us aligned win) q :=
  E.capInv (P := FrUbP Uq) (FrUbP.null Uq) (fun a b d e _ _ _ _ _ _ _ hf => by cases hf)
    (fun base us' dev' ptr size rights x1 x2 x3 x4 hf => by rw [hnt] at hf; simp [newCapA] at hf) h

/-- **`VcCap` at an SC creation's end** (`Vc` kept: no new VCPU cap). -/
theorem S1aRtIn.vcCap_sc {U0 Ac : Set U64} {fi : U64}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) {Vc : Set U64} (h : VcCap st Vc OS s) :
    VcCap st Vc (s1aRtSlots OS1 dev nt us aligned win) q :=
  E.capInv (P := VcCapP Vc) (fun v hv => by cases hv) (fun a b d e v hv => by cases hv)
    (fun base us' dev' v hv => by rw [hnt] at hv; simp [newCapA] at hv) h

end more


section chain
variable {Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **The chain with `DelIn` after an SC creation without a reset** (module docstring). -/
theorem S1aChainD.ofGrowSc {U0 Ac0 Ac' : Set U64} {s q s1 : S} {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {Hr' : Set U64}
    (E : S1aRtIn st H Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 5) (hr1 : H1 = H)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hP : SlotPlaced H OS)
    (hks : dev = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val)
    (hos : OSOK H'.tcbs H'.omega H'.frame (s1aRtSlots OS1 dev nt us aligned win))
    (hbnd : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hrun : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t))
    (hvcw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o))
    (hvk : VsKeep st (L.ksb s) Pt s q)
    (sys' : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) (sym' : SymL st H' Cs q)
    (blk' : BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' q)
    (col' : S1aArmCol st H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Ub q)
    (kc' : S1aCapCol st H' (s1aRtSlots OS1 dev nt us aligned win) Ub q)
    (df' : DevFrAl st (s1aRtSlots OS1 dev nt us aligned win) q)
    (r2' : S1aR2 st H' (s1aRtSlots OS1 dev nt us aligned win) Pt Pp Tb Hr' Te Kt Lv Re bits n q)
    (sep' : S1aKtUt st (s1aRtSlots OS1 dev nt us aligned win) Kt q)
    (hik' : S1aHiK st (s1aRtSlots OS1 dev nt us aligned win) Kt KLv q) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb Hr' Te Kt Lv Re bits KLv n ia ie Ac' K Ty q := by
  have U := E.creation
  have X := E.kept
  have hksb : L.ksb q = L.ksb s := U.ksb
  have hkw := E.sys.ly.ksw
  have hdel : DelS ar H' (s1aRtSlots OS1 dev nt us aligned win)
      (OSN (s1aRtSlots OS1 dev nt us aligned win) (L.ksb q)) Vc Uq Pt (L.ksb q) := by
    rw [hksb]
    exact U.delS_sc X hnt hr1 hks hkw hP D0.ch.hks E.heapOK hos (fun b hb => (D0.I.vty.w hb).2.1) D0.ch.del
  have hts := U.tcbSlots X D0.ch.ts
  have hfu := E.frUb_sc hnt D0.ch.fu
  have hvcc := E.vcCap_sc hnt D0.ch.vcc
  have hirq : IrqN st (L.ksb q) q := by
    rw [hksb]
    have hI : ∀ i : U64, i.val < 5376 → irqSlotA (L.ksb s) i ∈ OS1 := fun i hi => by
      rcases U.irqSlots X (Or.inl hr1) hks hkw hP D0.ch.hks D0.ch.del.irq.1 i hi with h | h
      · exact h
      · exact (NewSl.sc_false hnt h).elim
    exact E.irqN rfl hI D0.I.irq
  have hvty : VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Uq q :=
    VcTy.grow_sc E hnt hr1 D0.I.vty D0.ch.del.vc D0.ch.del.ub hbnd hrun hvcw
  have hty : Ty q := DelIn.ty_of_vsKeep D0.I hvk D0.I.ty
  exact
    { ch := S1aChain.ofParts hdel hfu hvcc sys' sym' blk' D0.ch.hc0 hts
        (by rw [hksb]; exact U.heapKsOff X (hks) D0.ch.hks) col' kc' df' r2' sep' hik'
      I := DelIn.ofGrow D0.I hksb hdel hts hvty hty hirq hvcc hfu }


set_option maxHeartbeats 16000000 in
/-- **The chain over the grown heap from the bundle**, for an SC creation. -/
theorem S1aRtEnd.chainD_sc (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U0 Ac0 Ac' OS1 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {H' : Heap} {s1 q : S} {lo hi : Nat} {aligned nt us dest off win : U64}
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off
      win)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (masks : A64FrameMasks st s) (hsp : SlotPlaced H OS)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    {a a' : A} {lbl len buf : U64} {res : core.result.Result Unit error.Exc}
    (run : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra = ok (res, q, a'))
    (hnt : nt.val = 5) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb
      (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) Te Kt Lv Re bits KLv n ia ie Ac' K Ty q := by
  have rt := E.rt
  have D := rt.pre
  have P := rt.place
  have source := rt.source
  have B := D0.ch.sys
  have vr := D0.ch.del.vr
  have h := D0.ch.r2
  have sep := D0.ch.sep
  have U := rt.creation
  have X := rt.kept
  have capSource := rt.sourceCap
  have V := B.sys.stz.1.2.2.1
  have R := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have hp0 : dev = false → 0 < p.val := fun hd => by
    subst hd
    exact B.ly.ut0 slot P.src p sb fi capSource
  -- what this execution keeps
  have words := untyped.decode.keepOwnedVsWords hA D P B source masks vr sep a lbl len buf
  have writes := untyped.decode.tabK hA D P B source masks vr a lbl len buf
  have active := untyped.decode.keepActivePaths hA D P B source masks vr h sep a lbl len buf
  have fresh := untyped.decode.newHighInit hA KT D P B source masks a lbl len buf
  have keep := untyped.decode.keepOldHi hA D P B source masks vr h.footprint
    (show HvPt st Pt OS s from fun y hy t m asid cap =>
      h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, m, asid, cap⟩, Or.inl rfl⟩) a lbl len buf
  have fresh1 := untyped.decode.newHighInit hA (Kt1.ktab KT) D P B source masks a lbl len buf
  have tcbKeep := untyped.decode.keepTcbWords hA D P B source masks hsp D0.ch.hks (T0 := H.tcbs)
    (Set.Subset.refl _) (ut_hresT_fresh V P.src capSource hfresh) a lbl len buf
  have vcpuKeep := untyped.decode.keepVcpuWords hA D P B source masks D0.I.vty D0.ch.del.vc D0.ch.col.vh
    (ut_hresV_fresh V P.src capSource hfresh D0.ch.col.vh) a lbl len buf
  have tableKeep := untyped.decode.vsKeepF hA D P B source masks vr h.footprint hfresh a lbl len buf
  rw [run, WP.spec_ok] at words writes active fresh keep fresh1 tcbKeep vcpuKeep tableKeep
  obtain ⟨roots, paths⟩ := active
  have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ g => g
  obtain ⟨_, _, _, kinds, _, _⟩ := E.sys.sys.stz.1.1.mdbS
  -- no HighVSpace root is created
  have init : WinHi st q aligned nt us win.val := fun g => by omega
  have headers : HiCap511 st (s1aRtSlots OS1 dev nt us aligned win) q :=
    U.hiCap511 X B.ly.ksw init keep h.highHeaders
  have ksOff : HeapKsOff H' (L.ksb s) := U.heapKsOff X offState D0.ch.hks
  have tables := UtEnd.ptCapHG D P B source U X rt.window rt.reset h.pageTables h.footprint
  have r2 := rt.r2 h sep words tab roots paths fresh kinds E.sys.sys.fr headers ksOff tables
  have sep' := U.s1aKtUt X B.ly.ksw capSource sep
  have hik' := rt.hiK h D0.ch.hik words fresh1 (Kt1.sub KT)
  have df' := UtEnd.devFrN D P B source U X rt.window D0.ch.df
  have hole' : ∀ q' k, H q' = some k → q'.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q'.val := fun q' k hq => U.hole q' k hq
  have hoff := PtHG.offHole h.footprint hole'
  have hTeH := h.core.heap
  have hTe1 : ∀ p0 ∈ Te, H' p0 = some (.other (bits p0)) := fun p0 hp => U.grow p0 _ (hTeH p0 hp).1
  have hTe2 : ∀ p0 ∈ Te, p0.val + 2 ^ bits p0 ≤ lo ∨ hi ≤ p0.val := fun p0 hp => by
    have := hole' p0 _ (hTeH p0 hp).1
    simpa [HKind.bits] using this
  rw [s1aRtPt_sc hnt hoff, s1aRtTb_sc hnt hoff h.place.tables, s1aRtTe_en hTe1 hTe2, s1aRtLv_sc hnt] at r2
  exact S1aChainD.ofGrowSc rt hnt rfl D0 hsp offState (rt.osokEnd hp0) (fun t ht => (tcbKeep t ht).1)
    (fun t ht => (tcbKeep t ht).2) vcpuKeep tableKeep E.sys E.sym E.blk E.col E.kc df' r2 sep' hik'


end chain

end Fl4ProofsA64.P1.W7.R.ST
