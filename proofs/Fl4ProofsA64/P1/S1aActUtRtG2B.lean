import Fl4ProofsA64.P1.S1aActUtRtG2
import Fl4ProofsA64.P1.S1aActUtInvRun

/-!
P1 (aarch64, Wave 36 slot 5 for slot 1): **the creation of a Thread (`new_type = 1`), second batch**: the grown VSpace sets, `VcTy`, the cap-local invariants and `RunVcpuInv` (`S1aActUtRtG2` is S1's first part, `S1aActUtRtG2A` the creation-end facts).

* `s1aRtPt_tcb` / `s1aRtTb_tcb` / `s1aRtLv_tcb`: a Thread creation adds no table (the sets are the old ones; the proofs are `S1aActUtRtG1`'s `_sc` ones with `nt = 1`).
* `UtEnd.eps_tcb`, `VcTy.heap_tcb`, `VcTy.grow_tcb`: `VcTy` over the grown heap; the new TCBs' `BOUND_VCPU` / `RUN_VCPU` words are zero (`hz`, from `factsNR` / `utRetype_vcpu0A`).
* `S1aRtIn.frUb_tcb`, `S1aRtIn.vcCap_tcb`: the new caps are Threads, so `FrUb` and `VcCap` are kept.
* `S1aRtEnd.rvi_tcb`: `RunVcpuInv` over the grown TCB set (a new TCB's `RUN_VCPU` is zero).
Premises: the zero words `hz`. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s0 s1 s' q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section growset
variable {Pt Tb : Set U64} {aligned nt us win : U64}

theorem s1aNewT_tcb {kind : Nat} (hnt : nt.val = 1) (hk : kind = 8 ∨ kind = 14) :
    s1aNewT aligned nt us win kind = ∅ := by
  ext t
  simp only [s1aNewT, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  omega

/-- **`s1aRtPt` is `Pt` (Thread creation).** -/
theorem s1aRtPt_tcb (hnt : nt.val = 1) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val) :
    s1aRtPt Pt lo hi aligned nt us win = Pt := by
  have h8 := s1aNewT_tcb (aligned := aligned) (us := us) (win := win) hnt (Or.inl rfl)
  have h14 := s1aNewT_tcb (aligned := aligned) (us := us) (win := win) hnt (Or.inr rfl)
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

/-- **`s1aRtTb` is `Tb` (Thread creation).** -/
theorem s1aRtTb_tcb (hnt : nt.val = 1) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val)
    (htb : Tb ⊆ Pt) : s1aRtTb Tb Pt lo hi aligned nt us win = Tb := by
  have h14 := s1aNewT_tcb (aligned := aligned) (us := us) (win := win) hnt (Or.inr rfl)
  unfold s1aRtTb
  rw [h14]
  ext t
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_empty_iff_false, or_false]
  exact ⟨fun h => h.1, fun h => ⟨h, htb h, hoff t (htb h)⟩⟩

/-- **`s1aRtLv` is `Lv` (Thread creation).** -/
theorem s1aRtLv_tcb {Lv : U64 → Nat} (hnt : nt.val = 1) :
    s1aRtLv Lv aligned nt us win = Lv := by
  have h14 := s1aNewT_tcb (aligned := aligned) (us := us) (win := win) hnt (Or.inr rfl)
  funext t
  unfold s1aRtLv
  rw [h14]
  simp

end growset

section more
variable {s0 : S}

/-- **A Thread creation adds no endpoint or notification.** -/
theorem UtEnd.eps_tcb
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (hnt : nt.val = 1)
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

/-- **`VcTy` over the grown heap after a Thread creation without a reset** (`hz`: the new TCBs' `BOUND_VCPU` and `RUN_VCPU` words are zero at the end). -/
theorem VcTy.heap_tcb
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 1) (hr1 : H1 = H) (hheap : HeapOK H') {Vc Ub : Set U64} {q : S}
    (hub : ∀ b ∈ Ub, b ∈ H.omega)
    (hz : ∀ j, j < win.val → L.mem q (wa (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 ∧
      L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64)
    (h : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub q) :
    VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Ub q := by
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  have hz12 : (zA nt.val us).val = 12 := by rw [hnt]; simp [zA]
  refine
    { obj := fun v hv => ?_
      bnd := fun t ht => ?_
      run := fun t ht => ?_
      usr := fun b hb => ?_
      buf := fun t ht hne => ?_
      ks := h.ks }
  · obtain ⟨hw, h1, h2⟩ := h.obj v hv
    refine And.intro (fun o ho h8 => ?_) (And.intro (h1.imp id fun m => g _ .tcb m) (h2.imp id fun m => g _ .tcb m))
    obtain ⟨c1, c2, c3⟩ := hw o ho h8
    exact ⟨c1, Heap.omega_mono g c2, U.frame_en X hr1 c2 c3⟩
  · rcases (U.tcbs_tcb hnt hr1).1 ht with ht0 | ⟨hd, j, hj, rfl⟩
    · exact (h.bnd t ht0).imp id id
    · exact Or.inl (hz j hj).1
  · rcases (U.tcbs_tcb hnt hr1).1 ht with ht0 | ⟨hd, j, hj, rfl⟩
    · exact h.run t ht0
    · exact Or.inl (hz j hj).2
  · have u := h.usr b hb
    have hbo := hub b hb
    refine
      { out := ⟨u.out.1, fun t ht => ?_, u.out.2.2⟩
        eps := U.eps_tcb hnt hr1 u.eps
        sg := U.frame_en X hr1 hbo u.sg
        ks := u.ks
        sc := ?_ }
    · rcases (U.tcbs_tcb hnt hr1).1 ht with ht0 | ⟨hd, j, hj, rfl⟩
      · exact u.out.2.1 t ht0
      · have := U.newObj_apart hr1 hbo hj hd
        rw [hz12] at this
        simpa using this
    · intro c hc
      obtain ⟨hc0, hz'⟩ := U.scs_tcb hnt hc
      rw [hz']
      exact u.sc c hc0
  · rcases (U.tcbs_tcb hnt hr1).1 ht with ht0 | ⟨hd, j, hj, rfl⟩
    · exact h.buf t ht0 hne
    · exact absurd (hz j hj).2 hne

/-- **`VcTy` after a Thread creation without a reset, from the kept words and the zero words of the new TCBs.** -/
theorem VcTy.grow_tcb {U0 Ac : Set U64} {fi : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (hr1 : H1 = H) {Vc Ub : Set U64}
    (hvty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (hvc : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hub : ∀ b ∈ Ub, b ∈ H.omega)
    (hbnd : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hrun : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t))
    (hvcw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o))
    (hz : ∀ j, j < win.val → L.mem q (wa (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 ∧
      L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64) :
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
  exact VcTy.heap_tcb E.creation E.kept hnt hr1 E.heapOK hub hz (hvty.keepO k)

/-- **`FrUb` at a Thread creation's end** (`Uq` kept: the new caps are Threads). -/
theorem S1aRtIn.frUb_tcb {U0 Ac : Set U64} {fi : U64}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) {Uq : Set U64} (h : FrUb st Uq OS s) :
    FrUb st Uq (s1aRtSlots OS1 dev nt us aligned win) q :=
  E.capInv (P := FrUbP Uq) (FrUbP.null Uq) (fun a b d e _ _ _ _ _ _ _ hf => by cases hf)
    (fun base us' dev' ptr size rights x1 x2 x3 x4 hf => by rw [hnt] at hf; simp [newCapA] at hf) h

/-- **`VcCap` at a Thread creation's end** (`Vc` kept: no new VCPU cap). -/
theorem S1aRtIn.vcCap_tcb {U0 Ac : Set U64} {fi : U64}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) {Vc : Set U64} (h : VcCap st Vc OS s) :
    VcCap st Vc (s1aRtSlots OS1 dev nt us aligned win) q :=
  E.capInv (P := VcCapP Vc) (fun v hv => by cases hv) (fun a b d e v hv => by cases hv)
    (fun base us' dev' v hv => by rw [hnt] at hv; simp [newCapA] at hv) h

end more

section
variable {Vc Uq Ub U Ac0 Ac' Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`RunVcpuInv` over the grown TCB set after a Thread creation** (a new TCB's `RUN_VCPU` word is zero). -/
theorem S1aRtEnd.rvi_tcb
    (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hnt : nt.val = 1)
    (hz : ∀ j, j < win.val → L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64)
    (hRV : RunVcpuInv st H.tcbs s) : RunVcpuInv st H'.tcbs q := by
  have cur : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have curZero := hRV.zero cur E.rt.pre.nvm
  intro t ht running
  rcases (E.rt.creation.tcbs_tcb hnt rfl).1 ht with ht0 | ⟨hd, j, hj, rfl⟩
  · have keep := E.tcbKeep D t ht0
    rw [keep.1] at running
    have other : t ≠ L.curW s := fun e => running (e ▸ curZero)
    rw [keep.2 other]
    exact hRV t ht0 running
  · exact absurd (hz j hj) running

end

section place2
variable
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
  (hnt : nt.val = 1) (h1 : H1 = H)
include E hnt h1

/-- **Every slot is typed over the grown heap at the end state** (a Thread creation; the new TCBs' seven slots are `Null`; as `slotTy_sc`). -/
theorem S1aRtIn.slotTy_tcb (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SlotTy st H'.tcbs H'.omega H'.frame H' H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q := by
  have eOS := E.os1_tcb hnt h1 hsp
  have hT := fun t => E.creation.tcbs_tcb hnt h1 (t := t)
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
      refine ⟨⟨⟨?_, ?_, ?_⟩, hirq, hio, ?_, ?_, ?_⟩, ?_, ?_⟩  -- audit:anon-ok `A5.I.DelCapOK` / `CapTyped` are `def`s of conjunctions
      · exact fun p b x y z w e => E.grow_en h1 (ht.1 p b x y z w e)
      · exact fun p b x y e => ⟨E.grow_en h1 (ht.2.1 p b x y e).2, E.grow_en h1 (ht.2.1 p b x y e).2⟩
      · intro p g e
        rw [E.replies_tcb hnt h1]
        exact ht.2.2 p g e
      · exact fun p r g b e => ⟨E.slotW_tcb hnt h1 (hcn p r g b e).1, fun i hi => E.slotW_tcb hnt h1 ((hcn p r g b e).2 i hi)⟩
      · exact fun p t n e => ⟨E.slotW_tcb hnt h1 (hz p t n e).1, fun i hi => E.slotW_tcb hnt h1 ((hz p t n e).2 i hi)⟩
      · intro p e
        exact (hT p).2 (Or.inl (hth p e))
      · intro p r g b e i hi
        exact Or.inl (by rw [eOS]; exact hin.1 p r g b e i hi)
      · intro p t n e i hi
        exact Or.inl (by rw [eOS]; exact hin.2 p t n e i hi)
    · have isThread : c = .Thread (bjA aligned (zA nt.val us) j) := by
        rw [new, hnt]; rfl
      rw [isThread]
      have hnew : bjA aligned (zA nt.val us) j ∈ H'.tcbs := (hT _).2 (Or.inr ⟨hd, j, hj, rfl⟩)
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> try contradiction
      rename_i p' e'
      injection e' with e''
      rw [← e'']
      exact hnew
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

end place2

/-- **`SysPlace` over the grown heap after a Thread creation, when the source Untyped lies in the kernel window.** -/
theorem S1aRtIn.sysPlace_tcb
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q)
    (inWin : RtWin p sb) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  unfold RtWin at inWin
  subst hd
  have eOS := E.os1_tcb hnt h1 hsp
  have hT := fun t => E.creation.tcbs_tcb hnt h1 (t := t)
  have R := UtDecP.of_live E.pre E.sys.sys E.place E.source E.sys.ln E.sys.vr E.sys.ly
  have pos : 0 < aligned.val :=
    lt_of_lt_of_le (E.sys.ly.ut0 slot E.place.src p sb fi E.sourceCap) E.creation.A.pa
  have top : layout.PPTR_BASE.val + 2 ^ 44 ≤ layout.PPTR_TOP.val := by
    rw [layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq]; norm_num
  have hz12 : (zA nt.val us).val = 12 := by rw [hnt]; simp [zA]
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
    omega
  have tcbWin : ∀ t ∈ H'.tcbs, layout.PPTR_BASE.val ≤ t.val ∧ t.val + 2 ^ 12 ≤ layout.PPTR_TOP.val := by
    intro t ht
    rcases (hT t).1 ht with ht0 | ⟨-, j, hj, rfl⟩
    · exact E.place.win.tcb t ht0
    · have at_j := bj_facts hj (E.creation.A.aw.trans E.creation.A.pf)
      rw [hz12] at at_j
      have low := E.creation.A.pa
      have high := E.creation.A.aw
      rw [hz12] at high
      omega
  have ty := E.slotTy_tcb hnt h1 hd hsp B
  exact
    { heap := E.heapOK
      os := E.creation.osok E.kept pos
      win := ⟨tcbWin, omegaWin⟩
      ty := ty
      core0 := E.place.core0
      ext := fun x hx hne => Or.inl (by rw [eOS]; exact E.place.ext x hx hne)
      src := Or.inl E.creation.src
      slotw := ⟨E.place.slotw.1, fun o a b => (E.place.slotw.2 o a b).elim
        (fun ⟨t, ht, K, hK, e⟩ => Or.inl ⟨t, E.creation.grow t .tcb (by rw [h1]; exact ht), K, hK, e⟩)
        (fun g => Or.inr ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩)⟩
      wu := by
        intro y hy
        rw [E.ksb]
        rcases hy with hy | hy
        · exact E.place.wu y (E.creation.os y hy)
        · have hk : (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := by
            subst hd
            exact (R.stz.2.2 slot R.src p sb fi R.cap).2
          obtain ⟨r1, r2⟩ := E.creation.newSl_region E.kept hy
          have wl : (layout.ks.WORK_UNITS).val < 788736 := by simp [layout.ks.WORK_UNITS]
          have hkw := E.sys.ly.ksw
          have hv : (wa (L.ksb s) layout.ks.WORK_UNITS).val = (L.ksb s).val + (layout.ks.WORK_UNITS).val := by
            rw [wa_val, Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          rintro ⟨h1', h2'⟩
          omega }

end Fl4ProofsA64.P1.W7.R.ST
