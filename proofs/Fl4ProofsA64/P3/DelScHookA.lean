/-
P3 (AArch64, delete hooks W4): **the SchedContext finaliser hook** `finHookScA : FinHookKA .schedContext`, at the
`W` / `Wx` / `Rd` / `Rz` of the other kinds. The cap's typing `H p = some (.sc _)` is the record's `capTy`, and that it
does not name the current core's idle SC is `ciSc`. A non-final cap is a no-op; a final one is `scFin_recA`.

Premises: [P] `hA`, `hCs`, `hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.DelScRecA
import Fl4ProofsA64.P3.DelNtfnHookA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

/-- **The SchedContext finaliser hook** (module docstring). -/
theorem finHookScA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .schedContext ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  obtain ⟨p, b, rfl⟩ : ∃ p b, c = .SchedContext p b := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl⟩
  have hf := hf trivial
  have eac : ac = absCapA (.SchedContext p b) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := hW
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hH : H p = some (.sc b.val) := (J.capTy _ hOSx).2.2.2.1 p b hc
  have hni := J.ciSc _ hOSx p b hc
  have hp : p ∈ Z.C := by
    rw [← J.scs]
    first
      | exact ⟨_, hH⟩
      | (change H p ∈ _; rw [hH]; simp)
      | simp [Heap.scs, hH]
  have unread : ¬ S1aR2Reads (capability.Cap.SchedContext p b) := fun h => h
  have rd : ∀ (s' : S) (a' : A) (σ' : State Unit) (G' : MdbGhostA) (Z' : XSetsA) (m' : McState),
      capA st s' (cslotAddrA sl) = .SchedContext p b →
      J7LA st (J7R2A st ar ipa) Z' H OS s' σ' m' →
      J7LA st (J7R2A st ar ipa) Z' H OS s' σ' m' ∧
        (DelRdA st Rv s' a' σ' G' (cslotAddrA sl) ∧ RdThA st OS s' (cslotAddrA sl)) ∧
        J7LA st (J7R2xA st ar ipa (cslotAddrA sl)) Z' H OS s' σ' m' := by
    intro s' a' σ' G' Z' m' e j
    refine ⟨j, ⟨delRdA_other (fun r g h => by rw [e] at h; cases h) (fun r g h => by rw [e] at h; cases h)
      (fun v h => by rw [e] at h; cases h), rdThA_of_ne fun t h => by rw [e] at h; cases h⟩,
      j.pinUnreadA (by rw [e]; exact unread)⟩
  have plain : ∀ d, fl4FinaliseCap (Z := Unit) ac d = finaliseCap ac d := fun d =>
    fl4FinaliseCap_plainA (by rw [eac]; intro h; exact h) d
  rw [fin_cap_eq_obj (by simp)]
  cases f
  · -- not final: nothing happens
    have e : objects.finalise_cap_object st ar s a (.SchedContext p b) false =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
    have hnoop : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ) ∈
        (fl4FinaliseCap (Z := Unit) ac false σ).1 := by
      have skip : ∀ f : SMonad Unit Unit, ((), σ) ∈ (NonDet.when (false = true) f σ).1 := fun f => by
        unfold NonDet.when
        rw [if_neg (by simp)]
        exact rfl
      rw [plain, eac]
      simp only [absCapA, finaliseCap]
      exact mem_bindA.2 ⟨((), σ), skip _, mem_bindA.2 ⟨((), σ), skip _, mem_bindA.2 ⟨((), σ), skip _,
        mem_bindA.2 ⟨((), σ), skip _, mem_bindA.2 ⟨((), σ), skip _, rfl⟩⟩⟩⟩⟩
    rw [e, WP.spec_ok]
    have rr := rd s a σ G _ m hc J.j7
    refine ⟨rfl, trivial, trivial, σ, G, ⟨false, hf, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, ?_, ?_,
      fun _ _ _ h => by cases h⟩
    · exact ⟨fun h => absurd (Or.inl rfl) h, fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, 
        J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩
    · exact fun _ => ⟨rr.2.1, m, rr.2.2⟩
  · -- final
    refine WP.spec_mono (J.scFin_recA (b := b) hp hni hA hCs h1 hmax htu) ?_
    rintro ⟨⟨rem, cl⟩, s', a'⟩ ⟨h0, ha, σ1, σ2, σ3, σ4, σ', Q', R', Ac', stack', m1, m2, m3, m4, m5, J', k, kb, cpu,
      F, vc, k6⟩
    dsimp only at h0 ha J' k kb cpu vc k6 ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    subst ha
    have caps : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => k.capA hy
    have hc' : capA st s' (cslotAddrA sl) = .SchedContext p b := (caps _ hOSx).trans hc
    have hmem : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ') ∈
        (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
      have run : ∀ (f : SMonad Unit Unit) (τ τ' : State Unit), ((), τ') ∈ (f τ).1 →
          ((), τ') ∈ (NonDet.when (true = true) f τ).1 := fun f τ τ' h => by
        unfold NonDet.when
        rw [if_pos rfl]
        exact h
      rw [plain, eac]
      simp only [absCapA, finaliseCap]
      exact mem_bindA.2 ⟨((), σ1), run _ _ _ m1, mem_bindA.2 ⟨((), σ2), run _ _ _ m2,
        mem_bindA.2 ⟨((), σ3), run _ _ _ m3, mem_bindA.2 ⟨((), σ4), run _ _ _ m4,
        mem_bindA.2 ⟨((), σ'), run _ _ _ m5, rfl⟩⟩⟩⟩⟩
    have D' : DStateA st Z.th OS s' σ' G := DStateA.keepOSA (Z := { Z with G := G, Q := Q', R := R', hw := hw }) D J' k
    have rr := rd s' a' σ' G _ m hc' J'.j7
    have W' : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)) s' a' σ' G :=
      ⟨⟨kb.trans hcore.1, cpu.trans hcore.2⟩, ⟨Q', R', hw, Ac', Bf, stack', J'.mapJ7A fun _ _ => trivial, (k6 D.sub (X.ghostA G Q R hw)).ghostA Z.G Z.Q Z.R Z.hw⟩,
        ParentAdjA.keepOS D.lk k hPA,
        ZombieTcbNoVcpuA.keepA caps J.zombieTcb (fun t ht => vc t (J.tcbs ▸ ht)) hZT,
        bufHold_sameA st hBH caps, ctOff_sameA st hCT kb caps, hFx.keepA st D.sub caps⟩
    refine ⟨rfl, trivial, trivial, σ', G, ⟨true, hf, hmem⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
      ⟨fun h => absurd (Or.inl rfl) h, fun _ => W'⟩, fun _ => ⟨rr.2.1, m, rr.2.2⟩, fun _ _ _ h => by cases h⟩

end

end

end Fl4ProofsA64.P3
