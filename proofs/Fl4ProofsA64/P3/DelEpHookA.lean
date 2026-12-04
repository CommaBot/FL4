/-
P3 (AArch64, delete hooks W3): **the Endpoint finaliser hook** `finHookEpA_atA`, in the `W` / `Wx` / `Rd` / `Rz` of the
other kinds. The cap's typing `H p = some .ep` is the record's `capTy`.

Premises: [P] `hCs` (the cores of `Z.Cs` are below `numNodes`), `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`, the single-core refinement view: the waiters' locality follows from the record,
`JStage3TA.onCore_single`). New module.
-/
import Fl4ProofsA64.P3.DelEpRecA
import Fl4ProofsA64.P3.DelNtfnHookA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

/-- **The Endpoint finaliser hook at a state**, `Std6A` carried when `b`. -/
theorem finHookEpA_atPA {ipa : U64} (s0 : S) (b : Prop)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : State Unit} {G : MdbGhostA} {sl : CslotPtr} {p b0 : U64} {b1 b2 b3 b4 : Bool}
    {ac : Fl4SpecA64.Cap} {f : Bool}
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXPA st (fun Bf s σ => b → Std6A st Z H OS Bf s σ) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G)
    (hsl : AbsSlotA Z.th sl) (hc : capA st s (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4)
    (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False)) (hac : CapEqA (.Endpoint p b0 b1 b2 b3 b4) ac)
    (hf : f = true ↔ isFinalCap' ac σ) (h1 : fl4A64Platform.numNodes = 1) :
    objects.finalise_cap st ar s a (.Endpoint p b0 b1 b2 b3 b4) f false ⦃ r =>
      r.1.1 = .Null ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) ∧
        DStateA st Z.th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4 ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA (DelJWQA st s0 (DelXPA st (fun Bf s σ => b → Std6A st Z H OS Bf s σ) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXPA st (fun Bf s σ => b → Std6A st Z H OS Bf s σ) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
          r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → DelRdXA st ar Z H OS ipa Rv r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q zt k, r.1.1 = .Zombie q zt k → DelRzA st r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  have eac : ac = absCapA (.Endpoint p b0 b1 b2 b3 b4) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, m, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := W
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hH : H p = some .ep := (J.capTy _ hOSx).1 p b0 b1 b2 b3 b4 hc
  have unread : ¬ S1aR2Reads (capability.Cap.Endpoint p b0 b1 b2 b3 b4) := fun h => h
  have rd : ∀ (s' : S) (a' : A) (σ' : State Unit) (G' : MdbGhostA) (Z' : XSetsA) (m' : McState),
      capA st s' (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4 →
      J7LA st (J7R2A st ar ipa) Z' H OS s' σ' m' →
      J7LA st (J7R2A st ar ipa) Z' H OS s' σ' m' ∧
        (DelRdA st Rv s' a' σ' G' (cslotAddrA sl) ∧ RdThA st OS s' (cslotAddrA sl)) ∧
        J7LA st (J7R2xA st ar ipa (cslotAddrA sl)) Z' H OS s' σ' m' := by
    intro s' a' σ' G' Z' m' e j
    refine ⟨j, ⟨delRdA_other (fun r g h => by rw [e] at h; cases h) (fun r g h => by rw [e] at h; cases h)
      (fun v h => by rw [e] at h; cases h), rdThA_of_ne fun t h => by rw [e] at h; cases h⟩,
      j.pinUnreadA (by rw [e]; exact unread)⟩
  rw [fin_cap_eq_obj (by simp)]
  cases f
  · -- not final: nothing happens
    have e : objects.finalise_cap_object st ar s a (.Endpoint p b0 b1 b2 b3 b4) false =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
    have hnoop : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ) ∈
        (fl4FinaliseCap (Z := Unit) ac false σ).1 := by
      rw [eac]
      simp only [absCapA]
      rw [fl4FinaliseCap_plainA (by intro h; exact h)]
      exact mem_bindA.2 ⟨((), σ), rfl, rfl⟩
    rw [e, WP.spec_ok]
    have rr := rd s a σ G _ m hc J.j7
    refine ⟨rfl, trivial, trivial, σ, G, ⟨false, hf, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, ?_, ?_,
      fun _ _ _ h => by cases h⟩
    · exact ⟨fun h => absurd (Or.inl rfl) h, fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, m,
        J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩
    · exact fun _ => ⟨rr.2.1, m, rr.2.2⟩
  · -- final
    refine WP.spec_mono (J.epFin_rec6A (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) hH hCs hmb hmax htu
      (fun _ _ t ht _ => J.onCore_single hCs h1 ht)) ?_
    rintro ⟨⟨rem, cl⟩, s', a'⟩ ⟨h0, ha, σ3, Q', R', h3, J', k, kb, cpu, F, vc, k6⟩
    dsimp only at h0 ha J' k kb cpu vc k6 ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    subst ha
    have caps : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => k.capA hy
    have hc' : capA st s' (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4 := (caps _ hOSx).trans hc
    have hmem : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ3) ∈
        (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
      rw [eac]
      simp only [absCapA]
      rw [fl4FinaliseCap_plainA (by intro h; exact h)]
      exact mem_bindA.2 ⟨((), σ3), h3, rfl⟩
    have D' : DStateA st Z.th OS s' σ3 G := DStateA.keepOSA (Z := { Z with G := G, Q := Q', R := R', hw := hw }) D J' k
    have rr := rd s' a' σ3 G _ m hc' J'.j7
    have W' : DelJWQA st s0 (DelXPA st (fun Bf s σ => b → Std6A st Z H OS Bf s σ) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)) s' a' σ3 G :=
      ⟨⟨kb.trans hcore.1, cpu.trans hcore.2⟩, ⟨Q', R', hw, Ac, Bf, stack, m, J'.mapJ7A fun _ _ => trivial, fun hb => (k6 D.sub ((X hb).ghostA G Q R hw)).ghostA Z.G Z.Q Z.R Z.hw⟩,
        ParentAdjA.keepOS D.lk k hPA,
        ZombieTcbNoVcpuA.keepA caps J.zombieTcb (fun t ht => vc t (J.tcbs ▸ ht)) hZT,
        bufHold_sameA st hBH caps, ctOff_sameA st hCT kb caps, hFx.keepA st D.sub caps⟩
    refine ⟨rfl, trivial, trivial, σ3, G, ⟨true, hf, hmem⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
      ⟨fun h => absurd (Or.inl rfl) h, fun _ => W'⟩, fun _ => ⟨rr.2.1, m, rr.2.2⟩, fun _ _ _ h => by cases h⟩

/-- **The Endpoint finaliser hook at a state** (module docstring). -/
theorem finHookEpA_atA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : State Unit} {G : MdbGhostA} {sl : CslotPtr} {p b0 : U64} {b1 b2 b3 b4 : Bool}
    {ac : Fl4SpecA64.Cap} {f : Bool}
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G)
    (hsl : AbsSlotA Z.th sl) (hc : capA st s (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4)
    (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False)) (hac : CapEqA (.Endpoint p b0 b1 b2 b3 b4) ac)
    (hf : f = true ↔ isFinalCap' ac σ) (h1 : fl4A64Platform.numNodes = 1) :
    objects.finalise_cap st ar s a (.Endpoint p b0 b1 b2 b3 b4) f false ⦃ r =>
      r.1.1 = .Null ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) ∧
        DStateA st Z.th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4 ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
          r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → DelRdXA st ar Z H OS ipa Rv r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q zt k, r.1.1 = .Zombie q zt k → DelRzA st r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  rw [← delXPA_falseA st (fun Bf s σ => Std6A st Z H OS Bf s σ)] at W ⊢
  rw [← delXPA_falseA st (fun Bf s σ => Std6A st Z H OS Bf s σ)]
  exact finHookEpA_atPA s0 False Rv hCs hmb hmax htu D W hsl hc hg hac hf h1

/-- **The Endpoint finaliser hook**, `Std6A` carried when `b`. -/
theorem finHookEpPA {ipa : U64} (s0 : S) (b : Prop)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .endpoint ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXPA st (fun Bf s σ => b → Std6A st Z H OS Bf s σ) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXPA st (fun Bf s σ => b → Std6A st Z H OS Bf s σ) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  obtain ⟨p, b0, b1, b2, b3, b4, rfl⟩ : ∃ p b0 b1 b2 b3 b4, c = .Endpoint p b0 b1 b2 b3 b4 := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, _, _, _, rfl⟩
  exact finHookEpA_atPA s0 b Rv hCs hmb hmax htu D hW hsl hc hg hac (hf trivial) h1

/-- **The Endpoint finaliser hook** (module docstring). -/
theorem finHookEpA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .endpoint ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  rw [← delXPA_falseA st (fun Bf s σ => Std6A st Z H OS Bf s σ),
    ← delXPA_falseA st (fun Bf s σ => Std6A st Z H OS Bf s σ)]
  exact finHookEpPA s0 False Rv hCs hmb hmax htu h1

end

end

end Fl4ProofsA64.P3
