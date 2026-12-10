/-
P3 (AArch64, merge line, D8 step 5 (iii)): **the CNode Move / Mutate arm** — the caller's Restart, then
`cdt::move_cap`, against l4v `cap_move`, keeps `JStage3A`.

* `UnmPtSpecA.derivA`, `SchedPageA.derivBackA`: the table-reading fields across derived caps.
* `capMove_outA`: what every outcome of `cap_move` does to the CDT, the original flags, the heap and the machine.
* `JStage3A.cnodeMoveA`: the arm. Its case hypotheses are the decode's facts about the new cap and the two slots;
  its final-state hypotheses are `SysL` and J7 (Option A/X). Both slots are CNode slots (`hCs`, `hCd`: what the
  `cspace` lookups return), so neither is a TCB's IPC-buffer slot (`P3/CnSlotSbA`).
* `updCapData_trueA` / `updCapData_true_okA`: Mutate's new cap (`update_cap_data true`) is `Null` or derived with the
  same shape, badge and IRQ, discharging `hD` / `hal` / `hsh` / `hbd` / `hirq` for Mutate (Move: `nc` is the cap).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3CnMoveA
import Fl4ProofsA64.P3.Stage3ArmFrUnmA
import Fl4ProofsA64.P3.InsDisA
import Fl4ProofsA64.P3.CnSlotSbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A table page after derived-cap writes is one before: derivation keeps every table cap. -/
theorem SchedPageA.derivBackA {Z Z' : XSetsA} {OS : Set U64} {s s' : S} (F : CapsFromA st OS s s')
    (e1 : Z'.Pp = Z.Pp) (e2 : Z'.S1 = Z.S1) (e3 : Z'.T2 = Z.T2) (e4 : Z'.X = Z.X) (e5 : Z'.Y = Z.Y)
    {q : U64} (h : SchedPageA st Z' OS s' q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rw [e1, e2, e3, e4, e5] at h
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    have fx : ∀ c : capability.Cap, FixedCapA c → c ≠ .Null → capA st s' u = c → ∃ v ∈ OS, capA st s v = c :=
      fun c hc hn e => F.fixed hu hc hn e
    rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, e'⟩ | ⟨y, a', h, e'⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inl ⟨_, _, _, e⟩⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inl ⟨_, _, e⟩)⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨_, _, e⟩))⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨q', _, _, e, e'⟩)))⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, _, e, e'⟩)))⟩

/-- **J9 across derived-cap writes** that keep the table words and the arch objects. -/
theorem UnmPtSpecA.derivA {Z Z' : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (F : CapsFromA st OS s s') (HS : SpecSlotA σ σ') (hks : L.ksb s' = L.ksb s)
    (hcpu : L.cpu s' = L.cpu s) {Pt : Set U64} (mem : VsKeep st (L.ksb s) Pt s s')
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt)
    (off : ∀ p, TabOffA (L := L) Z m s p → TabOffA (L := L) Z' m s' p)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z' m OS s' σ' := by
  have word : ∀ q ∈ Pt, ∀ i : U64, i.val < 512 → L.mem s' (peAF q i) = L.mem s (peAF q i) := fun q hq i hi =>
    mem _ (Or.inl ⟨q, hq, core.num.U64.wrapping_mul i 8#u64, by rw [wm8_valA hi]; omega,
      by rw [wm8_valA hi]; omega, rfl⟩)
  have kk : ∀ q ao, σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao) := fun q ao h =>
    HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have tab : ∀ ty q, q ∈ Pt → UnmTabA st Z m s σ ty q → UnmTabA st Z' m s' σ' ty q := fun ty q hq h => by
    obtain ⟨t, k1, k2, k3⟩ := h.spec
    exact ⟨fun i hi => by rw [word q hq i hi]; exact h.inv i hi, ⟨t, kk _ _ k1, k2, k3⟩, off _ h.off⟩
  have bk : ∀ u ∈ OS, ∀ c : capability.Cap, FixedCapA c → c ≠ .Null → capA st s' u = c →
      ∃ v ∈ OS, capA st s v = c := fun u hu c hc hn e => F.fixed hu hc hn e
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inl ⟨_, _, _, o⟩⟩)))))))) (h.pt v hv q asid va o)
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (h.vs v hv q asid o)
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 v hv q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun i hi => ?_, es, kk _ _ k1, k2⟩
    by_cases hlo : i.val < 512
    · rw [word q l0 i hlo]; exact h0.inv i hi
    · obtain ⟨j, hj, ej⟩ := peAF_hiA q i (by omega) hi
      have := h0.inv i hi
      rw [ej] at this ⊢
      rw [word _ l1 j hj]; exact this
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv v hv q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    exact ⟨fun i hi => by rw [word _ l1 i hi]; exact h0.inv i hi, l, kk _ _ k1, k2⟩

/-- **Every outcome of `cap_move`** (the inversion of `capMove_memA`): two `set_cap`s, then the CDT and original-cap
updates; the extended state aside. -/
theorem capMove_outA {σ σ' : State Unit} {a : Cap} {src dst : CslotPtr}
    (h : ((), σ') ∈ (capMove (Z := Unit) a src dst σ).1) :
    ∃ σ1 σ2, ((), σ1) ∈ (setCap (Z := Unit) a dst σ).1 ∧ ((), σ2) ∈ (setCap (Z := Unit) .nullCap src σ1).1 ∧
      σ'.cdt = (moveFinA σ2 src dst).cdt ∧ σ'.isOriginalCap = (moveFinA σ2 src dst).isOriginalCap ∧
      σ'.kheap = σ2.kheap ∧ σ'.machineState = σ2.machineState := by
  unfold capMove at h
  obtain ⟨⟨_, σ1⟩, h1, h⟩ := mem_bindA.1 h
  obtain ⟨⟨_, σ2⟩, h2, h⟩ := mem_bindA.1 h
  refine ⟨σ1, σ2, h1, h2, ?_⟩
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt src, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt dst, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt src, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (Function.update (Function.update σ2.cdt dst (σ2.cdt src)) src none, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  unfold setCdt at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = (σ2, σ2) := hy
  obtain rfl : x = _ := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  unfold doExtendedOp at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = _ := hy
  obtain ⟨z, hz, hx⟩ := mem_bindA.1 hx
  have ez := hz.2
  obtain rfl : x = _ := hx
  rw [ez] at h
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = _ := hx
  unfold setOriginal at h
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = _ := hy
  obtain rfl : x = _ := hx
  obtain ⟨y, hy, h⟩ := mem_bindA.1 h
  obtain rfl : y = _ := hy
  have e := (Prod.mk.inj h).2
  subst e
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A cap after a slot-only step whose objects hold old caps or `Q` ones is an old one of that slot, or a `Q` one. -/
theorem specCapAtA_orA {σ σ2 : Fl4SpecA64.State Unit} {Q : Fl4SpecA64.CslotPtr → Fl4SpecA64.Cap → Prop}
    (HS : SpecSlotA σ σ2)
    (H : ∀ p o', σ2.kheap p = some o' → ∃ o, σ.kheap p = some o ∧
      (∀ b c, Fl4SpecA64.capOf o' b = some c → Q (p, b) c ∨ Fl4SpecA64.capOf o b = some c) ∧
      ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs)) :
    ∀ sl a, specCapAtA σ2 sl = some a → specCapAtA σ sl = some a ∨ Q sl a := by
  intro sl a hs
  cases k1 : σ2.kheap sl.1 with
  | none => unfold specCapAtA at hs; rw [k1] at hs; cases hs
  | some o' =>
    obtain ⟨o, k0, hc, hw⟩ := H _ _ k1
    have key : Fl4SpecA64.capOf o' sl.2 = some a → Q sl a ∨ Fl4SpecA64.capOf o sl.2 = some a := hc _ _
    rcases HS.kh sl.1 with e' | ⟨r, cs, cs', e1, e2⟩ | ⟨y, y', e1, e2, -⟩
    · rw [k1, k0] at e'; cases e'
      left; unfold specCapAtA at hs ⊢; rw [k1] at hs; rwa [k0]
    · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
      unfold specCapAtA at hs ⊢
      rw [k1] at hs; rw [k0]
      simp only at hs ⊢
      split at hs
      case isFalse => cases hs
      case isTrue hwf =>
        have w2 := (hw r).1 ⟨cs', rfl, hwf⟩
        obtain ⟨cs2, e3, w3⟩ := w2
        cases e3
        rw [if_pos w3]
        rcases key hs with e | hh
        · exact Or.inr e
        · exact Or.inl hh
    · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
      unfold specCapAtA at hs ⊢
      rw [k1] at hs; rw [k0]
      rcases key hs with e | hh
      · exact Or.inr e
      · exact Or.inl hh

/-- The objects after a `set_cap`: the old caps, or the written one at the written slot. -/
theorem setCap_objsA {sc : Fl4SpecA64.Cap} {cte : Fl4SpecA64.CslotPtr} {σ σ2 : Fl4SpecA64.State Unit}
    (h : ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1) : ∀ p o', σ2.kheap p = some o' → ∃ o, σ.kheap p = some o ∧
      (∀ b c, Fl4SpecA64.capOf o' b = some c → ((p, b) = cte ∧ c = sc) ∨ Fl4SpecA64.capOf o b = some c) ∧
      ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) := by
  intro p o2 h2
  obtain ⟨o, o', hk, hσ, hc, hw⟩ := setCap_memA (p := cte.1) (cref := cte.2) h
  have k2 : σ2.kheap = Function.update σ.kheap cte.1 (some o') := by
    have := congrArg (fun x : Fl4SpecA64.State Unit => x.kheap) hσ
    simpa using this
  by_cases e : p = cte.1
  · subst e
    rw [k2, Function.update_self] at h2
    cases h2
    refine ⟨o, hk, fun b c hb => ?_, hw⟩
    rcases hc b c hb with ⟨e1, e2⟩ | h
    · exact Or.inl ⟨by rw [e1], e2⟩
    · exact Or.inr h
  · rw [k2, Function.update_of_ne e] at h2
    exact ⟨o2, h2, fun _ _ h => Or.inr h, fun _ => Iff.rfl⟩

/-- **Mutate's (and Rotate's) new cap**, `update_cap_data true` (cnode.rs `copied_cap`, `decode_rotate`): `Null`
(an endpoint or notification cap: `preserve` refuses a badge), or a cap derived from the old one with the same
shape, badge and IRQ — a CNode cap's guard is the only field it changes. So `cnodeMoveA`'s `hD` / `hsh` / `hbd` /
`hirq` hold for Mutate too. -/
theorem updCapData_trueA (d : U64) (c : capability.Cap) :
    objects.update_cap_data true d c ⦃ m => m = .Null ∨ (Fl4ProofsA64.P3.DerivA m c ∧
      Fl4ProofsA64.P1.W7.R.ST.shapeA m = Fl4ProofsA64.P1.W7.R.ST.shapeA c ∧ badgeA m = badgeA c ∧
      ∀ i, m = .IrqHandler i ↔ c = .IrqHandler i) ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (Or.inl rfl)
    · rename_i h; exact absurd trivial h
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (Or.inl rfl)
    · rename_i h; exact absurd trivial h
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 (Or.inl rfl)
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine (WP.spec_ok _).2 (Or.inr ⟨Fl4ProofsA64.P3.DerivA.cnode _ _ _ _ _ _, rfl, rfl, fun i => ?_⟩)
      constructor <;> intro h <;> cases h
  all_goals (simp only [objects.update_cap_data]
             exact (WP.spec_ok _).2 (Or.inr ⟨.refl _, rfl, rfl, fun _ => Iff.rfl⟩))

/-- `updCapData_trueA` at an `ok` outcome, with `UA` (A64 P1's `update_cap_data.ua`). -/
theorem updCapData_true_okA {d : U64} {c nc : capability.Cap} (h : objects.update_cap_data true d c = ok nc)
    (hn : nc ≠ .Null) : Fl4ProofsA64.P3.DerivA nc c ∧ UA nc c ∧
      Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA c ∧ badgeA nc = badgeA c ∧
      ∀ i, nc = .IrqHandler i ↔ c = .IrqHandler i := by
  have h1 := updCapData_trueA d c
  have h2 := objects.update_cap_data.ua true d c
  rw [h] at h1 h2
  rcases (WP.spec_ok _).1 h1 with e | ⟨a, b, c', e⟩
  · exact absurd e hn
  rcases (WP.spec_ok _).1 h2 with e' | ⟨u, -⟩
  · exact absurd e' hn
  exact ⟨a, u, b, c', e⟩

/-- A derived cap is a page-table cap only if it is the source. -/
theorem PtSrcA.of_deriv {th : TypedHeapA} {S1 T2 : Set U64} {s : S} {src : U64} {nc : capability.Cap}
    (hsS : IsSlotA th src) (hD : Fl4ProofsA64.P3.DerivA nc (capA st s src)) : PtSrcA th S1 T2 (L.mem s) nc := by
  intro ptr asid va mp h
  refine Or.inl ⟨src, hsS, ?_⟩
  subst h
  rw [capAtA_eq (st := st)]
  generalize capA st s src = c at hD ⊢
  cases hD
  rfl

/-- A derived cap is a root-kind cap only if it is the source. -/
theorem DerivA.root_of {nc c : capability.Cap} (h : Fl4ProofsA64.P3.DerivA nc c) {r : U64} (hk : RootKindA r nc) :
    nc = c := by
  cases h <;> first | rfl | (exfalso; rcases hk with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e)

/-- A derived cap is a `PageTable` cap only if it is the source. -/
theorem DerivA.pt_of {nc c : capability.Cap} (h : Fl4ProofsA64.P3.DerivA nc c) {r : U64} (hk : PtKindA r nc) :
    nc = c := by
  cases h <;> first | rfl | (exfalso; obtain ⟨_, _, _, e⟩ := hk; cases e)

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across the CNode Move / Mutate arm** (module docstring). -/
theorem JStage3A.cnodeMoveA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64} (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {ac : Fl4SpecA64.Cap} (hca : CapRelA nc ac) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : DerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd : badgeA nc = badgeA (capA st s (cslotAddrA ss)))
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hno : CapObjOkA Z nc) (hok : CapOkA σ.interruptIrqNode sd ac) (hsci : NoIdleCapV m n ac)
    (symL : ∀ s2, cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss)
      (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss)
      (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) →
      cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (capMove (Z := Unit) ac ss sd (stUpdA σ σ.curThread x .restart)).1 →
      J7A st (J7R2A st ar nA) { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } H OS s2 σ2 m) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (capMove (Z := Unit) ac ss sd (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAd : AbsSlotA Z.th sd := ⟨pd, hCd.1, Or.inl hCd.2⟩
  obtain ⟨x, hk, heq, -, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 sysl symL j7 ⊢
  generalize hσ1 : stUpdA σ σ.curThread x .restart = σ1 at J1 j7 ⊢
  have hirqN : σ1.interruptIrqNode = σ.interruptIrqNode := by rw [← hσ1]; rfl
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := RS.sub _ hsS
  have xd : cslotAddrA sd ∈ OS := RS.sub _ hdS
  have cs1 : capA st s1 (cslotAddrA ss) = capA st s (cslotAddrA ss) := hOS1.capA xs
  have cd1 : capA st s1 (cslotAddrA sd) = .Null := (hOS1.capA xd).trans hdn
  rw [← cs1] at hsn hD hal hsh hbd hirq
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e => hsn (e ▸ cd1)
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  have F0 := hTr.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hTr.lk.members y).1 hy).1
  have hsG : cslotAddrA ss ∈ Z.G.chains.flatten := (hTr.lk.members _).2 ⟨xs, hsn⟩
  have mv := WP.spec_and (WP.spec_and (WP.spec_and
    (cap_move_refinesA s1 σ1 Z.G J1.j.1.st J1.j.1.cdt hP hO hTr J1.j5.2.1 hnul hAs hAd hsn cd1 hdc hca hw hn hal)
    (moveCap_osA hO xs xd (fun h => inOS _ (F0.pvm _ hsG h)) (fun h => inOS _ (F0.nxm _ hsG h))))
    (moveCap_revT hO hTr xs xd hsd hsn hw))
    (J5A.moveA (σ' := σ1) (m := m) (m' := m) hO J1.j5 hTr xs xd hsd hsS hdS hsn cd1 hdc hw hn hal hsh hbd hirq
      (fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))))
  obtain ⟨s2, hs2, ⟨⟨⟨σ2, hm, hst, hcdt, -, HS, hcs⟩, -⟩, hrk, hrd⟩, w, ed, es, ek, -⟩ := spec_existsA mv
  have jx : JAtZAX (L := L) AR { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } s2 a σ2 m := by
    refine J1.j.of_slotWrites w (fun b hb' hb => hoff b hb hb') hfal _ HS hst hcdt (fun y hy => ?_)
      (PtClosedA.ofTab (PtCapClosedA.of_three (PtSrcA.of_deriv hsS hD) hcs)
        (TabClosedA.of_mv (ss := cslotAddrA ss) (sd := cslotAddrA sd) (nc := nc)
          (by rw [capAtA_eq (st := st)]; exact es)
          (by rw [capAtA_eq (st := st)]; exact ed) hsS
          (fun y hy e1 e2 => by rw [capAtA_eq (st := st), capAtA_eq (st := st)]; exact ek y (J1.j5.2.1 y hy) e1 e2)
          (by rw [capAtA_eq (st := st)]
              exact RootMvA.of_der (fun r hk => hD.root_of hk) (fun r hk => hD.pt_of hk))))
    rcases hcs y hy with e | e | e <;> rw [e]
    · exact CapObjOkA.null Z
    · exact J1.j.capObj hy
    · exact hno
  have j5' : J5A st { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } H OS s2 σ2 m := by
    obtain ⟨s2', hs2', -, -, -, -, J5'⟩ := spec_existsA
      (J5A.moveA (σ' := σ2) (m := m) (m' := m) hO J1.j5 hTr xs xd hsd hsS hdS hsn cd1 hdc hw hn hal hsh hbd hirq
        (fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))))
    rw [hs2] at hs2'; have e := okinj hs2'; subst e; exact J5'
  have F : CapsFromA st OS s1 s2 := CapsFromA.of_moveA xs xd hsd hD cd1 ed es ek hal hrk hrd
  -- the spec side
  obtain ⟨σa, σb, h1, h2, ecdt, eorig, ekh, ems⟩ := capMove_outA hm
  obtain ⟨c1, o1, m1⟩ := setCap_keepsA h1
  obtain ⟨c2, o2, m2⟩ := setCap_keepsA h2
  have W1 := setCap_wfA _ _ _ _ h1
  have W2 := setCap_wfA _ _ _ _ h2
  have Wb : WfKeepA σ1 σb := W1.trans W2
  have W : WfKeepA σ1 σ2 := Wb.trans (WfKeepA.of_kheap ekh)
  have hms : σ2.machineState = σ1.machineState := by rw [ems, m2, m1]
  have kd : σ1.kheap sd.1 ≠ none := by
    obtain ⟨o, -, hk0, -⟩ := setCap_memA (p := sd.1) (cref := sd.2) h1
    rw [hk0]; simp
  have ks : σ1.kheap ss.1 ≠ none := by
    obtain ⟨c, -, hr⟩ := J1.j.1.st.getAbsA hAs
    obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hAs
    · obtain ⟨cs, hk0, -⟩ := J1.j.1.st.cnode p _ hc
      rw [e1, hk0]; simp
    · obtain ⟨y, hk0, -⟩ := J1.j.1.st.tcb p ht
      rw [e1, hk0]; simp
  have hne : ss ≠ sd := fun e => hsd (by rw [e])
  have cdtE : ∀ x y, σ2.cdt x = some y → (x = sd ∨ σ1.cdt x ≠ none) ∧ (y = sd ∨ ∃ x0, σ1.cdt x0 = some y) := by
    intro p q h
    rw [ecdt] at h
    unfold moveFinA at h
    simp only [c2, c1] at h
    by_cases ep : p = ss
    · subst ep
      rw [Function.update_self] at h
      simp at h
    rw [Function.update_of_ne ep] at h
    by_cases ed' : p = sd
    · subst ed'
      rw [Function.update_self] at h
      split at h
      · cases h; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr ⟨ss, h⟩⟩
    rw [Function.update_of_ne ed'] at h
    split at h
    · rename_i h'
      cases h; exact ⟨Or.inr (by rw [h']; simp), Or.inl rfl⟩
    · exact ⟨Or.inr (by rw [h]; simp), Or.inr ⟨p, h⟩⟩
  have hcdtS : ∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ1.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ1.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0) := by
    intro p q h sl hsl
    obtain ⟨hp, hq⟩ := cdtE p q h
    rcases hsl with rfl | rfl
    · rcases hp with e | e
      · exact Or.inl (e ▸ kd)
      · obtain ⟨y0, h0⟩ := Option.ne_none_iff_exists'.1 e
        exact Or.inr ⟨_, y0, h0, Or.inl rfl⟩
    · rcases hq with e | ⟨x0, h0⟩
      · exact Or.inl (e ▸ kd)
      · exact Or.inr ⟨x0, _, h0, Or.inr rfl⟩
  have orig2 : σ2.isOriginalCap =
      Function.update (Function.update σ1.isOriginalCap sd (σ1.isOriginalCap ss)) ss false := by
    rw [eorig]; unfold moveFinA; simp only [o2, o1]
  have origE : ∀ p, σ2.isOriginalCap p = true → p ≠ ss ∧ (p = sd ∧ σ1.isOriginalCap ss = true ∨
      p ≠ sd ∧ σ1.isOriginalCap p = true) := by
    intro p h
    rw [orig2] at h
    have ep : p ≠ ss := fun e => by rw [e, Function.update_self] at h; cases h
    rw [Function.update_of_ne ep] at h
    by_cases ed' : p = sd
    · rw [ed', Function.update_self] at h; exact ⟨ep, Or.inl ⟨ed', h⟩⟩
    · rw [Function.update_of_ne ed'] at h; exact ⟨ep, Or.inr ⟨ed', h⟩⟩
  have horig : ∀ p, σ2.isOriginalCap p = true → σ1.kheap p.1 ≠ none ∨ σ1.isOriginalCap p = true := fun p h => by
    rcases (origE p h).2 with ⟨e, -⟩ | ⟨-, e⟩
    · exact Or.inl (e ▸ kd)
    · exact Or.inr e
  have origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z.th sl := fun p h => by
    rcases (origE p h).2 with ⟨e, -⟩ | ⟨-, e⟩
    · exact e ▸ hAd
    · exact J1.origLive p e
  -- spec caps
  have capb : ∀ sl, specCapAtA σ2 sl = specCapAtA σb sl := fun sl => by unfold specCapAtA; rw [ekh]
  have capE : ∀ sl c, specCapAtA σ2 sl = some c →
      specCapAtA σ1 sl = some c ∨ (sl = sd ∧ c = ac) ∨ (sl = ss ∧ c = .nullCap) := by
    refine specCapAtA_orA (Q := fun sl c => (sl = sd ∧ c = ac) ∨ (sl = ss ∧ c = .nullCap)) HS (fun p o h => ?_)
    rw [ekh] at h
    obtain ⟨ob, kb, cb, wb⟩ := setCap_objsA h2 p o h
    obtain ⟨oa, ka, ca, wa'⟩ := setCap_objsA h1 p ob kb
    refine ⟨oa, ka, fun b c hb => ?_, fun n => (wb n).trans (wa' n)⟩
    rcases cb b c hb with h | h
    · exact Or.inl (Or.inr h)
    · rcases ca b c h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hsc : ∀ sl c, specCapAtA σ2 sl = some c → (∃ sl0, specCapAtA σ1 sl0 = some c) ∨ NoIdleCapV m n c :=
    fun sl c h => by
      rcases capE sl c h with h | ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inl ⟨sl, h⟩
      · exact Or.inr (e ▸ hsci)
      · exact Or.inr (by rw [e]; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩)
  have nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := fun sl h => by
    by_cases es' : sl = ss
    · rw [orig2, es', Function.update_self]
    by_cases ed' : sl = sd
    · exfalso
      rw [ed'] at h
      have cd2 : capAtA (L.mem s2) (cslotAddrA sd) = nc := ed
      have key : ∀ c, specCapAtA σ2 sd = some c → CapRelA (capAtA (L.mem s2) (cslotAddrA sd)) c → False := by
        intro c e hr
        rw [h] at e; cases e
        rw [cd2] at hr
        exact CapRelA.ne_null hr hn rfl
      obtain ⟨o, idx⟩ := sd
      obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hAd
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk2, hwf, hr⟩ := jx.1.st.cnode p _ hc
        obtain ⟨c, hcc, hrel⟩ := hr idx rfl
        exact key c (by unfold specCapAtA; simp only [hk2]; rw [if_pos hwf]; exact hcc) hrel
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk2, hr⟩ := jx.1.st.tcb p ht
        obtain ⟨c, hcc, hrel⟩ := hr i hi
        refine key c (by unfold specCapAtA; simp only [hk2]; exact hcc) ?_
        unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel
    rcases capE sl _ h with h | ⟨e, -⟩ | ⟨e, -⟩
    · rw [orig2, Function.update_of_ne es', Function.update_of_ne ed']
      exact J1.nullOrig sl h
    · exact absurd e ed'
    · exact absurd e es'
  -- the buffer slots, the tables
  have wA : WritesIn st s1 s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, capA st s2 (sbWordA t) = capA st s1 (sbWordA t) := fun t ht =>
    ek _ (sbS t ht) (cnSlot_ne_sbA hP hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_sbA hP hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s1 (ibWordA t) :=
    fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover : BufCover st Z.T Bf s2 σ2 := BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
    (fun t ht => (J1.j.1.thT t).2 ht) HS ib (fun t ht => by rw [sbK t ht]; exact .refl _)
  have bufNative : BufNativeA Z.T (L.mem s2) := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
    rw [sbK t ht] at h
    have hb := J1.bufNative t ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s1) Pt →
      VsKeep st (L.ksb s1) Pt s1 s2 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } m OS s2 σ2 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
    exact UnmPtSpecA.derivA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd), S1 := ∅ }) rfl rfl (fun _ h => h)
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J1.unmPt
  have bufOff : BufOffA st { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } OS s2 Bf :=
    ⟨J1.bufOff.os, fun b hb => by rw [w.1]; exact J1.bufOff.vs b hb,
      fun b hb q hq => J1.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepC rfl rfl fun t ht _ => sbK t ht⟩
  have sinv : SInvXA σ2 m n := J1.sinv.capMove (by rw [hirqN]; exact hok) hm
  have hm0 : ((), σ2) ∈ (capMove (Z := Unit) ac ss sd (stUpdA σ σ.curThread x .restart)).1 := by rw [hσ1]; exact hm
  have hm' := j7 x s2 σ2 hk hs2 hm0
  refine ⟨x, s2, σ2, hk, heq, hs2, hm0, ?_⟩
  have hfh : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s1 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_fhA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_fhA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_fhA J1.j.1.place hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have htmo : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s1 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_tmoA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_tmoA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_tmoA J1.j.1.place hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have hvt : IdleSlotNewA σ1 σ2 m n := IdleSlotNewA.of_cnodeA J1.sidle fun sl c h => by
    rcases capE sl c h with h | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl h
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode pd _ hCd.2
      exact Or.inr ⟨_, cs, by rw [e, hCd.1]; exact hk1⟩
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      exact Or.inr ⟨_, cs, by rw [e, hCs.1]; exact hk1⟩
  refine ⟨?_, by rw [hσ1]; exact Sched.BodyKeepA.ofSlot HS hms⟩
  exact J1.of_capDerivA (hsub := J1.j5.2.1) (hnul := J1.j5.2.2) (hfh := hfh) (htmo := htmo) (hvt := hvt)
    (symL := symL s2 hs2) (G' := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd)) w F HS W hms hoff hfal hcdtS horig
    origLive nullOrig hsc (sysl s2 hs2) jx sinv bufCover bufNative unmPt bufOff j5' hm'

end

end

end Fl4ProofsA64.P3
