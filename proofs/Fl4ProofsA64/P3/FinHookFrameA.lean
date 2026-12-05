/-
P3 (AArch64, delete hooks W1; contract E1–E7): **the Frame finaliser hook** `finHookFrameA : FinHookKA .frame` at
the loop record `DelJWQA s0 (DelXA6 … (J5A st) (J7LA st (J7R2A st ar ipa)))`.

An unmapped frame changes nothing on either side; a mapped one's unmap is `P3/DelFrameLeafA`'s leaf, the record goes
across by `P3/DelZeroKeepA`, and A64 P1's R2 part of `J7` by `S1aR2.clearing` over `s1aFrameRemove`'s footprint. A
final device frame's `retire_dma_frame` is a no-op under `PlainStore` [P] (frame masks `(0, 0)`).

Named premises: as `P3/FinHookPtA`'s (`BufOffTabA` [J], `ArchKeepsA`, `S2IpaE`, `P0.ArchTotal` / `ArchPlat` [P]) and
`PlainStore` [P]. Decode-site hypotheses as there. New module. `Std6A` across the unmap by `Std6GA.vsZeroA`.
-/
import Fl4ProofsA64.P3.DelFrameLeafA
import Fl4ProofsA64.P3.FinHookPtA
import Fl4ProofsA64.P1.S1aR2FinAlias
import Fl4ProofsA64.P1.S1aR2FrameRemove
import Fl4ProofsA64.P3.DelRdXA
import Fl4ProofsA64.P3.DelRec6A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

/-- A zero write inside the stage-1 tables outside `Hr` or the stage-2 granules keeps or clears the VSpace words and
keeps every HighVSpace root's reserved word. -/
theorem s1aWordsKeptA {Pt Pp Tb Hr Te : Set U64} {Lv bits : U64 → Nat} {kb : U64} {s q : S}
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits kb) (aligned : ∀ b, VsR kb Pt b → Aligned b)
    (write : Wr0 st (TbO Tb Hr ∪ Gran Te bits) s q) : VsZ st kb Pt s q ∧ HrW st Hr s q := by
  have covers : TbO Tb Hr ∪ Gran Te bits ⊆ Pt := Set.union_subset (tbo_sub.trans place.tables) place.granules
  refine ⟨Wr0.vsz aligned covers write, Wr0.hrw (fun b hb => aligned b (Or.inl (ptw_mono covers hb)))
    (fun r hr => aligned _ (Or.inl ⟨r, place.tables (place.high.sub hr), 4088#u64, by simp, by simp, rfl⟩))
    ?_ write⟩
  intro b hb r hr eq
  rcases ptw_union hb with htb | hte
  · obtain ⟨t, ht, o, ho, al, rfl⟩ := htb
    have same := place.high.tb t ht.1 o ho al r hr eq
    subst t
    exact ht.2 hr
  · exact place.stage2.hr b (gran_ptwb (fun q hq => place.stage2.sz q hq) hte) r hr eq

/-- **The Frame finaliser hook** (module docstring). -/
theorem finHookFrameA [PlainStore st] {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (K : ArchKeepsA ar AR) (hIpa : ∀ a, S2IpaE ar a) (s0 : S) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .frame ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa))))
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  have hrel : CapRelA c ac := by
    obtain ⟨c', h1, h2⟩ := D.rel.getCap_oneA hsl
    rw [hg] at h1
    have e : c' = ac := by
      have e0 : ({(ac, σ)} : Set (Cap × State Unit)) = {(c', σ)} := h1
      have h3 : (c', σ) ∈ ({(ac, σ)} : Set (Cap × State Unit)) := by rw [e0]; exact rfl
      exact (Prod.mk.inj h3).1
    rw [capAtA_eq, hc, e] at h2
    exact h2
  obtain ⟨ptr, sz, rt, dev, mp, ept, asid, va, rfl⟩ : ∃ ptr sz rt dev mp ept asid va,
      c = .Frame ptr sz rt dev mp ept asid va := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have hwf := hrel.1
  simp only [CapWfA] at hwf
  obtain ⟨-, -, ⟨h16, hum, hm0, hept⟩, -⟩ := hwf
  have eac : ac = .archObjectCap (absFrameE ept (specPtr ptr) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (mapDataA mp asid va)) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := hW
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have rd : ∀ (s' : S) (a' : A) (σ' : State Unit), capA st s' (cslotAddrA sl) = .Frame ptr sz rt dev mp ept asid va →
      DelRdA st Rv s' a' σ' G (cslotAddrA sl) := fun s' a' σ' e =>
    delRdA_other (fun _ _ h => by rw [e] at h; cases h) (fun _ _ h => by rw [e] at h; cases h)
      (fun _ h => by rw [e] at h; cases h)
  -- the spec cap ignores `final`
  obtain ⟨d, hd⟩ : ∃ d : Bool, d = true ↔ isFinalCap' ac σ := by
    classical
    exact ⟨decide (isFinalCap' ac σ), decide_eq_true_iff⟩
  have indep : fl4FinaliseCap (Z := Unit) ac d = fl4FinaliseCap (Z := Unit) ac f := by
    rw [eac]; exact fl4FinaliseCap_frame_indepA _ _ _ _ _ _ _ _
  rw [fin_cap_eq_obj (by simp)]
  cases mp
  · -- not mapped
    have e : objects.finalise_cap_object st ar s a (.Frame ptr sz rt dev false ept asid va) f =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := by
      unfold objects.finalise_cap_object
      cases f <;> cases dev <;> simp
    have hnoop : ((Cap.nullCap, Cap.nullCap), σ) ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1 := by
      cases ept
      · rw [eac]
        simp only [absFrameE, Bool.false_eq_true, ↓reduceIte, mapDataA]
        rw [fl4FinaliseCap_plainA (by intro h; exact h)]
        cases d <;> exact rfl
      · exact absurd (hept rfl) (by simp)
    rw [e, WP.spec_ok]
    refine ⟨rfl, trivial, trivial, σ, G, ⟨d, hd, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, ?_,
      fun _ => ⟨⟨rd _ _ _ hc, rdThA_of_ne fun t h => by rw [hc] at h; cases h⟩, m, (by
        have h := rdXA_of_J7A (st := st) (x := cslotAddrA sl) (σ := σ) (J.j7.preMapA) (fun _ _ => rfl) (by intros; exact VsZ.refl s) (fun _ _ _ _ _ _ _ _ _ _ vr R2 => pnFrameA hA hPl vr J.ent.os J.ent.heap J.ko J.ent.ksw D.kind hOSx R2
        ⟨ptr, sz, rt, dev, false, ept, asid, va⟩ hc f e)
        exact h)⟩, fun _ _ _ h => by cases h⟩
    exact ⟨fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩,
      fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩
  have h0 : asid ≠ 0#u64 := hm0 rfl
  have kb : L.ksb s = L.ksb s0 := hcore.1
  have hT' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s) := by rw [kb]; exact hT
  have J0 := J.j
  obtain ⟨Jz, -⟩ := id J0
  have hfa := FootA.aligned Jz (fun c hc' off ho hal => bxi_nodes J.ent.bxi c hc' off ho hal)
    J.scAl J.ap.vcAl
  have hcx : capA st s (cslotAddrA sl) = .Frame ptr sz rt dev true ept asid va := hc
  have hVa : ept = false → VaOkE va := by
    intro he
    have := D.cv _ hOSx
    rw [hcx] at this
    exact this rfl he
  have leaf := unmap_frame_leafA K J0 hfa J.tabS1 J.tabExt J.vsLeafA.1 hT' (hIpa a) h16 sz va ptr ept hVa
    (vmRightsOfA rt) dev f
  obtain ⟨out, eout, σ', hmem, jx, HS, HC, hform⟩ := spec_existsA leaf
  obtain ⟨s1, a1⟩ := out
  have tail : (if f then
        if dev then do
          let a2 ← objects.retire_dma_frame st ar s1 a1 ptr sz
          ok ((capability.Cap.Null, capability.Cap.Null), s1, a2)
        else ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)
      else ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) =
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1) := by
    cases f <;> cases dev <;> simp [plain_retire]
  have ecall : objects.finalise_cap_object st ar s a (.Frame ptr sz rt dev true ept asid va) f =
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1) := by
    rw [fin_frame_eqA ar s a ptr asid va sz rt dev ept f h0, eout, bind_ok]
    exact tail
  rw [ecall, WP.spec_ok]
  have hmem' : ((Cap.nullCap, Cap.nullCap), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1 := by
    rw [indep, eac]; exact hmem
  have done : DStateA st Z.th OS s1 σ' G ∧ (∀ y ∈ OS, capA st s1 y = capA st s y) ∧
      DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
        s1 a1 σ' G ∧
      (∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
        (∀ q, SchedPageA st { Z with G := G, Q := Q, R := R, hw := hw } OS s q → q ∈ Pt) →
        J7R2A st ar hPl.ipa Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS s σ m →
        Rj' Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS s1 σ' m) →
        J7LA st Rj' { Z with G := G, Q := Q, R := R, hw := hw } H OS s1 σ' m) := by
    rcases hform with ⟨e, eσ⟩ | ⟨p, i, hi, hp, e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      subst eσ
      exact ⟨D, fun _ _ => rfl, ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩, J.j7.preMapA⟩
    · dsimp only at e jx
      subst e
      have hp' : SchedPageA st { Z with G := G, Q := Q, R := R, hw := hw } OS s p := hp.schedA
      -- A64 P1's walk facts over the call
      have p1 : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
          ∀ (Pp2 Tb2 Hr Te Kt : Set U64) (Lv2 Re bits : U64 → Nat),
            S1aR2 st H OS Pt Pp2 Tb2 Hr Te Kt Lv2 Re bits hPl.ipa s →
            VsZ st (L.ksb s) Pt s (L.wr s (peAF p i) 0#u64) ∧ HrW st Hr s (L.wr s (peAF p i) 0#u64) := by
        intro Pt Ub vr Pp2 Tb2 Hr Te Kt Lv2 Re bits R2
        have R2' := S1aR2.activePools R2
        have rem := s1aFrameRemove (f := ⟨ptr, sz, rt, dev, true, ept, asid, va⟩) hA hPl a R2'
          (fun b hb => vr.al b (Or.inl hb))
        have h0' : (asid != 0#u64) = true := by simp [h0]
        simp only [h0', ↓reduceIte] at rem
        rw [eout, WP.spec_ok] at rem
        exact s1aWordsKeptA R2.place vr.al rem.1
      have R2 : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
          (∀ q, SchedPageA st { Z with G := G, Q := Q, R := R, hw := hw } OS s q → q ∈ Pt) →
          J7R2A st ar hPl.ipa Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS s σ m →
          J7R2A st ar hPl.ipa Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS (L.wr s (peAF p i) 0#u64) σ' m := by
        rintro Pt Ub vr link ⟨Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, sep, KLv, ktK, hik⟩
        obtain ⟨words, headers⟩ := p1 Pt Ub vr Pp2 Tb2 Hr Te Kt Lv2 Re bits R2
        have hal : Aligned (peAF p i) := vr.al _ (vsW_pageA link hp' hi)
        have ht := tab_of_w vr (writesIn_wr (v := 0#u64) hal) (fun b hb => hb ▸ hp.notAsA hT' hi)
        have osk : OSKeep st OS s (L.wr s (peAF p i) 0#u64) :=
          OSKeep.of_in J.ent.os (writesIn_wr hal) fun x hx b hb h1 h2 hF =>
            vr.os b (hF ▸ vsW_pageA link hp' hi) ⟨x, hx, h1, h2⟩
        exact ⟨_, Tb2, _, Te, Kt, Lv2, Re, bits, S1aR2.clearing (S1aR2.activePools R2) J.ent.heap D.kind
          R2.place ⟨L.ksb_wr _ _ _, ht⟩ words headers (fun y hy => osk.capA hy), sep.keep osk, KLv, ktK,
          S1aHiK.keep hik ⟨EdgeKeepOn.ofVsZ R2 words, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
      have hdr : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad →
          L.mem (L.wr s (peAF p i) 0#u64) (wa q 4088#u64) = L.mem s (wa q 4088#u64) := by
        intro y hy q mq ad hq
        obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, -, -, -, -, -, ⟨Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, -⟩⟩ := J.j7
        exact (p1 Pt Ub vr Pp2 Tb2 Hr Te Kt Lv2 Re bits R2).2 q (by rw [R2.highRoots]; exact ⟨y, hy, mq, ad, hq⟩)
      obtain ⟨D', J', hPA', hZT', osk, J7f⟩ := delVs_zeroKeepA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) J D hPA
        hZT hp' hi (hp.notAsA hT' hi) (fun h => hbf Q R hw G Ac Bf stack m s a σ J _ h p hp' i hi rfl)
        jx HS HC hdr R2
      have X' : Std6GA st Ag Z H OS Bf (L.wr s (peAF p i) 0#u64) σ' :=
        (Std6GA.vsZeroA J (X.ghostA G Q R hw) D.sub (fun _ _ _ link => vsW_pageA link hp' hi) HS
          (fun p' dev pg h => HC.dataA p' dev pg h)).unghostA
      exact ⟨D', fun y hy => osk.capA hy,
        ⟨⟨(L.ksb_wr _ _ _).trans hcore.1, (L.cpu_wr _ _ _).trans hcore.2⟩, ⟨Q, R, hw, Ac, Bf, stack, J', X'⟩, hPA',
          hZT', bufHold_sameA st hBH (fun y hy => osk.capA hy),
          ctOff_sameA st hCT (L.ksb_wr _ _ _) (fun y hy => osk.capA hy), hFx.keepA st D.sub (fun y hy => osk.capA hy)⟩, J7f⟩
  obtain ⟨D', caps, hW', J7f⟩ := done
  have hc' : capA st s1 (cslotAddrA sl) = .Frame ptr sz rt dev true ept asid va := (caps _ hOSx).trans hc
  exact ⟨rfl, trivial, trivial, σ', G, ⟨d, hd, hmem'⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
    ⟨fun _ => hW', fun _ => ⟨hW'.1, by
      obtain ⟨Q', R', hw', Ac', Bf', stack', J', X'⟩ := hW'.2.1
      exact ⟨Q', R', hw', Ac', Bf', stack', J'.mapJ7A fun _ _ => trivial, X'⟩, hW'.2.2⟩⟩,
    fun _ => ⟨⟨rd _ _ _ hc', rdThA_of_ne fun t h => by rw [hc'] at h; cases h⟩, m, (by
        have h := rdXA_of_J7A (st := st) (x := cslotAddrA sl) (σ := σ) J7f caps (fun _ _ _ _ _ _ _ _ _ _ vr _ R2 => by
          have R2' := S1aR2.activePools R2
          have rem := s1aFrameRemove (f := ⟨ptr, sz, rt, dev, true, ept, asid, va⟩) hA hPl a R2'
            (fun b hb => vr.al b (Or.inl hb))
          have h0' : (asid != 0#u64) = true := by simp [h0]
          simp only [h0', ↓reduceIte] at rem
          rw [eout, WP.spec_ok] at rem
          exact (s1aWordsKeptA R2.place vr.al rem.1).1) (fun _ _ _ _ _ _ _ _ _ _ vr R2 => pnFrameA hA hPl vr J.ent.os J.ent.heap J.ko J.ent.ksw D.kind hOSx R2
        ⟨ptr, sz, rt, dev, true, ept, asid, va⟩ hcx f ecall)
        exact h)⟩, fun _ _ _ h => by cases h⟩

end

end

end Fl4ProofsA64.P3
