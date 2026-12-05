/-
P3 (AArch64, delete hooks W1; contract E1–E7): **the PageTable finaliser hook** `finHookPtA : FinHookKA .pageTable`
at the loop record `DelJWQA s0 (DelXA6 … (J5A st) (J7LA st (J7R2A st ar ipa)))`.

A non-final or unmapped cap changes nothing on either side; a final mapped cap's `unmap_page_table` is
`P3/DelUnmapLeafA`'s leaf, the record goes across by `P3/DelZeroKeepA`, and A64 P1's R2 part of `J7` comes from
`vspace.unmap_page_table.activeLookup` / `activeUnr` (**`S1aR2.zeroedKeepA`**: R2 over every slot).

Named premises: `BufOffTabA` [J] (local until the merge line's `BufOffA`), `ArchKeepsA` [P], `S2IpaE` [P],
`P0.ArchTotal` / `ArchPlat` [P]. Decode-site hypotheses (state-independent, at the entry's block base): `OffAsE`,
the VSpace words' alignment (`hvs`'s alignment half). New module. `Std6A` across the unmap by `Std6GA.vsZeroA`.
-/
import Fl4ProofsA64.P3.DelUnmapLeafA
import Fl4ProofsA64.P3.DelRdXA
import Fl4ProofsA64.P3.CnodeDelDefA
import Fl4ProofsA64.P3.DelVaA
import Fl4ProofsA64.P3.DelHookKindA
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P1.S1aR2FinPt
import Fl4ProofsA64.P1.S1aStepR2Boot
import Fl4ProofsA64.P3.DelRec6A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **R2 over every slot after a step that keeps or clears the VSpace words and keeps the capabilities**, given
the walk's facts at the new state (A64 P1's `S1aR2.dropSlot` without the excluded slot). -/
theorem S1aR2.zeroedKeepA {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s q : S}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (table : TabKeep st s q) (mem : VsZ st (L.ksb s) Pt s q) (headers : HrW st Hr s q)
    (caps : ∀ y ∈ OS, capA st q y = capA st s y)
    (lookup : VsLk st H OS Pp Tb Te Kt Lv Re bits q) (root : RootAgreement st OS Pp q)
    (stage1 : VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q)
    (stage2 : S2TyR st n (PoolSet st Pp q) Hr Te Re bits q) :
    S1aR2 st H OS Pt Pp Tb (HvRt st OS q) Te Kt Lv Re bits n q := by
  have tab := table.toDel
  have poolWord (p : U64) (hp : p ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa p o) = L.mem s (wa p o) ∨ L.mem q (wa p o) = 0#u64 :=
    mem _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have eHr : HvRt st OS q = Hr := by
    rw [h.highRoots]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨y, hy, m, a, eq⟩
      exact ⟨y, hy, m, a, (caps y hy).symm.trans eq⟩
    · rintro ⟨y, hy, m, a, eq⟩
      exact ⟨y, hy, m, a, (caps y hy).trans eq⟩
  have pools : S1aPoolCaps st H OS Pt Pp q := h.poolCaps.zero table poolWord (fun y hy _ _ => by rw [caps y hy])
  have back {tag a t : U64} {sh b : Nat} (path : S1aPath st Pp n q tag a sh b t) : S1aPath st Pp n s tag a sh b t := by
    refine path.back (fun _ _ e => e.back tab poolWord) (fun a raw entry kind => ?_)
      (fun _ _ _ _ _ old _ bd al => mem _ (Or.inl (h.pathWord old bd al)))
    obtain ⟨y, hy, backed⟩ := h.core.root.backed a raw entry
    rw [kind] at backed
    rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, backed⟩
    · cases bad
    · cases bad
    exact headers _ (by rw [h.highRoots]; exact ⟨y, hy, true, a, backed⟩)
  have paths : S1aPathBacking st H OS Pp Tb Te Lv Re bits n q :=
    h.paths.shrink (fun _ _ _ _ _ path => back path)
      (fun _ _ _ _ _ path _ bd al => mem _ (Or.inl (h.pathWord (back path) bd al)))
      (fun _ _ _ _ _ _ _ y hy _ eq => ⟨y, hy, (caps y hy).trans eq⟩)
      (fun _ _ _ _ _ _ _ _ y hy _ _ _ _ _ => ⟨y, hy, caps y hy⟩)
  exact h.zeroedOn heap kinds tab mem headers (fun _ h => h) caps lookup root stage1 (by rw [eHr]; exact stage2)
    pools paths

/-- The page of a written table word is a scheduler-or-VSpace table page. -/
theorem VsPageA.schedA {Z : XSetsA} {OS : Set U64} {s : S} {p : U64} (h : VsPageA Z p) : SchedPageA st Z OS s p := by
  rcases h with h | ⟨h | ⟨r, hr, rfl | rfl⟩⟩ | ⟨y, hy, rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))))))

theorem VsPageA.notAsA {Z : XSetsA} {p kb i : U64} (h : VsPageA Z p) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 kb)
    (hi : i.val < 512) : ¬ AsW kb (peAF p i) := by
  refine hT p i hi ?_
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))

/-- A table cap with no mapping, or a non-final one: the finaliser does nothing on the spec side. -/
theorem fin_pt_noopA {ac : Cap} {σ : State Unit} {ptr asid va : U64} {mp f : Bool}
    (hac : CapEqA (.PageTable ptr mp asid va) ac) (h : f = false ∨ mp = false) :
    ((Cap.nullCap, Cap.nullCap), σ) ∈ (fl4FinaliseCap (Z := Unit) ac f σ).1 := by
  cases mp
  · have e : ac = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) := hac.symm
    subst e
    rw [fl4FinaliseCap_plainA (by intro h; exact h)]
    cases f <;> exact rfl
  · obtain ⟨asid', va', rfl, -, -⟩ := CapEqA.pt_mapped_iff.1 hac
    obtain rfl : f = false := h.resolve_right (by simp)
    rw [fl4FinaliseCap_pt_nfA (extKindOfAsid_eqA asid' σ)]
    exact rfl

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

variable (st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n) in
/-- **[J] `BufOffTabA` at every state of the loop record** (module docstring). -/
def DelBufOffA (J5 J7 : JSlotA S) : Prop :=
  ∀ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (G : MdbGhostA) (Ac : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (m : McState) (s : S) (a : A) (σ : State Unit),
    JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7
      s a σ m →
    BufOffTabA st { Z with G := G, Q := Q, R := R, hw := hw } OS Bf s

/-- **The PageTable finaliser hook** (module docstring). -/
theorem finHookPtA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (hIpa : ∀ a, S2IpaE ar a) (s0 : S) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .pageTable ar Z.th OS fl4FinaliseCap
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
  obtain ⟨ptr, mp, asid, va, rfl⟩ : ∃ ptr mp asid va, c = .PageTable ptr mp asid va := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, _, rfl⟩
  have hfin := hf trivial
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := hW
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have rd : ∀ (s' : S) (a' : A) (σ' : State Unit), capA st s' (cslotAddrA sl) = .PageTable ptr mp asid va →
      DelRdA st Rv s' a' σ' G (cslotAddrA sl) := fun s' a' σ' e =>
    delRdA_other (fun _ _ h => by rw [e] at h; cases h) (fun _ _ h => by rw [e] at h; cases h)
      (fun _ h => by rw [e] at h; cases h)
  have hfinal : cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.PageTable ptr mp asid va) = ok f := by
    obtain ⟨b, hb, hbf⟩ := (finalHypA (st := st) Z.th OS G.chains s σ sl (.PageTable ptr mp asid va) D.toFinStA hsl hc trivial).1
    have e : b = f := Bool.eq_iff_iff.2 (hbf.trans ((isFinalCap'_eqA hac σ).symm.trans hfin.symm))
    rw [hb, e]
  have mdb : MdbS st OS s := ⟨G.chains, D.lk, D.rng, D.kind, D.nl, D.cls⟩
  rw [fin_cap_eq_obj (by simp)]
  by_cases hno : f = false ∨ mp = false
  · -- nothing to do
    have e : objects.finalise_cap_object st ar s a (.PageTable ptr mp asid va) f =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := by
      unfold objects.finalise_cap_object
      dsimp only
      rcases hno with rfl | rfl
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
      · cases f <;> simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [e, WP.spec_ok]
    refine ⟨rfl, trivial, trivial, σ, G, ⟨f, hfin, fin_pt_noopA hac hno⟩, D, hc, fun y _ _ => Or.inl rfl, ?_,
      fun _ => ⟨⟨rd _ _ _ hc, rdThA_of_ne fun t h => by rw [hc] at h; cases h⟩, m, (by
        have h := rdXA_of_J7A (st := st) (x := cslotAddrA sl) (σ := σ) (J.j7.preMapA) (fun _ _ => rfl) (by intros; exact VsZ.refl s) (fun _ _ _ _ _ _ _ _ _ _ vr R2 => pnPtA hA hPl vr J.ent.os J.ent.heap J.ko J.ent.ksw mdb hOSx R2 hc hfinal e)
        exact h)⟩, fun _ _ _ h => by cases h⟩
    exact ⟨fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩,
      fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩
  rw [not_or, Bool.not_eq_false, Bool.not_eq_false] at hno
  obtain ⟨rfl, rfl⟩ := hno
  have h16 : asid.val < 65536 := hrel.1
  have kb : L.ksb s = L.ksb s0 := hcore.1
  have hT' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s) := by rw [kb]; exact hT
  have J0 := J.j
  obtain ⟨Jz, -⟩ := id J0
  have hfa := FootA.aligned Jz (fun c hc' off ho hal => bxi_nodes J.ent.bxi c hc' off ho hal)
    J.scAl J.ap.vcAl
  have leaf := unmap_pt_leafA K J0 hfa J.tabS1 J.tabExt J.vsLeafA.1 hT' (hIpa a) h16 va ptr
  obtain ⟨out, eout, σ', hmem, jx, HS, HC, hform⟩ := spec_existsA leaf
  obtain ⟨s1, a1⟩ := out
  have ecall : objects.finalise_cap_object st ar s a (.PageTable ptr true asid va) true =
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1) := by
    rw [fin_pt_eqA, eout, bind_ok]
    rfl
  rw [ecall, WP.spec_ok]
  -- the spec cap of the slot
  have hmem' : ((Cap.nullCap, Cap.nullCap), σ') ∈ (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
    obtain ⟨asid', va', rfl, ha, hv⟩ := CapEqA.pt_mapped_iff.1 hac
    have ha' : asid' = BitVec.ofNat 16 asid.val := ha.symm
    subst ha'
    rcases hv with hv | ⟨hv, -⟩
    · rw [← hv]; exact hmem
    · rw [hv, fl4FinaliseCap_pt_unpackA] at hmem; exact hmem
  have done : DStateA st Z.th OS s1 σ' G ∧ (∀ y ∈ OS, capA st s1 y = capA st s y) ∧
      DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
        s1 a1 σ' G ∧
      (∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
        (∀ q, SchedPageA st { Z with G := G, Q := Q, R := R, hw := hw } OS s q → q ∈ Pt) →
        J7R2A st ar hPl.ipa Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS s σ m →
        Rj' Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS s1 σ' m) →
        J7LA st Rj' { Z with G := G, Q := Q, R := R, hw := hw } H OS s1 σ' m) := by
    rcases hform with ⟨e, eσ⟩ | ⟨p, i, hi, hp, e⟩
    swap
    · -- the table word is zeroed
      dsimp only at e jx
      subst e
      have hp' : SchedPageA st { Z with G := G, Q := Q, R := R, hw := hw } OS s p := hp.schedA
      have hcx : capA st s (cslotAddrA sl) = .PageTable ptr true asid va := hc
      have R2 : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
          (∀ q, SchedPageA st { Z with G := G, Q := Q, R := R, hw := hw } OS s q → q ∈ Pt) →
          J7R2A st ar hPl.ipa Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS s σ m →
          J7R2A st ar hPl.ipa Pt { Z with G := G, Q := Q, R := R, hw := hw } H OS (L.wr s (peAF p i) 0#u64) σ' m := by
        rintro Pt Ub vr link ⟨Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, sep, KLv, ktK, hik⟩
        have R2' := S1aR2.activePools R2
        have found := R2'.core.walk (cslotAddrA sl) hOSx ptr asid va hcx
        have look := vspace.unmap_page_table.activeLookup hA hPl a vr J.ent.os J.ent.heap R2'.pageTables
          R2'.eptRoots R2'.core R2.place found
        have eff := vspace.unmap_page_table.activeUnr hA hPl a R2'.core R2.place vr.al found
        rw [eout, WP.spec_ok] at look eff
        obtain ⟨lk, root, t1, t2, -, -, -⟩ := look
        obtain ⟨words, headers, -, -, -⟩ := eff
        dsimp only at lk root t1 t2 words headers
        have hal : Aligned (peAF p i) := vr.al _ (vsW_pageA link hp' hi)
        have ht := tab_of_w vr (writesIn_wr (v := 0#u64) hal) (fun b hb => hb ▸ hp.notAsA hT' hi)
        have osk : OSKeep st OS s (L.wr s (peAF p i) 0#u64) :=
          OSKeep.of_in J.ent.os (writesIn_wr hal) fun x hx b hb h1 h2 hF =>
            vr.os b (hF ▸ vsW_pageA link hp' hi) ⟨x, hx, h1, h2⟩
        refine ⟨_, Tb2, _, Te, Kt, Lv2, Re, bits, S1aR2.zeroedKeepA R2' J.ent.heap D.kind
          ⟨L.ksb_wr _ _ _, ht⟩ words headers (fun y hy => osk.capA hy) lk root t1 t2, sep.keep osk, KLv, ktK,
          S1aHiK.keep hik ⟨EdgeKeepOn.ofVsZ R2 words, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
      have hdr : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad →
          L.mem (L.wr s (peAF p i) 0#u64) (wa q 4088#u64) = L.mem s (wa q 4088#u64) := by
        intro y hy q mq ad hq
        obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -, -, -, ⟨Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, -⟩⟩ := J.j7
        have R2' := S1aR2.activePools R2
        have found := R2'.core.walk (cslotAddrA sl) hOSx ptr asid va hcx
        have eff := vspace.unmap_page_table.activeUnr hA hPl a R2'.core R2.place vr.al found
        rw [eout, WP.spec_ok] at eff
        obtain ⟨-, headers, -, -, -⟩ := eff
        exact headers q (by rw [R2'.highRoots]; exact ⟨y, hy, mq, ad, hq⟩)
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
    · -- nothing written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      subst eσ
      exact ⟨D, fun _ _ => rfl, ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩, J.j7.preMapA⟩
  obtain ⟨D', caps, hW', J7f⟩ := done
  have hc' : capA st s1 (cslotAddrA sl) = .PageTable ptr true asid va := (caps _ hOSx).trans hc
  exact ⟨rfl, trivial, trivial, σ', G, ⟨true, hfin, hmem'⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
    ⟨fun _ => hW', fun _ => ⟨hW'.1, by
      obtain ⟨Q', R', hw', Ac', Bf', stack', J', X'⟩ := hW'.2.1
      exact ⟨Q', R', hw', Ac', Bf', stack', J'.mapJ7A fun _ _ => trivial, X'⟩, hW'.2.2⟩⟩,
    fun _ => ⟨⟨rd _ _ _ hc', rdThA_of_ne fun t h => by rw [hc'] at h; cases h⟩, m, (by
        have h := rdXA_of_J7A (st := st) (x := cslotAddrA sl) (σ := σ) J7f caps (fun _ _ _ _ _ _ _ _ _ _ vr _ R2 => by
          have R2' := S1aR2.activePools R2
          have eff := vspace.unmap_page_table.activeUnr hA hPl a R2'.core R2.place vr.al
            (R2'.core.walk (cslotAddrA sl) hOSx ptr asid va hc)
          rw [eout, WP.spec_ok] at eff
          exact eff.1) (fun _ _ _ _ _ _ _ _ _ _ vr R2 => pnPtA hA hPl vr J.ent.os J.ent.heap J.ko J.ent.ksw mdb hOSx R2 hc hfinal ecall)
        exact h)⟩, fun _ _ _ h => by cases h⟩

end

end

end Fl4ProofsA64.P3
