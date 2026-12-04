/-
P3 (AArch64, delete hooks W3): **the IrqHandler finaliser hook** `finHookIrqA : FinHookKA .irqHandler`. A final handler
cap deletes the IRQ-node slot (`deleting_irq_handler` → `delete_one`): its cap is `Null` or a notification cap
(`irqSlot_capA`, from `SpecIrqA.slot`), the notification finaliser keeps the record (`JStage3TA.ntfnFin_recA`) and the
inner `empty_slot` goes through `emptyHyp_delA`.

Premises: [J] `F : DelFootA` (the deletion's foot, as the loop's swap / empty hooks take it); [P] `hCs` / `hmb` /
`hmax` / `htu`; [S] `h1` (`numNodes = 1`). New module.
-/
import Fl4ProofsA64.P3.DelNtfnHookA
import Fl4ProofsA64.P3.DelStepAsmA
import Fl4ProofsA64.P3.IrqInvokeSlotsA
import Fl4ProofsA64.P3.DelStepSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The cap of an IRQ-node slot is `Null` or a notification cap** (`SpecIrqA.slot` through the CSpace relation). -/
theorem irqSlot_capA {th : TypedHeapA} {s : S} {σ : State Unit} (R : StateRelA th (L.mem s) σ)
    (I : IrqRelA (L.mem s) (L.ksb s) σ) (P : PlaceA th (L.ksb s)) (J : SpecIrqA σ) {irq : U64}
    (hi : irq.val < 5376) {ac : Fl4SpecA64.Cap}
    (hg : getCap (Z := Unit) (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) σ = ({(ac, σ)}, False)) :
    IrqCapA ac := by
  have hth := P.irq irq hi
  have enode := I.node irq hi
  obtain ⟨cs, hk, -, -⟩ := R.cnode _ 0 hth
  have hk' : σ.kheap (σ.interruptIrqNode (BitVec.ofNat 13 irq.val)) = some (.cnode 0 cs) := by
    rw [enode]; exact hk
  have hsp := getCap_specAtA (σ := σ) (σ' := σ) (sl := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []))
    (c := ac) (by rw [hg]; exact rfl)
  unfold specCapAtA at hsp
  dsimp only at hsp
  rw [hk'] at hsp
  dsimp only at hsp
  split_ifs at hsp
  have hlt : (BitVec.ofNat 13 irq.val).toNat < Fl4SpecA64.fl4IrqCount := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
  exact J.slot _ hlt _ [] ac hk' hsp

/-- The final notification finaliser's outcome is `fast_finalise`'s. -/
theorem ntfn_fastA {r : ObjRef} {σ σ1 σ2 σ3 : State Unit}
    (h1 : ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) r σ).1)
    (h2 : ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) r σ1).1)
    (h3 : ((), σ3) ∈ (cancelAllSignals (Z := Unit) r σ2).1) :
    ((), σ3) ∈ ((schedContextMaybeUnbindNtfn (Z := Unit) r >>= fun _ =>
      unbindMaybeNotification r >>= fun _ => cancelAllSignals r) σ).1 :=
  mem_bind_ndD h1 (mem_bind_ndD h2 h3)

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Deleting the IRQ-node slot of a final handler** keeps the loop invariant. -/
theorem deletingIrqHandler_recA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1)
    {s : S} {a : A} {σ : State Unit} {G : MdbGhostA} {irq : U64} (hi : irq.val < 5376)
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G) :
    interrupt.deleting_irq_handler st ar s a irq ⦃ r =>
      ∃ σ' G' x, x = irqSlotA (L.ksb s) irq ∧ ((), σ') ∈ (deletingIrqHandler (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 ∧
        DStateA st Z.th OS r.1 σ' G' ∧
        DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)))
          r.1 r.2 σ' G' ∧
        capA st r.1 x = .Null ∧ (∀ y ∈ OS, y ≠ x → capA st r.1 y = capA st s y) ∧
        (capA st s x = .Null ∨ ∃ p b0 b1 b2, capA st s x = .Notification p b0 b1 b2) ⦄ := by
  have W0 := W
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := W
  have irqRel : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
  have place : PlaceA Z.th (L.ksb s) := J.j.1.place
  obtain ⟨hA, he, hslot⟩ := irqSlot_relatedA (st := st) irqRel place hi
  have lift : ∀ x : CslotPtr, x = (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) →
      ∀ σ', ((), σ') ∈ (capDeleteOne (Z := Unit) x σ).1 →
      ((), σ') ∈ (deletingIrqHandler (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 := by
    rintro x rfl σ' h
    unfold deletingIrqHandler
    exact mem_bind_ndD (x := ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []), σ)) rfl h
  unfold interrupt.deleting_irq_handler
  rw [hslot, bind_ok, ← he]
  generalize esl : ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) : CslotPtr) = sl at hA he ⊢
  obtain ⟨ac, hg, hace⟩ := getCapOne_eqA (st := st) D.rel hA
  have hxO := D.mem_slot hA
  by_cases hcn : capA st s (cslotAddrA sl) = .Null
  · obtain ⟨run, post⟩ := irqDeleteNullA (st := st) (ar := ar) (a := a) D.rel hA
      (by rw [capAtA_eq (st := st)]; exact hcn)
    rw [run, WP.spec_ok]
    exact ⟨σ, G, cslotAddrA sl, rfl, lift sl esl.symm σ post, D, W0, hcn, fun _ _ _ => rfl, Or.inl hcn⟩
  have hirqc : IrqCapA ac := irqSlot_capA D.rel irqRel place J.sinv.irqN hi (by rw [esl]; exact hg)
  obtain ⟨p, b0, b1, b2, hc⟩ : ∃ p b0 b1 b2, capA st s (cslotAddrA sl) = .Notification p b0 b1 b2 := by
    have hne := hace.ne_null hcn (D.wf hxO)
    rcases hirqc with h | ⟨r, bd, rs, h⟩
    · exact absurd h hne
    have e : absCapA (capA st s (cslotAddrA sl)) = .notificationCap r bd rs := by
      rcases hace.eq_or_pt with e | ⟨_, _, _, e⟩
      · rw [← e]; exact h
      · rw [h] at e; cases e
    generalize capA st s (cslotAddrA sl) = c at e ⊢
    cases c <;> simp [absCapA] at e
    exact ⟨_, _, _, _, rfl⟩
  have hH : H p = some .ntfn := (J.capTy _ hxO).2.1 p b0 b1 b2 hc
  have unread : ¬ S1aR2Reads (capability.Cap.Notification p b0 b1 b2) := fun h => h
  obtain ⟨bf, hbf1, hbf2⟩ := (finalHypA (st := st) Z.th OS G.chains s σ sl (.Notification p b0 b1 b2) D.toFinStA hA hc
    trivial).1
  have ebf : bf = decide (isFinalCap' (absCapA (.Notification p b0 b1 b2)) σ) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hbf2
  rw [ebf] at hbf1
  let M : S → A → State Unit → Prop := fun s1 a1 σ1 => a1 = a ∧ DStateA st Z.th OS s1 σ1 G ∧ OSKeep st OS s s1 ∧
    DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))) s1 a σ1 G
  let Rr : S → A → State Unit → Prop := fun s2 a2 σ2 =>
    DStateA st Z.th OS s2 σ2 (remGA G (cslotAddrA sl)) ∧
    DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)))
      s2 a2 σ2 (remGA G (cslotAddrA sl)) ∧
    capA st s2 (cslotAddrA sl) = .Null ∧ (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s2 y = capA st s y)
  have finish : objects.finalise_cap_object st ar s a (.Notification p b0 b1 b2)
      (decide (isFinalCap' (absCapA (.Notification p b0 b1 b2)) σ)) ⦃ r =>
      ∃ σ1, ((), σ1) ∈ (fastFinalise (Z := Unit) (absCapA (.Notification p b0 b1 b2))
        (decide (isFinalCap' (absCapA (.Notification p b0 b1 b2)) σ)) σ).1 ∧ M r.2.1 r.2.2 σ1 ⦄ := by
    cases decide (isFinalCap' (absCapA (.Notification p b0 b1 b2)) σ)
    · have e : objects.finalise_cap_object st ar s a (.Notification p b0 b1 b2) false =
          ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
      rw [e, WP.spec_ok]
      exact ⟨σ, rfl, rfl, D, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, W0⟩
    · refine WP.spec_mono (J.ntfnFin_recA (b0 := b0) (b1 := b1) (b2 := b2) hH hCs hmb hmax htu
        (fun _ _ t ht _ => J.onCore_single hCs h1 ht)) ?_
      rintro ⟨⟨rem, cl⟩, s1, a1⟩ ⟨-, ha, σ1, σ2, σ3, Q', R', m1, m2, m3, J', k, kb, cpu, -, vc, k6⟩
      dsimp only at ha J' k kb cpu vc k6 ⊢
      subst ha
      have caps : ∀ y ∈ OS, capA st s1 y = capA st s y := fun y hy => k.capA hy
      have D' : DStateA st Z.th OS s1 σ3 G := DStateA.keepOSA (Z := { Z with G := G, Q := Q', R := R', hw := hw }) D J' k
      refine ⟨σ3, ntfn_fastA m1 m2 m3, rfl, D', k, ⟨kb.trans hcore.1, cpu.trans hcore.2⟩,
        ⟨Q', R', hw, Ac, Bf, stack, J', (k6 D.sub (X.ghostA G Q R hw)).ghostA Z.G Z.Q Z.R Z.hw⟩, ParentAdjA.keepOS D.lk k hPA,
        ZombieTcbNoVcpuA.keepA caps J.zombieTcb (fun t ht => vc t (J.tcbs ▸ ht)) hZT,
        bufHold_sameA st hBH caps, ctOff_sameA st hCT kb caps, hFx.keepA st D.sub caps⟩
  have empty : ∀ s1 a1 σ1, M s1 a1 σ1 → cdt.empty_slot st ar s1 a1 (cslotAddrA sl) .Null ⦃ r =>
      ∃ σ2, ((), σ2) ∈ (emptySlot (Z := Unit) sl .nullCap σ1).1 ∧ Rr r.1 r.2 σ2 ⦄ := by
    rintro s1 a1 σ1 ⟨ha1, D1, k, W1⟩
    subst a1
    have c1 : capA st s1 (cslotAddrA sl) = .Notification p b0 b1 b2 := (k.capA hxO).trans hc
    have cn1 : capA st s1 (cslotAddrA sl) ≠ .Null := by rw [c1]; simp
    obtain ⟨hcore1, ⟨Q1, R1, hw1, Ac1, Bf1, stack1, J1, X1⟩, hPA1, hZT1, hBH1, hCT1, hFx1⟩ := W1
    have Wx1 : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)) s1 a σ1 G :=
      ⟨hcore1, ⟨Q1, R1, hw1, Ac1, Bf1, stack1, J1.mapJ7A fun _ _ => trivial, X1⟩, hPA1, hZT1, hBH1, hCT1, hFx1⟩
    have Rd1 : DelRdXA st ar Z H OS ipa (RvVcA st OS Rv) s1 a σ1 G (cslotAddrA sl) :=
      ⟨⟨delRdA_other (fun r g h => by rw [c1] at h; cases h) (fun r g h => by rw [c1] at h; cases h)
          (fun v h => by rw [c1] at h; cases h), rdThA_of_ne fun t h => by rw [c1] at h; cases h⟩,
        m, J1.j7.pinUnreadA (by rw [c1]; exact unread)⟩
    refine WP.spec_mono (empty_slot_sA (ar := ar) (a := a) F.os D1 hA cn1) ?_
    rintro ⟨s2, a2⟩ ⟨ha2, hfr, hx2, hoth, σ2, hes, hSS, D2, hMw⟩
    dsimp only at ha2 hfr hx2 hoth hes hSS D2 ⊢
    subst a2
    have W2 := emptyHyp_delPA (Rv := Rv) slotKeep_std6A std6A_monoA F s1 s2 a σ1 σ2 G sl Wx1 Rd1 D1 D2 hfr hSS hes hA cn1 hx2 hoth hMw
    exact ⟨σ2, hes, D2, W2, hx2, fun y hy hne => (hoth y hy hne).trans (k.capA hy)⟩
  refine WP.spec_mono (irqDeleteNotificationA (ar := ar) (a := a) D.rel hA
    (by rw [capAtA_eq (st := st)]; exact hc) hbf1 finish empty) ?_
  rintro r ⟨σ2, step, D2, W2, hx2, hoth⟩
  exact ⟨σ2, _, cslotAddrA sl, rfl, lift sl esl.symm σ2 step, D2, W2, hx2, hoth, Or.inr ⟨p, b0, b1, b2, hc⟩⟩

/-- **The IrqHandler finaliser hook** (module docstring). -/
theorem finHookIrqA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .irqHandler ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa (RvVcA st OS Rv)) (DelRzA st) := by
  intro s a σ G sl c ac f D W hsl hc hk hg hac hf
  obtain ⟨irq, rfl⟩ : ∃ irq, c = .IrqHandler irq := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl⟩
  have eac : ac = absCapA (.IrqHandler irq) := hac.symm
  have hfin := hf trivial
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hwf : CapWfA (.IrqHandler irq) := hc ▸ D.wf hOSx
  have hi : irq.val < 5376 := hwf
  have unread : ¬ S1aR2Reads (capability.Cap.IrqHandler irq) := fun h => h
  have post : ∀ (s' : S) (a' : A) (σ' : State Unit) (G' : MdbGhostA) (cl : capability.Cap),
      DStateA st Z.th OS s' σ' G' → capA st s' (cslotAddrA sl) = .IrqHandler irq →
      DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))) s' a' σ' G' →
      WFA (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
          .Null (cslotAddrA sl) s' a' σ' G' ∧
        (RmOKA .Null (cslotAddrA sl) →
          DelRdXA st ar Z H OS ipa (RvVcA st OS Rv) s' a' σ' G' (cslotAddrA sl)) := by
    intro s' a' σ' G' cl D' e W'
    obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := W'
    refine ⟨⟨fun h => absurd (Or.inl rfl) h, fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, 
      J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩, fun _ => ?_⟩
    exact ⟨⟨delRdA_other (fun r g h => by rw [e] at h; cases h) (fun r g h => by rw [e] at h; cases h)
        (fun v h => by rw [e] at h; cases h), rdThA_of_ne fun t h => by rw [e] at h; cases h⟩,
      m, J.j7.pinUnreadA (by rw [e]; exact unread)⟩
  unfold objects.finalise_cap
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    have e : objects.finalise_cap_object st ar s a (.IrqHandler irq) false =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
    have hnoop : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ) ∈
        (fl4FinaliseCap (Z := Unit) ac false σ).1 := by
      rw [eac]
      simp only [absCapA]
      rw [fl4FinaliseCap_plainA (by intro h; exact h)]
      exact rfl
    rw [e, WP.spec_ok]
    have p := post s a σ G .Null D hc W
    exact ⟨rfl, trivial, trivial, σ, G, ⟨false, hfin, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, p.1, p.2,
      fun _ _ _ h => by cases h⟩
  · simp only [↓reduceIte]
    refine WP.spec_bind (deletingIrqHandler_recA s0 Rv F hCs hmb hmax htu h1 hi D W) ?_
    rintro ⟨s', a'⟩ ⟨σ', G', x, -, step, D', W', hx, hoth, hxc⟩
    dsimp only at D' W' hx hoth ⊢
    simp only [uncurry_apply_pair]
    have ne : cslotAddrA sl ≠ x := fun e => by
      rw [← e, hc] at hxc
      rcases hxc with h | ⟨_, _, _, _, h⟩ <;> cases h
    have hc' : capA st s' (cslotAddrA sl) = .IrqHandler irq := (hoth _ hOSx ne).trans hc
    have e : objects.finalise_cap_object st ar s' a' (.IrqHandler irq) true =
        ok ((capability.Cap.Null, capability.Cap.IrqHandler irq), s', a') := rfl
    have hmem : ((Fl4SpecA64.Cap.nullCap, absCapA (.IrqHandler irq)), σ') ∈
        (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
      rw [eac]
      simp only [absCapA]
      rw [fl4FinaliseCap_plainA (by intro h; exact h)]
      exact mem_bind_ndD step rfl
    rw [e, WP.spec_ok]
    have p := post s' a' σ' G' .Null D' hc' W'
    refine ⟨rfl, (by first | trivial | exact Or.inr ⟨_, rfl⟩), hwf, σ', G', ⟨true, hfin, hmem⟩, D', hc',
      fun y hy _ => ?_, p.1, p.2, fun _ _ _ h => by cases h⟩
    by_cases ey : y = x
    · refine Or.inr ⟨ey ▸ hx, ?_⟩
      rw [ey]
      rintro ⟨_, _, _, h⟩
      rw [h] at hxc
      rcases hxc with h | ⟨_, _, _, _, h⟩ <;> cases h
    · exact Or.inl (hoth y hy ey)

end

end

end Fl4ProofsA64.P3
