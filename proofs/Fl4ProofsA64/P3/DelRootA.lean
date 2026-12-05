/-
P3 (AArch64, delete hooks W2): **`delete_asid` at the loop record** and the VSpace-root finaliser hooks built on it.

* `VsSpecA.of_poolVmA`, `ClrViewA.of_poolA`: the spec's `delete_asid` outcome (one pool entry removed, up to `VmA`) is a
  `VsSpecA` / `ClrViewA` step;
* `poolZeroR2A`: A64 P1's R2 part of `J7` across FL4's zero of an active pool word (`S1aR2.clearing`);
* **`delete_asid_recA`**: `vspace.delete_asid` at `JStage3TA` (the unified record at the loop's ghosts, a new hardware
  root), `DStateA`, `ParentAdjA`, `ZombieTcbNoVcpuA` and `Std6KeepA` (`Std6GA.vsZeroA`).

Named premises as `P3/FinHookPtA`'s (`BufOffTabA` [J] through `hbf`, `ArchKeepsA`, `ArchPlat`, `DelArchA` [P]). New module.
-/
import Fl4ProofsA64.P3.DelPoolKeepA
import Fl4ProofsA64.P3.FinHookFrameA
import Fl4ProofsA64.P1.S1aR2FinRoot
import Fl4ProofsA64.P3.DelRec6A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `delete_asid`'s spec step (one pool entry replaced, then `VmA`) is a VSpace-word step. -/
theorem VsSpecA.of_poolVmA {σ σ' : State Unit} {q : ObjRef} {f f' : AsidPool}
    (hk : σ.kheap q = some (.archObj (.asidPool f)))
    (hvm : VmA (Sched.updKSc σ q (.archObj (.asidPool f'))) σ') : VsSpecA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := hvm
  refine ⟨rfl, fun p => ?_, fun _ _ h => h⟩
  have n1 : ∀ v, ArchKernelObj.asidPool f ≠ ArchKernelObj.vcpu v := fun v h => by cases h
  have n2 : ∀ v, ArchKernelObj.asidPool f' ≠ ArchKernelObj.vcpu v := fun v h => by cases h
  by_cases e : p = q
  · subst e
    exact Or.inr ⟨ArchKernelObj.asidPool f, ArchKernelObj.asidPool f', hk, by simp [Sched.updKSc], n1, n2⟩
  · exact Or.inl (by simp [Sched.updKSc, e])

theorem ClrViewA.of_poolVmA {σ σ' : State Unit} {q : ObjRef} {f f' : AsidPool}
    (hk : σ.kheap q = some (.archObj (.asidPool f)))
    (hvm : VmA (Sched.updKSc σ q (.archObj (.asidPool f'))) σ') : ClrViewA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := hvm
  exact ClrViewA.of_poolA (f := f) hk fun p e => by simp [Sched.updKSc, e]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

/-- **A64 P1's R2 across FL4's zero of an active pool word** (module docstring). -/
theorem poolZeroR2A {Ub Pt Pp2 Tb2 Hr Te Kt : Set U64} {Lv2 Re bits : U64 → Nat} {n' : U64} {s : S} {V : Set U64}
    {p i : U64} (vr : VrOK H.omega H.frame H.scs H.scBits OS V Ub (L.ksb s) Pt)
    (R2 : S1aR2 st H OS Pt Pp2 Tb2 Hr Te Kt Lv2 Re bits n' s) (heap : HeapOK H) (kinds : KindA st OS s)
    (hpS : p ∈ PoolSet st Pp2 s) (hi : i.val < 512) (hNA : ¬ AsW (L.ksb s) (peAF p i)) (osk : OSKeep st OS s (L.wr s (peAF p i) 0#u64)) :
    HrW st Hr s (L.wr s (peAF p i) 0#u64) ∧
    S1aR2 st H OS Pt (PoolSet st Pp2 s) Tb2 (HvRt st OS (L.wr s (peAF p i) 0#u64)) Te Kt Lv2 Re bits n' (L.wr s (peAF p i) 0#u64) := by
  have pw : PtW (PoolSet st Pp2 s) (peAF p i) := ⟨p, hpS, core.num.U64.wrapping_mul i 8#u64, by rw [wm8_valA hi]; omega,
    by rw [wm8_valA hi]; omega, rfl⟩
  have write : Wr0 st (PoolSet st Pp2 s) s (L.wr s (peAF p i) 0#u64) := Or.inr ⟨_, pw, rfl⟩
  have inside : PoolSet st Pp2 s ⊆ Pt := fun _ hp => R2.place.pools hp
  have hal : Aligned (peAF p i) := vr.al _ (Or.inl (ptw_mono inside pw))
  have headers : HrW st Hr s (L.wr s (peAF p i) 0#u64) := by
    refine Wr0.hrw (fun b hb => vr.al b (Or.inl (ptw_mono inside hb)))
      (fun h hh => vr.al _ (Or.inl ⟨h, R2.place.tables (R2.place.high.sub hh), 4088#u64, by decide, by decide, rfl⟩))
      (fun b hb h hh => ?_) write
    obtain ⟨p', hp', o, ho, al, rfl⟩ := hb
    exact R2.place.high.pp p' hp' o ho al h hh
  have ht := tab_of_w vr (writesIn_wr (v := 0#u64) hal) (fun b hb => hb ▸ hNA)
  exact ⟨headers, S1aR2.clearing (S1aR2.activePools R2) heap kinds R2.place ⟨L.ksb_wr _ _ _, ht⟩
    (VsZ.wr0 vr.al hal) headers (fun y hy => osk.capA hy)⟩

variable {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}

/-- **`vspace.delete_asid` at the loop record** (module docstring). -/
theorem delete_asid_recA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    {Clock : A → Fl4SpecA64.MachineState → Prop} (Da : DelArchA st ar AR Clock) {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)) s a σ m)
    (D : DStateA st Z.th OS s σ Z.G) (hPA : ParentAdjA st Z.G.chains Z.G.par s) (hZT : ZombieTcbNoVcpuA st OS s)
    {asid root ptr : U64} (h16 : asid.val < 2 ^ 16) (hroot : untagA root = ptr)
    (hsplit : ∀ p ∈ Z.Pp, ActivePoolA (L.mem s) (L.ksb s) p → ∀ w, L.mem s (peAF p (asid &&& 511#u64)) = w →
      w ≠ 0#u64 → untagA w = ptr → w = root)
    (hbf : ∀ p ∈ Z.Pp, ∀ i : U64, i.val < 512 → ¬ BufW Bf (peAF p i))
    (hNA : ∀ p ∈ Z.Pp, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i)) :
    vspace.delete_asid st ar s a asid root ⦃ r => ∃ σ' hw,
      ((), σ') ∈ (deleteAsid (Z := Unit) (asidOfA asid) (specPtr ptr) σ).1 ∧
      DStateA st Z.th OS r.1 σ' Z.G ∧ (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧
      JStage3TA st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ∧
      ParentAdjA st Z.G.chains Z.G.par r.1 ∧ ZombieTcbNoVcpuA st OS r.1 ∧
      L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧
      (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
        (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → VsZ st (L.ksb s) Pt s r.1) ∧
      (∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st ar hPl.ipa Pt Z H OS s σ m → Rj' Pt { Z with hw := hw } H OS r.1 σ' m) →
      J7LA st Rj' { Z with hw := hw } H OS r.1 σ' m) ∧ Std6KeepA st Z H OS Bf s σ r.1 σ' ⦄ := by
  obtain ⟨x, hcur⟩ := J.sinv.curTcb
  refine WP.spec_mono (delete_asid_jA hA K Da J.toJEntTA D.sub h16 hroot hcur hsplit) ?_
  rintro ⟨s1, a1⟩ ⟨σ', hw', hmem, jx, hform⟩
  dsimp only at jx hform ⊢
  rcases hform with ⟨e, eσ⟩ | ⟨p, hp, hact, f, f', hk, e, hvm⟩
  · subst e
    subst eσ
    exact ⟨_, hw', hmem, D, fun _ _ => rfl, J.of_hwA jx.1.ar (fun _ h => h), hPA, hZT, rfl, rfl, fun _ _ _ _ => VsZ.refl _, fun Rj' h => by
        obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ := J.j7
        exact ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, h Pt Ub vr link R⟩,
      fun {_} _ h => h⟩
  · subst e
    have hlov : (asid &&& 511#u64).val = asid.val % 512 := by
      rw [and_maskA asid 9 _ rfl]; rfl
    have hi : (asid &&& 511#u64).val < 512 := by omega
    have hpS : SchedPageA st Z OS s p := Or.inl hp
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
    have hal : Aligned (peAF p (asid &&& 511#u64)) := vr.al _ (vsW_pageA link hpS hi)
    have osk : OSKeep st OS s (L.wr s (peAF p (asid &&& 511#u64)) 0#u64) :=
      OSKeep.of_in J.ent.os (writesIn_wr hal) fun x hx b hb h1 h2 hF =>
        vr.os b (hF ▸ vsW_pageA link hpS hi) ⟨x, hx, h1, h2⟩
    have pool2 : ∀ {Pt2 Pp2 : Set U64} {Tb2 Hr Te Kt : Set U64} {Lv2 Re bits : U64 → Nat} {n' : U64},
        S1aR2 st H OS Pt2 Pp2 Tb2 Hr Te Kt Lv2 Re bits n' s → p ∈ PoolSet st Pp2 s := by
      intro Pt2 Pp2 Tb2 Hr Te Kt Lv2 Re bits n' R2
      obtain ⟨hpne, hi', hlt, htab⟩ := hact
      have h127 : (hi' &&& 127#u64) = hi' := UScalar.eq_of_val_eq (by
        rw [and_maskA hi' 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
      have hat : wa (L.ksb s) (AtOff hi') = atAF (L.ksb s) hi' := by
        unfold AtOff atAF; rw [h127]
      have word : L.mem s (wa (L.ksb s) (AtOff hi')) = p := by rw [hat]; exact htab
      exact ⟨(R2.poolCaps.present hi' hlt p word hpne).1, AtOff hi', (AtOff.v hi').1, (AtOff.v hi').2.1,
        (AtOff.v hi').2.2, word, hpne⟩
    have R' : ∀ Pt' Ub' : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub' (L.ksb s) Pt' →
        (∀ q, SchedPageA st Z OS s q → q ∈ Pt') → J7R2A st ar hPl.ipa Pt' Z H OS s σ m →
        J7R2A st ar hPl.ipa Pt' Z H OS (L.wr s (peAF p (asid &&& 511#u64)) 0#u64) σ' m := by
      rintro Pt' Ub' vr' link' ⟨Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, sep, KLv, ktK, hik⟩
      exact ⟨_, Tb2, _, Te, Kt, Lv2, Re, bits,
        (poolZeroR2A vr' R2 J.ent.heap D.kind (pool2 R2) hi (hNA p hp _ hi) osk).2, sep.keep osk, KLv, ktK,
        S1aHiK.keep hik ⟨EdgeKeepOn.ofVsZ R2 (VsZ.wr0 vr'.al (vr'.al _ (vsW_pageA link' hpS hi))),
          fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
    have hdr : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad →
        L.mem (L.wr s (peAF p (asid &&& 511#u64)) 0#u64) (wa q 4088#u64) = L.mem s (wa q 4088#u64) := by
      intro y hy q mq ad hq
      obtain ⟨Pt1, Ub1, vr1, -, -, -, -, -, -, -, -, -, -, -, ⟨Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, -⟩⟩ := J.j7
      exact (poolZeroR2A vr1 R2 J.ent.heap D.kind (pool2 R2) hi (hNA p hp _ hi) osk).1 q
        (by rw [R2.highRoots]; exact ⟨y, hy, mq, ad, hq⟩)
    obtain ⟨D', J', hPA', hZT', osk', J7f⟩ := delVs_zeroKeepHwA J D hPA hZT hpS hi (hNA p hp _ hi) (hbf p hp _ hi) jx
      (VsSpecA.of_poolVmA hk hvm) (ClrViewA.of_poolVmA hk hvm) hdr R'
    exact ⟨σ', hw', hmem, D', fun y hy => osk'.capA hy, J', hPA', hZT', L.ksb_wr _ _ _, L.cpu_wr _ _ _,
      fun _ _ vr link => VsZ.wr0 vr.al (vr.al _ (vsW_pageA link hpS hi)), J7f,
      fun {_} sub h => Std6GA.vsZeroA J h sub (fun _ _ _ link => vsW_pageA link hpS hi) (VsSpecA.of_poolVmA hk hvm)
        (fun _ _ _ h' => (ClrViewA.of_poolVmA hk hvm).data h')⟩

end

end

end Fl4ProofsA64.P3
