/-
# P2 (line P2-NBW, generation 4): the NBWait slot's `SlotOblV15` / `InsV15V`, and the closed V15 top with NBWait

The I/O port slot's CoreView route (P2/ViewSafeIoU8 `io_narrowV` / `io_viewSafe`, P2/StFamC `vSafe_ioC`,
P2/InsV15Io `io_k0_insA` / `insAP_io_view_C`, P2/InsV15W11 `w11B_noGS`) for E2EPV15NbwS's family `nbwSlotPX`:

* **`nbw_narrowV`**: the NBWait path at core `c`'s view has `CoreView.NarrowV` — accepted runs by `nbw_acc` at
  `userV K` and `nbw_accN` at `userP K` with `io_narA_view` / `nbwNar_view` (joined on the guard), declined runs at an
  alternative by `nbw_decN` with `io_narD_view` / `nbwNarD_bt` / `nbwNarD_ns`; the empty path where the record fails;
* **`vSafe_nbw`** (`SlotOblV15.vs`: `viewSafeAt_of_narrow`);
* **`nbw_noGS`**: the path at the view touches no `PWE K E` word but user words (`nbw_avoidPX` at `KU K E`,
  `noPWE_of_avoid`, as `w11B_noGS`);
* **`nbw_k0_insA`** (`insAVQ` with the two `NarrowV` halves and `nbw_noGS`), **`insV15V_nbw`** (`InsV15V`:
  `nbwStart_at` at the view, `atAF_view`, `epochPteN_view_of`; the re-annotated case by `insAP_annV`);
* **`slotOblV15_nbw`** (`sf` by `nbwStart_at`, `vs` by `vSafe_nbw`, `fh` vacuous: `NoV := False`);
* **`serializable_fl4_V15_pmKADN_nbw`**: `serializable_fl4_V15_pmKADN_C` with `c2 := ExecCfg.nbw`, its `O2` / `I2`
  discharged.
* (gen 5) **`ExecV15C.map`** (`ExecV15.map` for `ExecV15C`) and **`serializable_fl4_V15_pmKADZ_C_of_nbw`**:
  InsV15Pm's `serializable_fl4_V15_pmKADZ_C` (statement verbatim) as a corollary of the NBWait-extended top, so
  `serializable_fl4_V15_pmKADN_nbw` is the single authoritative V15 top (a `nativePmKAD B` execution is a sum
  execution on `.inl`).

Premises of `serializable_fl4_V15_pmKADN_nbw`: those of `serializable_fl4_V15_pmKADN_C` without `c2`, `O2`, `I2`;
the NBWait starts' facts are E2EPV15NbwS's `NbwStart` [P] inside the execution's start steps. No new named premise.
New module; no existing statement changed.
-/
import Fl4Proofs.P2.E2EPV15NbwS
import Fl4Proofs.P2.InsV15Io
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.E2EP
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1 Fl4Proofs.P2 Fl4Proofs.P2.PathObl Fl4Proofs.P2.OwnMapV
  Fl4Proofs.P2.OwnMapP
open Fl4Proofs.P2.E2EV
open Fl4Proofs.P2.E2E (StartAt SP LocalPath)
open Fl4Proofs.P2.Serial (Owner Cfg Init ArmInv NoLoc RunAll VEq Safe InsA InsAP insAP_of_insA)
open Fl4Proofs.P2.CoreView (view VN VKc VNW VDD NarrowV)
open Fl4Proofs.P2.MmuAD (MmuAD ADEq NotPresent adEq_equiv)

noncomputable section
open Classical

section narrow
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- (P2-NBW gen 4) **The NBWait path at core `c`'s view has `NarrowV`** (module docstring). -/
theorem nbw_narrowV (j : NbwArg S) (K : KLayoutP) (hK : RegionOKP K) (hU : UserOKP K) (c : U64) (ρ : U64 → U64) :
    NarrowV (K := K) (c := c) (ρ := ρ) (nbwSlotPX st ar hA hm j K (view K.toKLayout c ρ) hK hU) := by
  by_cases hp : (nbwSlotX st ar hA hm).Prem j K.toKLayoutV (view K.toKLayout c ρ)
  · rw [nbwSlotPX_at st ar hA hm hp]
    have preP : ∀ s, NbwPreX st j K.toKLayoutV (view K.toKLayout c ρ) s ∧ QPs K st s →
        NbwPre st (userP K) K.heap.tcbs j.io.Cs j.io.Ω K.heap j.io.Sg K.heap.replies K.heap.scs K.heap.ntfns
          K.heap.scBits j.io.Ac j.io.Locks j.n s :=
      fun s hs => NbwPre.toUserP hK hs.2.ks hs.1.1
    have e : ∀ (st' : machine.Store S), Narrow st st' → ∀ s a,
        syscall.handle_nbwait_local st' ar s a j.io.number j.n =
          interp st' ar (R.syscall.handle_nbwait_local j.io.number j.n) s a :=
      fun st' N s a => IsProg.on (nbw_isProg S j.io.number j.n) ar st (fun _ => True) st' N s trivial a
    refine ⟨?_, ?_⟩
    · intro s a r hs hc hmm hr hb
      obtain ⟨hs1, hs2⟩ := hs
      have hs' : NbwPreX st j K.toKLayoutV (view K.toKLayout c ρ) s := hs1
      have hq : QPs K st s := hs2
      obtain ⟨b, s1, a1⟩ := r
      have hb' : b = true := hb
      subst hb'
      have hr' : syscall.handle_nbwait_local st ar s a j.io.number j.n = ok (true, s1, a1) := hr
      have hc' : L.cpu s = c := hc
      have hmm' : ∀ x, Aligned x → x ∉ K.user → L.mem s x = view K.toKLayout c ρ x := hmm
      have P' := preP s ⟨hs', hq⟩
      have g1 := nbw_acc hA (Locks := j.io.Locks) hs'.1 hr'
      have g2 := nbw_accN hA (Locks := j.io.Locks) P' (CoreView.io_narA_view P'.io hK hc' hmm')
        (CoreView.nbwNar_view P' hK hmm') hr'
      have w1 := (interp_guard _ s a _ ((e _ (Narrow.guard _ _ _) s a).symm.trans g1)).2
      have w2 := (interp_guard _ s a _ ((e _ (Narrow.guard _ _ _) s a).symm.trans g2)).2
      show syscall.handle_nbwait_local
        (guard st (fun b => VN K c ρ b ∧ (rsE (· ∈ K.ptes) (IoRS (st := st) (userV K.toKLayoutV) j.io.Locks) s b ∨
          VKc K.toKLayout c ρ b)) (VNW K c ρ)) ar s a j.io.number j.n = ok (true, s1, a1)
      exact (e _ (Narrow.guard _ _ _) s a).trans (guard_of_within (st := st) (L := L) (ar := ar) _ s a _
        ((e _ (Narrow.self _) s a).symm.trans hr')
        (Within.mono (fun b hb => ⟨hb.2.2, Or.inl ⟨hb.1, fun hq => hb.2.1.2.1 (Or.inr hq)⟩⟩)
          (fun b hb => hb.2.2) _ s a (Fl4Proofs.P2.E2E.within_and _ s a w1 w2)))
    · intro s a r hs hc hmm hr hn s' r' hA' h'
      obtain ⟨hs1, hs2⟩ := hs
      have hs' : NbwPreX st j K.toKLayoutV (view K.toKLayout c ρ) s := hs1
      have hq : QPs K st s := hs2
      have hc' : L.cpu s = c := hc
      have hmm' : ∀ x, Aligned x → x ∉ K.user → L.mem s x = view K.toKLayout c ρ x := hmm
      have hAc' : PathObl.Alt st (rsE (· ∈ K.ptes) (IoRS (st := st) (userV K.toKLayoutV) j.io.Locks) s)
          (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout (view K.toKLayout c ρ)) (· ∈ K.user) s s' := hA'
      have Al : PathObl.Alt st (IoRS (st := st) (userP K) j.io.Locks s) (OwnMap.cls (userP K))
          (OwnMap.ko (userP K) (view K.toKLayout c ρ)) (· ∈ (userP K).user) s s' :=
        ⟨hAc'.cpu, hAc'.ksb, hAc'.masks,
          fun x hx => hAc'.read x ⟨⟨hx.1, fun hu => hx.2.1 (Or.inl hu), hx.2.2⟩, fun hp => hx.2.1 (Or.inr hp)⟩,
          fun x hx hu hk => hAc'.clsEq x (fun hr => hx ⟨hr.1.1, fun hu' => Or.elim hu' hr.1.2.1 hr.2, hr.1.2.2⟩)
            (fun h => hu (Or.inl (Or.inl h))) hk⟩
      have hr' : syscall.handle_nbwait_local st ar s a j.io.number j.n = ok r := hr
      have h'' : syscall.handle_nbwait_local st ar s' a j.io.number j.n = ok r' := h'
      have hn' : r.1 ≠ true := hn
      have P' := preP s ⟨hs', hq⟩
      have hRS : L.mem s (tmA (L := L) s) ≠ 0#u64 →
          rsE (· ∈ K.ptes) (IoRS (st := st) (userV K.toKLayoutV) j.io.Locks) s
            (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64) := fun h0 =>
        ⟨hs'.1.io.td (Locks := j.io.Locks) h0, fun hp => (P'.io.td (Locks := j.io.Locks) h0).2.1 (Or.inr hp)⟩
      exact nbw_decN hA P' (CoreView.io_narD_view P'.io hK hc' hmm' hRS) (CoreView.nbwNarD_bt P' hK)
        (CoreView.nbwNarD_ns P' hK hmm') Al hr' hn' h''
  · have key : ∀ (P : E2E.LocalPath (OwnMap.own (userV K.toKLayoutV)) (OwnMap.cls (userV K.toKLayoutV))
        (OwnMap.ko (userV K.toKLayoutV) (view K.toKLayout c ρ)) (· ∈ (userV K.toKLayoutV).user))
        (W : NoVcpuRW K.toKLayoutV P)
        (hAv : AvoidP K ((LocalPath.liftV hK.base (LocalPath.atV hK.base P W) (noVcpuRd_atV hK.base P W)).rJ K
          (fun b hb => Or.inl hb))),
        P = LocalPath.void (fl4Dflt st ar hm)
          (OwnMap.ko_aligned (regionOK_userV hK.base) (userOK_userV hK.base hU.base) (view K.toKLayout c ρ)) →
        NarrowV (K := K) (c := c) (ρ := ρ) (LocalPath.cutLiftP hK hU
          (fun x hx => ko_pte hK hx (view K.toKLayout c ρ)) _ hAv) := by
      rintro P W hAv rfl
      exact ⟨fun s _ _ hs => absurd hs.1 id, fun s _ _ hs => absurd hs.1 id⟩
    exact key _ _ (nbw_avoidPX st ar hA hm j K (view K.toKLayout c ρ) hK hU) (dif_neg hp)

/-- (P2-NBW gen 4) **The NBWait path at the view touches no `PWE K E` word but user words** (`w11B_noGS`'s
argument with `nbw_avoidPX`). -/
theorem nbw_noGS (j : NbwArg S) {K : KLayoutP} {E : U64 → U64} (hK : RegionOKP K) (hU : UserOKP K)
    (nv : K.vcpus = ∅) (hcv : K.ptes = ptesR K E) {c : U64} {ρ : U64 → U64}
    (hT : ∀ hi : U64, hi.val < 2048 → CoreView.view K.toKLayout c ρ (atAF K.ksb hi) = E (atAF K.ksb hi)) :
    (nbwSlotPX st ar hA hm j K (CoreView.view K.toKLayout c ρ) hK hU).NoGStarts (PWE K E)
      (CoreView.view K.toKLayout c ρ) := by
  intro s1 s2 a hp hmm hAl
  letI := (nbwSlotPX st ar hA hm j K (CoreView.view K.toKLayout c ρ) hK hU).L
  have hqK : QPt K (nbwSlotPX st ar hA hm j K (CoreView.view K.toKLayout c ρ) hK hU) s1 := hp.2
  have hq : QPt (KU K E) (nbwSlotPX st ar hA hm j K (CoreView.view K.toKLayout c ρ) hK hU) s1 :=
    qPs_ku_of hcv hqK fun hi hhi =>
      (hmm _ (hqK.al hi hhi) (fun hu => hqK.uoff _ (Or.inl hu) hi hhi rfl)).trans (hT hi hhi)
  have hK' := regionOKP_ku (E := E) hK nv
  have hU' := userOKP_ku (E := E) hU
  have hAv := nbw_avoidPX st ar hA hm j (KU K E) (CoreView.view K.toKLayout c ρ) hK' hU'
  obtain ⟨hp1, -⟩ := hp
  exact LocalPath.noPWE_of_avoid _ (fun _ _ h => ownV_pwe_gate hK nv h) hAv ⟨hp1, hq⟩ hAl
    (fun x hx hn => ⟨hx, fun hp => hn (pte_ku hU hp)⟩) a

end narrow

section ins
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] [Fl4Proofs.P1.PlainStore st]
variable {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar)
variable {A3 : Type} {arI : machine.Arch A3} {AR : A3 → Fl4Spec.Cr3 → Prop} {MR : A3 → Fl4Spec.MachineState → Prop}

/-- (P2-NBW gen 4) **The NBWait starts' `VSafe`** (`vSafe_ioC`'s route: `viewSafeAt_of_narrow` on `nbw_narrowV`). -/
theorem vSafe_nbw {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {hK : RegionOKP K} {hU : UserOKP K} {c : U64} {k : SP}
    {ρ : U64 → U64} {j : NbwArg S} (hM : MapsP K s)
    (hV : VEq s.own s.cls s.ko c (fun l => s.lk l = some c) ρ s.mem) :
    VSafe (nbwSlotPX st ar hA (masksWr_plain st)) s K c k hK hU ρ j := by
  intro _ hP
  rw [hM.own, hM.cls, hM.ko] at hV ⊢
  exact CoreView.viewSafeAt_of_narrow hK hU _ (nbw_narrowV st ar hA (masksWr_plain st) j K hK hU c ρ) hV hP

set_option maxHeartbeats 4000000 in
/-- (P2-NBW gen 4) **The NBWait body is `InsA` at every view start without a VCPU** (`io_k0_insA`'s argument). -/
theorem nbw_k0_insA (j : NbwArg S) (K : KLayoutP) (hK : RegionOKP K) (hU : UserOKP K) (nv : K.vcpus = ∅)
    (c : U64) (hs : U64 → Prop) (ρ μ : U64 → U64) (k0 : SP) (E' : U64 → U64)
    (hV : VEq (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) c hs ρ μ)
    (hcv : K.ptes = ptesR K E')
    (hT : ∀ hi : U64, hi.val < 2048 → view K.toKLayout c ρ (atAF K.ksb hi) = E' (atAF K.ksb hi))
    (hS : StartAt (nbwSlotPX st ar hA (masksWr_plain st) j K (view K.toKLayout c ρ) hK hU)
      c hs (view K.toKLayout c ρ) k0) :
    InsA (PWE K E') ADEq NotPresent (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) c hs μ k0 := by
  have hko := Fl4Proofs.P2.CoreView.ko_of_veq hK hV
  have hG := nbw_noGS st ar hA (masksWr_plain st) j hK hU nv hcv hT
  have hN := nbw_narrowV st ar hA (masksWr_plain st) j K hK hU c ρ
  obtain ⟨σ, a, hpre, hc, hl, hμ, rfl⟩ := hS
  have := E2E.LocalPath.insAVQ
    (nbwSlotPX st ar hA (masksWr_plain st) j K (view K.toKLayout c ρ) hK hU)
    (NP := NotPresent) adEq_equiv (pwe_own hK) (fun x hx => pwe_ko hK μ hx)
    (moveHeldP hK) (ownDepP hK hU) (ρv := view K.toKLayout c ρ) (ρ := ρ) (μ := μ) (σ := σ) (a := a)
    hpre hμ (by rw [hc, hl]; exact hV)
    (N := VN K c ρ) (Kc := VKc K.toKLayout c ρ) (NW := VNW K c ρ) (DD := VDD K.toKLayout c ρ)
    (fun x h => h.1) (fun x h => h.2) (fun x h => by rw [hko]; exact h) (fun x h => ⟨h.1, h.2.1⟩)
    (fun m m' h y hy => Fl4Proofs.P2.CoreView.vown_off hK hU m m' h y hy)
    (fun q hq m v y hy => Fl4Proofs.P2.CoreView.vown_upd hK hq.2.2 m v y hy)
    (NR := fun s0 b => VN K c ρ b ∧
      ((nbwSlotPX st ar hA (masksWr_plain st) j K (view K.toKLayout c ρ) hK hU).RS s0 b ∨
        VKc K.toKLayout c ρ b))
    (NWs := fun _ => VNW K c ρ) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ => True) trivial (fun _ _ _ _ _ _ _ => trivial)
    (fun s0 r h1 _ h0 h2 h3 h4 => hN.1 s0 a r h1 (h0.trans hc) h2 h3 h4)
    (fun s0 r h1 _ h0 h2 h3 h4 => hN.2 s0 a r h1 (h0.trans hc) h2 h3 h4)
    (fun s0 s h1 _ _ h2 h3 => hG s0 s a h1 h2 h3)
  rw [hc, hl] at this; exact this

set_option maxHeartbeats 4000000 in
/-- (P2-NBW gen 4) **`InsV15V` of the NBWait configuration** (`insAP_io_view_C`'s glue; module docstring). -/
theorem insV15V_nbw : InsV15V (L := L) arI AR MR (ExecCfg.nbw st ar hA) := by
  intro Ch s K E hK hU c k k0 ρ j nv hC J hM hVq hi hk
  have hE := epochPteN_view_of J nv hM hVq
  have hS : StartAt (nbwSlotPX st ar hA (masksWr_plain st) j K (view K.toKLayout c ρ) hK hU) c
      (fun l => s.lk l = some c) (view K.toKLayout c ρ) k0 := nbwStart_at (hK := hK) (hU := hU) hC hE hi
  have hT : ∀ hi : U64, hi.val < 2048 → view K.toKLayout c ρ (atAF K.ksb hi) = E (atAF K.ksb hi) :=
    fun hi hhi => atAF_view L J nv hM hVq (bun_of_chain st (arI := arI) (AR := AR) (MR := MR) hC) hhi
  have h1 : InsAP (PWE K E) ADEq NotPresent s.own s.cls s.ko c (fun l => s.lk l = some c) ∅ s.mem k0 := by
    have hV := hVq
    rw [hM.own, hM.cls, hM.ko] at hV ⊢
    exact insAP_of_insA (nbw_k0_insA st ar hA j K hK hU nv c _ ρ s.mem k0 E hV J.conv hT hS)
  rcases hk with ⟨rfl, -⟩ | rfl
  · exact h1
  · exact insAP_annV h1

/-- (P2-NBW gen 4) **`SlotOblV15` of the NBWait configuration** (module docstring). -/
theorem slotOblV15_nbw : SlotOblV15 (L := L) arI AR MR (ExecCfg.nbw st ar hA) where
  sf := fun _ _ _ hK hU _ _ _ _ hC hE hsf => nbwStart_at (hK := hK) (hU := hU) hC hE hsf
  vs := fun _ _ _ _ _ _ _ _ hM hV _ => vSafe_nbw st ar hA hM hV
  fh := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn => hn.elim

end ins

/-! ## Mapping a re-based execution along an index map -/

section mapC
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] [Fl4Proofs.P1.PlainStore st]
variable {A3 : Type} {arI : machine.Arch A3} {AR : A3 → Fl4Spec.Cr3 → Prop} {MR : A3 → Fl4Spec.MachineState → Prop}
variable {ι κ : Type}

/-- (P2-NBW gen 5) **An `ExecV15C` over `c1` is one over `c2`** along `f` (E2EPV15Pm's `ExecV15.map` on the
re-based platform), when start facts, `NoV`, `VcpuOK` and `AdStep` map. -/
theorem ExecV15C.map {c1 : ExecCfg S ι} {c2 : ExecCfg S κ} (f : ι → κ)
    (hSF : ∀ Ch K m hK hU c hs q i, c1.SF Ch K m hK hU c hs q i → c2.SF Ch K m hK hU c hs q (f i))
    (hN : ∀ i, ¬ c1.NoV i → ¬ c2.NoV (f i)) (hV : ∀ K m, c1.VcpuOK K m → c2.VcpuOK K m)
    (hA : ∀ K E m a x, c1.AdStep K E m a x → c2.AdStep K E m a x) {P : LocPlatC st arI AR MR}
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} {Ch0 Ch : U64 → S → Prop} {E : U64 → U64}
    (h : ExecV15C c1 P s0 K0 Ch0 s K Ch E) : ExecV15C c2 P s0 K0 Ch0 s K Ch E := by
  induction h with
  | refl => exact .refl
  | step _ hS g ih =>
    refine .step ih hS ⟨g.arm, fun p0 k W hph hK hU => ?_, g.serX,
      fun hs => ⟨hV _ _ (g.serC hs).1, (g.serC hs).2⟩, g.serG, g.keep⟩
    obtain ⟨ρ, hVq, i, k0, hi, hk⟩ := g.start p0 k W hph hK hU
    exact ⟨ρ, hVq, f i, k0, hSF _ _ _ _ _ _ _ _ _ hi, hk.imp (fun ⟨e, hn⟩ => ⟨e, hN i hn⟩) id⟩
  | hw _ hH ih => exact .hw ih hH
  | ad _ hA' ih => exact .ad ih (hA _ _ _ _ _ hA')

end mapC

section top
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] [Fl4Proofs.P1.PlainStore st]
variable {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar) (a0 : A)
variable {A3 : Type} {arI : machine.Arch A3} {AR : A3 → Fl4Spec.Cr3 → Prop} {MR : A3 → Fl4Spec.MachineState → Prop}
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}

/-- (P2-NBW gen 4) **The V15 top with the NBWait slot beside `nativePmKAD B`** (module docstring):
`serializable_fl4_V15_pmKADN_C` at `c2 := ExecCfg.nbw`, `O2` / `I2` discharged. -/
theorem serializable_fl4_V15_pmKADN_nbw (P : LocPlatCR st arI AR MR) (B : PmObl7 st Cs Ω Sg Ac Locks)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} {Ch0 Ch : U64 → S → Prop} {E : U64 → U64} (h0 : Init s0)
    (hA0 : ArmInv s0) (hB : ∀ e, SerExitC P.toC K0.toKLayoutV (Ch0 e))
    (hc0 : K0.vcpus = ∅ ∧ K0.ptes = ptesR K0 s0.mem) (hM0 : MapsP K0 s0)
    (h : ExecV15C ((ExecCfg.nativePmKAD st ar hA a0 arI AR MR B).sum (ExecCfg.nbw st ar hA)) P.toC s0 K0 Ch0 s K Ch
      E)
    (hq : NoLoc s) :
    ∃ ℓ : List SP, ℓ.Perm s.log ∧ RunAll ℓ s0.mem s.mem :=
  serializable_fl4_V15_pmKADN_C st ar hA a0 P B (ExecCfg.nbw st ar hA) (slotOblV15_nbw st ar hA)
    (insV15V_nbw st ar hA) h0 hA0 hB hc0 hM0 h hq

/-- (P2-NBW gen 5) **`serializable_fl4_V15_pmKADZ_C` from the NBWait-extended top**: every `ExecV15C (nativePmKAD B)`
execution is one over `nativePmKAD B ⊕ ExecCfg.nbw` (`ExecV15C.map Sum.inl`: start facts, `NoV`, `VcpuOK` and
`AdStep` of the sum on `.inl` are the base's by definition), so InsV15Pm's top is a corollary of
`serializable_fl4_V15_pmKADN_nbw` (the statement of `serializable_fl4_V15_pmKADZ_C`, verbatim). -/
theorem serializable_fl4_V15_pmKADZ_C_of_nbw (P : LocPlatCR st arI AR MR)
    (B : PmObl7 st Cs Ω Sg Ac Locks)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} {Ch0 Ch : U64 → S → Prop} {E : U64 → U64} (h0 : Init s0)
    (hA0 : ArmInv s0) (hB : ∀ e, SerExitC P.toC K0.toKLayoutV (Ch0 e))
    (hc0 : K0.vcpus = ∅ ∧ K0.ptes = ptesR K0 s0.mem)
    (hM0 : MapsP K0 s0) (h : ExecV15C (ExecCfg.nativePmKAD st ar hA a0 arI AR MR B) P.toC s0 K0 Ch0 s K Ch E)
    (hq : NoLoc s) :
    ∃ ℓ : List SP, ℓ.Perm s.log ∧ RunAll ℓ s0.mem s.mem :=
  serializable_fl4_V15_pmKADN_nbw st ar hA a0 P B h0 hA0 hB hc0 hM0
    (ExecV15C.map (c2 := (ExecCfg.nativePmKAD st ar hA a0 arI AR MR B).sum (ExecCfg.nbw st ar hA)) Sum.inl
      (fun _ _ _ _ _ _ _ _ _ hi => hi) (fun _ hn => hn) (fun _ _ hv => hv) (fun _ _ _ _ _ ha => ha) h) hq

end top

end
end Fl4Proofs.P2.E2EP
