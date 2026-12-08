/-
P4 (DESIGN.md §9), confidentiality **C11-A1b: the architecture retype with a current VCPU** (`arv_perf_archRetype`).
`ArchRtPre` without `armCurrentVcpu = none`. A non-VCPU architecture type needs nothing about the current VCPU. A VCPU type needs only that
the current VCPU, if any, is a VCPU object (`arv_CurV`): without a reset on the entry state (it follows from `VcpuDom`), with a reset as an
[S] premise on the exits of `resetUntypedCap`. No [J]/[W]; `hcb3` [P] as in `perf_archRetype`.
-/
import Fl4ProofsA64.P4.ConfInvUntypedArch
import Fl4ProofsA64.P4.ConfVcpuArms
import Fl4ProofsA64.P4.ConfVcpuDom

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The current VCPU, if any, is a VCPU object. -/
def arv_CurV (σ : State DetExt) : Prop := ∀ vr en, σ.archState.armCurrentVcpu = some (vr, en) → ∃ g, vcpuAt σ vr = some g

theorem arv_curV_of_dom {σ : State DetExt} (h : VcpuDom σ) : arv_CurV σ := fun vr en hc => by
  obtain ⟨g, _, _, hg, -⟩ := h vr en hc
  exact ⟨g, hg⟩

/-- Both runs write the same object at `p`; only a VCPU object asks that the current VCPU is one (`write_same_any` without "none"). -/
theorem arv_write {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (p : ObjRef) (ko : KernelObject) (hv : ∀ f, ko = .archObj (.vcpu f) → arv_CurV s) :
    StatesEquivFor P Q R S (updK s p ko) (updK t p ko) :=
  { h with
    kheap := fun x hx => by
      by_cases e : x = p
      · subst e; simp [updK]
      · simp [updK, Function.update_of_ne e, h.kheap x hx]
    machine := h.machine
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q = p
      · have es : asidPoolOf (updK s p ko) q = asidPoolOf (updK t p ko) q := by simp [asidPoolOf, updK, e]
        rw [es]
        exact ⟨Iff.rfl, fun _ _ hx hy => by rw [hx] at hy; cases hy; rfl⟩
      · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
    hyp := fun x hx => by
      obtain ⟨a, b, c⟩ := h.hyp x hx
      refine ⟨a, b, ?_⟩
      by_cases e : x = p
      · subst e
        have ev : vcpuAt (updK s x ko) x = vcpuAt (updK t x ko) x := by simp [vcpuAt, updK]
        show vcpuOfState s.machineState.vcpuState (curVcpuOf s.archState.armCurrentVcpu x) s.archState.armGicvcpuNumlistregs (vcpuAt (updK s x ko) x) =
          vcpuOfState t.machineState.vcpuState (curVcpuOf t.archState.armCurrentVcpu x) t.archState.armGicvcpuNumlistregs (vcpuAt (updK t x ko) x)
        rw [← a, ← b, ← ev]
        cases hk : vcpuAt (updK s x ko) x with
        | none => rfl
        | some f =>
          cases hc : curVcpuOf s.archState.armCurrentVcpu x with
          | none => rfl
          | some en =>
            have hko : ko = .archObj (.vcpu f) := by
              simp only [vcpuAt, updK, Function.update_self] at hk
              split at hk <;> rename_i heq <;> cases hk
              exact Option.some.inj heq
            have cur : s.archState.armCurrentVcpu = some (x, en) := by
              unfold curVcpuOf at hc
              split at hc
              · cases hc
              · rename_i q bb heq
                split_ifs at hc with hq
                rw [heq, hq, Option.some.inj hc]
            obtain ⟨g, hg⟩ := hv f hko x en cur
            have hgt : vcpuAt t x = some g := by
              have k : s.kheap x = t.kheap x := h.kheap x hx
              unfold vcpuAt at hg ⊢; rw [← k]; exact hg
            unfold hwVcpuOf at c
            rw [← a, ← b, hc, hg, hgt] at c
            exact (vcpuOfState_eq_iff _ _ _ _ f).2 ((vcpuOfState_eq_iff _ _ _ _ g).1 c)
      · rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c
    fpu := h.fpu }

/-- Writing VCPU objects keeps "the current VCPU is a VCPU object". -/
theorem arv_rg_curV {s : State DetExt} (hv : arv_CurV s) (f : Vcpu) (ptrs : List ObjRef) : arv_CurV (rgSt s ptrs (.archObj (.vcpu f))) := by
  intro vr en hc
  obtain ⟨g, hg⟩ := hv vr en hc
  clear hc
  induction ptrs with
  | nil => exact ⟨g, hg⟩
  | cons p ps ih =>
    by_cases e : vr = p
    · exact ⟨f, by simp [vcpuAt, rgSt, e]⟩
    · obtain ⟨g', hg'⟩ := ih
      exact ⟨g', by simpa [vcpuAt, rgSt, Function.update_of_ne e] using hg'⟩

theorem arv_rg_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (ko : KernelObject)
    (hv : ∀ f, ko = .archObj (.vcpu f) → arv_CurV s) : ∀ ptrs : List ObjRef, ReadsEquiv aag (rgSt s ptrs ko) (rgSt t ptrs ko) ∧ AffectsEquiv aag l (rgSt s ptrs ko) (rgSt t ptrs ko)
  | [] => ⟨hI, hA⟩
  | p :: ps => by
    obtain ⟨I, A⟩ := arv_rg_equiv hI hA ko hv ps
    have hv' : ∀ f, ko = .archObj (.vcpu f) → arv_CurV (rgSt s ps ko) := fun f e => by
      subst e; exact arv_rg_curV (hv f rfl) f ps
    exact ⟨{ I with states := fun d hd => arv_write (I.states d hd) p ko hv' }, fun hc => arv_write (A hc) p ko hv'⟩

/-- `setCap` writes a CNode or a TCB, so every VCPU object stays. -/
theorem arv_setCap_vcpuAt {σ : State DetExt} {c : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State DetExt}
    (h : x ∈ ((setCap c (p, cref) : SMonad DetExt Unit) σ).1) (q : ObjRef) : vcpuAt x.2 q = vcpuAt σ q := by
  obtain ⟨ko, ko', hk, hu, e⟩ := setCap_mem h
  rw [e]
  by_cases hq : q = p
  · subst hq
    cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hu <;> simp [vcpuAt, hk]
  · simp [vcpuAt, Function.update_of_ne hq]

/-- `retypeBody_rrP` whose object step also learns that the `setCap` before it kept every VCPU object. -/
theorem arv_retypeBody_rrP (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hobj : newType ≠ .untyped → ∀ u v : State DetExt, u.archState = s.archState → (∀ q, vcpuAt u q = vcpuAt s q) → ReadsEquiv aag u v → AffectsEquiv aag l u v →
      ∀ (ptrs : List ObjRef) (cd : Domain), ReadsEquiv aag (rgSt u ptrs (defaultObject newType isDevice objSz cd)) (rgSt v ptrs (defaultObject newType isDevice objSz cd)) ∧
        AffectsEquiv aag l (rgSt u ptrs (defaultObject newType isDevice objSz cd)) (rgSt v ptrs (defaultObject newType isDevice objSz cd)))
    (hinit : ∀ u v : State DetExt, ReadsEquiv aag u v → AffectsEquiv aag l u v → ∀ (refs : List ObjRef) (x y : Unit × State DetExt),
      x ∈ ((initArchObjects newType isDevice retypeBase slots.length objSz refs : SMonad DetExt Unit) u).1 →
      y ∈ ((initArchObjects newType isDevice retypeBase slots.length objSz refs : SMonad DetExt Unit) v).1 →
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.cdt = u.cdt ∧ y.2.cdt = v.cdt)
    {x y : Unit × State DetExt} (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold retypeBody at hx hy
  obtain ⟨⟨cap, s1⟩, h1, hx1⟩ := bind_mem hx; obtain ⟨⟨capt, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsrc h1 g1
  dsimp only at hc hs1 ht1; subst hc
  obtain rfl : s = s1 := hs1.symm
  obtain rfl : t = t1 := ht1.symm
  obtain ⟨y2, hy2, hx2⟩ := bind_mem hx1; obtain ⟨z2, hz2, hy2'⟩ := bind_mem hy1
  have e2 := pure_mem hy2; have f2 := pure_mem hz2; subst e2 f2
  obtain ⟨y3, hy3, hx3⟩ := bind_mem hx2; obtain ⟨z3, hz3, hy3'⟩ := bind_mem hy2'
  have e3 := pure_mem hy3; have f3 := pure_mem hz3; subst e3 f3
  obtain ⟨⟨u4, s4⟩, hy4, hx4⟩ := bind_mem hx3; obtain ⟨⟨v4, t4⟩, hz4, hy4'⟩ := bind_mem hy3'
  obtain ⟨hI4, hA4⟩ : ReadsEquiv aag s4 t4 ∧ AffectsEquiv aag l s4 t4 := by
    obtain ⟨p, c⟩ := srcSlot; exact setCap_rr aag l hI hA hsrc hy4 hz4
  obtain ⟨⟨orefs, s5⟩, hy5, hx5⟩ := bind_mem hx4; obtain ⟨⟨orefs', t5⟩, hz5, hy5'⟩ := bind_mem hy4'
  obtain ⟨ho, hr⟩ := retypeRegion_mem hy5; obtain ⟨ho', hr'⟩ := retypeRegion_mem hz5
  dsimp only at ho ho' hr hr'
  have hcd : s4.curDomain = t4.curDomain := hI4.curDomain
  obtain ⟨hI5, hA5⟩ : ReadsEquiv aag s5 t5 ∧ AffectsEquiv aag l s5 t5 := by
    rcases hr with ⟨hu, e⟩ | ⟨hu, e⟩ <;> rcases hr' with ⟨hu', e'⟩ | ⟨hu', e'⟩
    · rw [e, e']; exact ⟨hI4, hA4⟩
    · exact absurd hu hu'
    · exact absurd hu' hu
    · rw [e, e', ← hcd]
      refine hobj hu s4 t4 ?_ (fun q => arv_setCap_vcpuAt (p := srcSlot.1) (cref := srcSlot.2) hy4 q) hI4 hA4 _ _
      obtain ⟨_, _, -, -, e4⟩ := setCap_mem (p := srcSlot.1) (cref := srcSlot.2) hy4
      exact congrArg (fun z : Unit × State DetExt => z.2.archState) e4
  obtain ⟨⟨u6, s6⟩, hy6, hx6⟩ := bind_mem hx5; obtain ⟨⟨v6, t6⟩, hz6, hy6'⟩ := bind_mem hy5'
  rw [ho] at hy6 hx6; rw [ho'] at hz6 hy6'
  obtain ⟨c4, -⟩ := setCap_cdt hy4; obtain ⟨d4, -⟩ := setCap_cdt hz4
  have cs5 : CdtLab aag s5 := by
    rcases hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;> (have h' : s4.cdt a = some p := hap; rw [c4] at h'; exact cs a p h')
  have ct5 : CdtLab aag t5 := by
    rcases hr' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;> (have h' : t4.cdt a = some p := hap; rw [d4] at h'; exact ct a p h')
  obtain ⟨hI6, hA6, c6, d6⟩ := hinit s5 t5 hI5 hA5 _ _ _ hy6 hz6
  exact createCapLoop_rr aag l _ hI6 hA6 (fun a p h => cs5 a p (c6 ▸ h)) (fun a p h => ct5 a p (d6 ▸ h)) (fun z hz => hdest z.1 (List.of_mem_zip hz).1) hx6 hy6'

/-- **The retype body for any object type**; only a VCPU type asks that the current VCPU is a VCPU object (`retypeBody_rr_any`). -/
theorem arv_retypeBody_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hv : newType = .archObject .vcpuObj → arv_CurV s) {x y : Unit × State DetExt}
    (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  arv_retypeBody_rrP aag l hI hA hsrc hdest cs ct
    (fun hu u _ ha hq hI hA ptrs cd => arv_rg_equiv hI hA _ (fun f e vr en hc => by
      have hn : newType = .archObject .vcpuObj := by
        cases newType <;> simp [defaultObject] at e hu ⊢
        rename_i a; cases a <;> simp [defaultArchObject] at e ⊢
      rw [ha] at hc; rw [hq]; exact hv hn vr en hc) ptrs)
    (fun u v hI hA _ x y hx hy => by
      obtain ⟨m1, e1⟩ := initArchObjects_rest hx
      obtain ⟨m2, e2⟩ := initArchObjects_rest hy
      rw [e1, e2]; exact ⟨hI.restSet m1 m2, hA.restSet m1 m2, rfl, rfl⟩) hx hy

/-- `ArchRtPre` with "no current VCPU" replaced: nothing for a non-VCPU type; `arv_CurV` for a VCPU type ([S] after a reset). -/
def arv_ArchRtPre (aag : PASA L) (K : State DetExt → Prop) : Invocation → State DetExt → Prop
  | .invokeUntyped (.retype src r b rb nt sz slots dev) => fun s => UtOk aag (.retype src r b rb nt sz slots dev) ∧ PasRefined aag s ∧
      (r = false → nt = .archObject .vcpuObj → arv_CurV s) ∧ (r = true → RstPre aag K (.invokeUntyped (.retype src r b rb nt sz slots dev)) s ∧
        (nt = .archObject .vcpuObj → ∀ s1, (Except.ok (), s1) ∈ ((resetUntypedCap src : PMonad DetExt Unit) s).1 → arv_CurV s1))
  | _ => fun _ => False

/-- **The architecture retype arm of `performInvocation` with a current VCPU**, with and without the reset (`perf_archRetype`). -/
theorem arv_perf_archRetype (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (hcb3 : 3 ≤ resetChunkBits) (block call canDonate : Bool)
    {inv : Invocation} (h : IsArchRt inv) : PerfArm aag l (arv_ArchRtPre aag K inv) (performInvocation block call canDonate inv) := by
  intro s t hI hA hs ht
  cases inv with
  | invokeUntyped i =>
    obtain ⟨⟨p, cref⟩, reset, base, rb, nt, sz, slots, dev⟩ := i
    obtain ⟨hok, ps, hv, hr⟩ := hs
    obtain ⟨-, pt, -, hr'⟩ := ht
    refine perfSeq_rr aag l (m := invokeUntyped (.retype (p, cref) reset base rb nt sz slots dev)) (fun x hx y hy => ?_)
    unfold invokeUntyped at hx hy
    dsimp only at hx hy
    cases reset
    · have w : (NonDetE.whenE ((false : Bool) = true) (resetUntypedCap (p, cref)) : PMonad DetExt Unit) = NonDetE.returnOk () := by
        unfold NonDetE.whenE; rw [if_neg (by simp)]; rfl
      rw [w] at hx hy
      have hx := bindE_ret hx
      have hy := bindE_ret hy
      exact liftE_rr (fun a ha b hb => ⟨rfl, arv_retypeBody_rr aag l hI hA hok.1 hok.2 (CdtLab.ofPas ps ctx.wf) (CdtLab.ofPas pt ctx.wf) (hv rfl) ha hb⟩) x hx y hy
    · have w : (NonDetE.whenE ((true : Bool) = true) (resetUntypedCap (p, cref)) : PMonad DetExt Unit) = resetUntypedCap (p, cref) := by
        unfold NonDetE.whenE; rw [if_pos rfl]
      rw [w] at hx hy
      obtain ⟨⟨-, hown, -, ks, d, b, z, f, hc, hg⟩, hv1⟩ := hr rfl
      obtain ⟨⟨-, -, -, -, d', b', z', f', hc', hg'⟩, -⟩ := hr' rfl
      refine err_bind aag l (resetUntypedCap_rr aag l hI hA hok.1 (ctx.curSc _ ks)) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_) x hx y hy
      have ps1 := (resetUntypedCap_step ps hown hc hg hcb3 h1).2
      have pt1 := (resetUntypedCap_step pt hown hc' hg' hcb3 g1).2
      exact liftE_rr (fun a ha b hb => ⟨rfl, arv_retypeBody_rr aag l hI1 hA1 hok.1 hok.2 (CdtLab.ofPas ps1 ctx.wf) (CdtLab.ofPas pt1 ctx.wf) (fun e => hv1 e s1 h1) ha hb⟩)
  | _ => exact h.elim

/-- The old precondition implies the new one, so `arv_perf_archRetype` covers every use of `perf_archRetype`. -/
theorem arv_of_ArchRtPre {aag : PASA L} {K : State DetExt → Prop} {inv : Invocation} {s : State DetExt} (h : ArchRtPre aag K inv s) :
    arv_ArchRtPre aag K inv s := by
  cases inv with
  | invokeUntyped i =>
    obtain ⟨⟨p, cref⟩, reset, base, rb, nt, sz, slots, dev⟩ := i
    obtain ⟨hok, ps, hn, hr⟩ := h
    have none_cur : ∀ σ : State DetExt, σ.archState.armCurrentVcpu = none → arv_CurV σ := fun σ e _ _ hc => by rw [e] at hc; cases hc
    exact ⟨hok, ps, fun _ _ => none_cur s hn, fun e => ⟨hr e, fun _ s1 h1 => none_cur s1 (resetUntypedCap_vcpu p cref s hn _ h1)⟩⟩
  | _ => exact h.elim

end

end Fl4ProofsA64.P4
