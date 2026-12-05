/-
P3 (AArch64, delete hooks W2): **the deletion loop's record across a pool-word zero and a new hardware root**, the
`delete_asid` sibling of `P3/DelZeroKeepA`'s `delVs_zeroKeepA`.

* `ClrViewA σ σ'`: the spec step keeps or clears VSpace entries *as seen by the unmapped caps* (the tables, Stage-2
  roots and windows), and may change anything else (ASID pools): what `UnmPtSpecA` reads of `ClrA`.
* `UnmPtSpecA.hwA`: `UnmPtSpecA` does not depend on the ghost hardware root.
* `delVs_zeroKeepHwA`: `delVs_zeroKeepA` with the hardware-root ghost `hw'` free and `ClrViewA` for `ClrA`.
* `JStage3TA.of_hwA`: the record at a new hardware root, store and spec state unchanged.

No new premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.DelZeroKeepA
import Fl4ProofsA64.P3.DelAsidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- What `UnmPtSpecA` reads of the spec step (module docstring). -/
structure ClrViewA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  pt : ∀ {p : Fl4SpecA64.ObjRef} {t : Fl4SpecA64.PT}, σ.kheap p = some (.archObj (.pageTable t)) →
    ∃ t', σ'.kheap p = some (.archObj (.pageTable t')) ∧ Fl4SpecA64.ptType t' = Fl4SpecA64.ptType t ∧
      ∀ i, Fl4SpecA64.ptApply t' i = Fl4SpecA64.ptApply t i ∨ Fl4SpecA64.ptApply t' i = .invalidPTE
  s2 : ∀ {p : Fl4SpecA64.ObjRef} {es}, σ.kheap p = some (.archObj (.ext (.stage2Root es))) →
    ∃ es', σ'.kheap p = some (.archObj (.ext (.stage2Root es'))) ∧ ∀ i, es' i = es i ∨ es' i = .invalidPTE
  hv : ∀ {p : Fl4SpecA64.ObjRef} {l}, σ.kheap p = some (.archObj (.ext (.highVSpace l))) →
    ∃ l', σ'.kheap p = some (.archObj (.ext (.highVSpace l'))) ∧ ∀ i, l' i = l i ∨ l' i = .invalidPTE
  data : ∀ {p : Fl4SpecA64.ObjRef} {dev : Bool} {pg : Fl4SpecA64.VMPageSize},
    σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg))

theorem ClrA.view {σ σ' : Fl4SpecA64.State Unit} (h : ClrA σ σ') : ClrViewA σ σ' :=
  ⟨fun e => h.pt e, fun e => h.s2 e, fun e => h.hv e, fun e => h.dataA _ _ _ e⟩

/-- A step that changes the heap only at an ASID pool object (entry updates), whatever else it keeps. -/
theorem ClrViewA.of_poolA {σ σ' : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {f : Fl4SpecA64.AsidPool}
    (hq : σ.kheap q = some (.archObj (.asidPool f))) (hk : ∀ p, p ≠ q → σ'.kheap p = σ.kheap p) : ClrViewA σ σ' := by
  have ne : ∀ p (o : Fl4SpecA64.KernelObject), σ.kheap p = some o → (∀ a, o ≠ .archObj (.asidPool a)) → p ≠ q := by
    intro p o e hn hp
    subst hp
    rw [hq] at e
    exact hn f (Option.some.inj e).symm
  refine ⟨fun {p t} e => ⟨t, ?_, rfl, fun i => Or.inl rfl⟩, fun {p es} e => ⟨es, ?_, fun i => Or.inl rfl⟩,
    fun {p l} e => ⟨l, ?_, fun i => Or.inl rfl⟩, fun {p dev pg} e => ?_⟩
  · rw [hk p (ne p _ e (fun a h => by cases h))]; exact e
  · rw [hk p (ne p _ e (fun a h => by cases h))]; exact e
  · rw [hk p (ne p _ e (fun a h => by cases h))]; exact e
  · rw [hk p (ne p _ e (fun a h => by cases h))]; exact e

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem UnmTabA.hwA {Z : XSetsA} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit} {ty : Fl4SpecA64.PtType}
    {p : U64} {hw : HwRootA} (h : UnmTabA (L := L) st Z m s σ ty p) :
    UnmTabA (L := L) st { Z with hw := hw } m s σ ty p :=
  ⟨h.inv, h.spec, ⟨fun i hi hf => h.off.mem i hi
    (FootA.monoA (Z := { { Z with hw := hw } with S1 := ∅ }) (Z' := { Z with S1 := ∅ }) rfl rfl (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) hf),
    fun q hq => h.off.obj q hq⟩⟩

theorem UnmPtSpecA.hwA {Z : XSetsA} {m : Fl4SpecA64.McState} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {hw : HwRootA} (h : UnmPtSpecA (L := L) st Z m OS s σ) : UnmPtSpecA (L := L) st { Z with hw := hw } m OS s σ :=
  ⟨fun u hu p a v c => (h.pt u hu p a v c).hwA, fun u hu p a c => (h.vs u hu p a c).hwA, h.s2, h.hv⟩

theorem VsSpecA.refl' (σ : Fl4SpecA64.State Unit) : VsSpecA σ σ := ⟨rfl, fun _ => Or.inl rfl, fun _ _ h => h⟩

/-- **The record at a new hardware root**: nothing else changes (module docstring). -/
theorem JStage3TA.of_hwA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Rj : Set U64 → JSlotA S} {s : S} {a a' : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st Rj) s a σ m)
    {hw : HwRootA} (har : AR a' hw) (hR : ∀ Pt, Rj Pt Z H OS s σ m → Rj Pt { Z with hw := hw } H OS s σ m) :
    JStage3TA st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st Rj) s a' σ m := by
  have w : WritesIn st s s (fun _ => False) := WritesIn.refl s _
  have hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, False → VsR (L.ksb s) Pt b := fun _ _ _ _ _ h => h.elim
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ := J.j7
  exact J.of_vsWrite (hw := hw) (a' := a') w hP (fun _ h => h.elim) (VsSpecA.refl' σ) (fun _ _ _ h => h) (JAtZAX.of_hwA J.j har) J.ent J.vsOk J.bufVs J.sq
    J.poolOff J.unmPt.hwA (J.j5_vsWriteA w hP hw σ) ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, hR Pt R⟩


/-- The VSpace objects of the unmapped caps stay unmapped. -/
theorem UnmPtSpecA.zeroViewA {Z : XSetsA} {m : Fl4SpecA64.McState} {OS : Set U64} {s : S} {σ σ' : Fl4SpecA64.State Unit}
    {x : U64} (h : UnmPtSpecA st Z m OS s σ) (hx : Aligned x) (k : OSKeep st OS s (L.wr s x 0#u64))
    (al : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → Aligned (peAF p i)) (HC : ClrViewA σ σ') :
    UnmPtSpecA st Z m OS (L.wr s x 0#u64) σ' := by
  have dead : ∀ w, Aligned w → dBitA (L.mem s w) 0 = false → dBitA (L.mem (L.wr s x 0#u64) w) 0 = false := by
    intro w hw h0
    rw [L.mem_wr _ _ _ _ hx hw]
    split
    · exact dBitA_zeroA
    · exact h0
  have tab : ∀ ty p, SchedPageA st Z OS s p → UnmTabA (L := L) st Z m s σ ty p →
      UnmTabA (L := L) st Z m (L.wr s x 0#u64) σ' ty p := by
    intro ty p hp U
    obtain ⟨t, e, ety, inv⟩ := U.spec
    obtain ⟨t', e', ty', en⟩ := HC.pt e
    refine ⟨fun i hi => dead _ (al p hp i hi) (U.inv i hi), ⟨t', e', ty'.trans ety, fun i hi => ?_⟩,
      ⟨fun i hi h => U.off.mem i hi
        (footA_schedA (Z := Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
          (L.ksb_wr _ _ _) (L.cpu_wr _ _ _)
          (FootA.monoA (Z := { Z with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)), U.off.obj⟩⟩
    rcases en i.bv with q | q
    · rw [q]; exact inv i hi
    · exact q
  exact
    { pt := fun u hu p asid va hc => by
        rw [k.capA hu] at hc
        exact tab _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inl ⟨_, _, _, hc⟩⟩))))))) (h.pt u hu p asid va hc)
      vs := fun u hu p asid hc => by
        rw [k.capA hu] at hc
        exact tab _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inr (Or.inl ⟨_, _, hc⟩)⟩))))))) (h.vs u hu p asid hc)
      s2 := fun u hu p asid va hc => by
        rw [k.capA hu] at hc
        have U := h.s2 u hu p asid va hc
        obtain ⟨es, e, inv⟩ := U.spec
        obtain ⟨es', e', en⟩ := HC.s2 e
        refine ⟨fun i hi => ?_, es', e', fun i => ?_⟩
        · by_cases h5 : i.val < 512
          · have hp : SchedPageA st Z OS s p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, hc⟩))⟩))))))
            exact dead _ (al p hp i h5) (U.inv i hi)
          · obtain ⟨j, hj, ej⟩ := peAF_hiA p i (by omega) hi
            have hp : SchedPageA st Z OS s (wa p 4096#u64) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, _, _, hc, rfl⟩)))⟩))))))
            have := U.inv i hi
            rw [ej] at this ⊢
            exact dead _ (al _ hp j hj) this
        · rcases en i with q | q
          · rw [q]; exact inv i
          · exact q
      hv := fun u hu p asid hc => by
        rw [k.capA hu] at hc
        have U := h.hv u hu p asid hc
        obtain ⟨l, e, inv⟩ := U.spec
        obtain ⟨l', e', en⟩ := HC.hv e
        have hp : SchedPageA st Z OS s (wa p 4096#u64) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, _, hc, rfl⟩)))⟩))))))
        refine ⟨fun i hi => dead _ (al _ hp i hi) (U.inv i hi), l', e', fun i => ?_⟩
        rcases en i with q | q
        · rw [q]; exact inv i
        · exact q }


set_option maxHeartbeats 1000000 in
/-- **The loop record across a table-word zero** (module docstring). -/
theorem delVs_zeroKeepHwA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ipa : U64} {hw' : HwRootA} {s : S} {a a' : A}
    {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
    (D : DStateA st Z.th OS s σ Z.G) (hPA : ParentAdjA st Z.G.chains Z.G.par s) (hZT : ZombieTcbNoVcpuA st OS s)
    {p i : U64} (hp : SchedPageA st Z OS s p) (hi : i.val < 512)
    (hNA : ¬ AsW (L.ksb s) (peAF p i)) (hbf : ¬ BufW Bf (peAF p i))
    (jx : JAtZAX (L := L) AR { Z with hw := hw' } (L.wr s (peAF p i) 0#u64) a' σ' m) (HS : VsSpecA σ σ') (HC : ClrViewA σ σ')
    (hdr : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad →
      L.mem (L.wr s (peAF p i) 0#u64) (wa q 4088#u64) = L.mem s (wa q 4088#u64))
    (R' : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st ar ipa Pt Z H OS s σ m →
      J7R2A st ar ipa Pt Z H OS (L.wr s (peAF p i) 0#u64) σ' m) :
    DStateA st Z.th OS (L.wr s (peAF p i) 0#u64) σ' Z.G ∧
    JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa))
      (L.wr s (peAF p i) 0#u64) a' σ' m ∧
    ParentAdjA st Z.G.chains Z.G.par (L.wr s (peAF p i) 0#u64) ∧
    ZombieTcbNoVcpuA st OS (L.wr s (peAF p i) 0#u64) ∧ OSKeep st OS s (L.wr s (peAF p i) 0#u64) ∧
    (∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st ar ipa Pt Z H OS s σ m → Rj' Pt { Z with hw := hw' } H OS (L.wr s (peAF p i) 0#u64) σ' m) →
      J7LA st Rj' { Z with hw := hw' } H OS (L.wr s (peAF p i) 0#u64) σ' m) := by
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ := J.j7
  have vsr : VsR (L.ksb s) Pt (peAF p i) := vsW_pageA link hp hi
  have hal : Aligned (peAF p i) := vr.al _ vsr
  have kb : L.ksb (L.wr s (peAF p i) 0#u64) = L.ksb s := L.ksb_wr _ _ _
  have w : WritesIn st s (L.wr s (peAF p i) 0#u64) (PtW Pt) := by
    refine (writesIn_wr hal).mono fun x hx => ?_
    subst hx
    refine ⟨p, link p hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩
    all_goals rw [wm8_valA hi]; omega
  have w1 : WritesIn st s (L.wr s (peAF p i) 0#u64) (fun x => x = peAF p i) := writesIn_wr hal
  have hP : ∀ Pt' Ub' : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub' (L.ksb s) Pt' →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt') → ∀ b, b = peAF p i → VsR (L.ksb s) Pt' b :=
    fun Pt' _ _ link' b hb => hb ▸ vsW_pageA link' hp hi
  have om : peAF p i ∈ H.omega ∧ peAF p i ∉ H.frame := ⟨vr.om _ vsr, vr.sg _ vsr⟩
  -- A64 P1's invariants
  have osk := OSKeep.of_in J.ent.os w fun x hx b _ h1 h2 hF => vr.os b (Or.inl hF) ⟨x, hx, h1, h2⟩
  have hB := (blk_capw_wr (v := 0#u64) (BXI.blk J.ent.bxi) hal (Or.inr om)).bxi
  have vsZ : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s (L.wr s (peAF p i) 0#u64) :=
    VsZ.wr0 (fun b hb => J.vsOk.al b hb) hal
  have vsT := utVsZero_keepA J.ent.vs kb vsZ
  have vsOk' := utVsOk_zeroA J.ent.vs kb vsZ J.vsOk
  have ent : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv (L.wr s (peAF p i) 0#u64) :=
    ⟨J.ent.heap, hB, J.ent.os, J.ent.user.ksb kb, vsT.1, by rw [kb]; exact J.ent.ksw⟩
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H (L.wr s (peAF p i) 0#u64) Z.Q Z.R :=
    inv_of_capw J.sq w1 (fun b hb => Or.inl (Or.inl (by rw [hb]; exact om.1)))
  have ht := tab_of_w vr w1 (fun b hb => hb ▸ hNA)
  have poolOff : PoolOff st H Z.Cs OS (L.wr s (peAF p i) 0#u64) := PoolOff.ofTab kb ht J.poolOff
  -- the unmapped objects, J5, J7
  have al : ∀ q, SchedPageA st Z OS s q → ∀ j : U64, j.val < 512 → Aligned (peAF q j) :=
    fun q hq j hj => vr.al _ (vsW_pageA link hq hj)
  have unm : UnmPtSpecA st { Z with hw := hw' } m OS (L.wr s (peAF p i) 0#u64) σ' := (J.unmPt.zeroViewA hal osk al HC).hwA (hw := hw')
  have j5 := J.j5_vsWriteA w1 hP hw' σ'
  have capE : ∀ u ∈ OS, capA st (L.wr s (peAF p i) 0#u64) u = capA st s u := fun u hu => osk.capA hu
  have mk : ∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st ar ipa Pt Z H OS s σ m → Rj' Pt { Z with hw := hw' } H OS (L.wr s (peAF p i) 0#u64) σ' m) →
      J7LA st Rj' { Z with hw := hw' } H OS (L.wr s (peAF p i) 0#u64) σ' m := by
    intro Rj' h
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb ht osk pn, ?_, ⟨UbFr.ofOSK osk capc.1, FrameOK.ofOSK osk capc.2⟩,
      CapInv.keepO vc osk, CapInv.keepO df osk, HiCap511.keep hicap capE hdr, fun q hq => link q ?_,
      by rw [kb]; exact vcks, FrUb.keepO fu osk, ual, vcu, h Pt Ub vr link R⟩
    · refine ⟨⟨arm.case.slot, arm.case.ts, PoolOff.ofTab kb ht arm.case.po,
        PoolObj.of_tab kb (fun j => Or.inl (by have e := ht j; rwa [kb] at e)) arm.case.pobj⟩,
        KsBridge.ofKsb kb arm.kb, arm.nt, UbPoolT.keep (w1.mono fun x hx h => hNA (hx ▸ h))
          (fun j => vr.al _ (Or.inr (asW_at _ j))) arm.pool, arm.vh⟩
    · unfold SchedPageA at hq ⊢
      refine hq.imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right ?_))))))
      rintro ⟨u, hu, h⟩
      refine ⟨u, hu, ?_⟩
      rw [capE u hu] at h
      exact h
  have j7 := mk (J7R2A st ar ipa) R'
  have J' := J.of_vsWrite (hw := hw') (a' := a') (σ' := σ') w1 hP (fun b hb => hb ▸ hbf) HS (fun p dev pg h => HC.data h) jx ent vsOk' (bufVs_subA J.bufVs kb vsT.2) sq poolOff
    unm j5 j7
  -- the deletion's related states
  have tree := D.tree.keepO osk
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st (L.wr s (peAF p i) 0#u64) y = .Null :=
    fun y hy hn => (capE y hy).trans (D.nul y hy hn)
  have site : DelSiteA st Z.th OS (L.wr s (peAF p i) 0#u64) σ' Z.G.chains :=
    { cov := ⟨fun q r cs hk hw => D.cov.cnode q r cs (HS.back hk (fun _ e => by cases e)) hw,
        fun q x hk => D.cov.tcb q x (HS.back hk (fun _ e => by cases e))⟩
      fr := ⟨fun y hy z hz h1 h2 => by
        rw [capE y hy] at h1; rw [capE z hz] at h2; rw [capE y hy, capE z hz]
        exact D.fr.1 y hy z hz h1 h2,
        fun y hy z hz h1 h2 => by
        rw [capE y hy] at h1; rw [capE z hz] at h2; rw [capE y hy, capE z hz]
        exact D.fr.2 y hy z hz h1 h2⟩
      irq := Fl4ProofsA64.P3.IrqRunA.keepIrq D.irq fun y hy _ => by rw [capE y ((D.lk.members y).1 hy).1]
      zw := fun y hy q zt k hc => by
        rw [capE y (D.sub y hy)] at hc
        exact D.zw y hy q zt k hc }
  have D' : DStateA st Z.th OS (L.wr s (peAF p i) 0#u64) σ' Z.G :=
    DStateA.ofTA (Z := { Z with hw := hw' }) J'.toJEntTA (D.mdbS.keep osk) (ZombiesFinal.recap D.zf fun y hy => Or.inl (capE y hy)) tree D.sub hnul site
  have hZT' : ZombieTcbNoVcpuA st OS (L.wr s (peAF p i) 0#u64) := by
    intro u hu q k hc
    rw [capE u hu] at hc
    have old := hZT u hu q k hc
    have hs : IsSlotA Z.th u := by
      by_contra hn
      rw [D.nul u hu hn] at hc; cases hc
    have htcb : Z.th q = some .tcb := by
      rcases D.zw u hs _ _ _ hc with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (by simp [capability.ZOMBIE_TCB])
    have hT : q ∈ Z.T := (J.j.1.thT q).1 htcb
    have hta := J.sr.core.tcbs q hT
    have hv : (wa q 3664#u64).val = q.val + 3664 := field_val hta (K := 3664#u64) (by simp)
    have hH : q ∈ H.tcbs := by rw [J.tcbs]; exact hT
    obtain ⟨Qb, Rb, qq⟩ := J.ent.bxi.1
    have off := (qq.omega _ om.1).2.1 q hH
    rw [L.mem_wr_ne hal (field_aligned (K := 3664#u64) hta (by simp) (by simp)) (by omega)]
    exact old
  exact ⟨D', J', ParentAdjA.keepOS D.lk osk hPA, hZT', osk, mk⟩

end

end

end Fl4ProofsA64.P3
