/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `checkCapAt`** (the cap-slot test inside `installTcbCap`; first piece of `threadControlCaps` / `threadControlSched`).

`checkCapAt cap slot m` reads the cap at `slot` and runs `m` when `sameObjectAs cap cap'`. At a readable slot both runs read the same cap and keep their states, so the same branch is taken
(`checkCapAt_rr`): the equivalences of `m` are those of the whole. The `installTcbCap` composition (`capDelete_rr`, `checkCapAt_rr`, `capInsert_rrD`) is next. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvCdtList
import Fl4ProofsA64.P4.ConfInvCapInsert
import Fl4ProofsA64.P4.ConfInvRecDel
import Fl4ProofsA64.P4.AcCsLookup
import Fl4ProofsA64.P4.AcFinObj
import Fl4ProofsA64.P4.AcTcbBase
import Fl4ProofsA64.P4.ConfDonate
import Fl4ProofsA64.P4.ConfSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- **`checkCapAt` at a readable slot.** -/
theorem checkCapAt_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {cap : Cap}
    {slot : CslotPtr} (hsl : aag.canRead slot.1) {m : SMonad DetExt Unit}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold checkCapAt at hx hy
  obtain ⟨⟨c1, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨c2, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsl h1 g1
  simp only at hc hs1 ht1
  subst hc hs1 ht1
  unfold NonDet.when at hx1 hy1
  by_cases hsame : sameObjectAs cap c1
  · rw [if_pos hsame] at hx1 hy1
    exact hm x hx1 y hy1
  · rw [if_neg hsame] at hx1 hy1
    obtain rfl := pure_mem hx1
    obtain rfl := pure_mem hy1
    exact ⟨hI, hA⟩

/-- **`installTcbCap` of one slot** (l4v `install_tcb_cap_reads_respects`): `capDelete` of the TCB's slot, then, for a non-null new cap, the two `checkCapAt` tests and `capInsert`.
`hCP` [P]: the CDT parents of the source slot and of the TCB's slot stay in their labels through the deletion (`CdtLab` is kept by `capDelete`; `emptySlot_cdtLab` is its one-slot form). -/
theorem installTcbCap_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {target : ObjRef} {slot : CslotPtr} {n : Nat}
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (R : RdR aag l K (.cTEDeleteCall (target, tcbCnodeIndex n) true) s t) {newCap : Cap} {srcSlot : CslotPtr}
    (hsrc : aag.canRead srcSlot.1) (hslot : aag.canRead slot.1) (htgt : aag.canRead target) (hlab : aag.objAbs srcSlot.1 = aag.objAbs target)
    (hCPs : ∀ s', (Except.ok (), s') ∈ ((capDelete (target, tcbCnodeIndex n)).run s).1 →
      CdtParentSame aag s' srcSlot ∧ CdtParentSame aag s' (target, tcbCnodeIndex n))
    (hCPt : ∀ t', (Except.ok (), t') ∈ ((capDelete (target, tcbCnodeIndex n)).run t).1 →
      CdtParentSame aag t' srcSlot ∧ CdtParentSame aag t' (target, tcbCnodeIndex n))
    {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((installTcbCap target slot n (some (newCap, srcSlot)) : PMonad DetExt Unit).run s).1)
    (hy : y ∈ ((installTcbCap target slot n (some (newCap, srcSlot)) : PMonad DetExt Unit).run t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold installTcbCap at hx hy
  rcases bindE_mem hx with ⟨u, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
  · rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · obtain ⟨-, hI1, hA1⟩ := capDelete_rr ctx R h1 g1
      obtain ⟨hps, hpd⟩ := hCPs s1 h1
      obtain ⟨hpts, hptd⟩ := hCPt t1 g1
      unfold NonDetE.unlessE at hx1 hy1
      by_cases hn : newCap = .nullCap
      · rw [if_pos hn] at hx1 hy1
        have ex := returnOkE_mem hx1
        have ey := returnOkE_mem hy1
        subst ex ey
        exact ⟨rfl, hI1, hA1⟩
      · rw [if_neg hn] at hx1 hy1
        obtain ⟨a, sa, ha, ex⟩ := liftE_mem hx1
        obtain ⟨b, tb, hb, ey⟩ := liftE_mem hy1
        subst ex ey
        refine ⟨rfl, ?_⟩
        refine checkCapAt_rr aag l hI1 hA1 hsrc (fun x' hx' y' hy' => ?_) ha hb
        exact checkCapAt_rr aag l hI1 hA1 hslot (fun x'' hx'' y'' hy'' =>
          capInsert_rrD aag l hI1 hA1 hsrc htgt hlab hps hpd hpts hptd hx'' hy'') hx' hy'
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
  · rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
    · exact ⟨rfl, (capDelete_rr ctx R h1 g1).2⟩

/-- The buffer-frame step of `installTcbFrameCap` after the `threadSet`. -/
def frameStep (target : ObjRef) (slot : CslotPtr) (frame : Option (Cap × CslotPtr)) : SMonad DetExt Unit :=
  match frame with
  | none => return ()
  | some (newCap, srcSlot) =>
      checkCapAt newCap srcSlot
        <| checkCapAt (.threadCap target) slot
        <| capInsert newCap srcSlot (target, tcbCnodeIndex 2)

theorem liftE_noerr {α : Type} {m : SMonad DetExt α} {σ s' : State DetExt} {e : Unit} (h : (Except.error e, s') ∈ ((NonDetE.liftE m : PMonad DetExt α).run σ).1) : False := by
  obtain ⟨a, s'', hm, hy⟩ := liftE_mem (show _ ∈ ((NonDetE.liftE m : PMonad DetExt α) σ).1 from h)
  cases hy

/-- **`installTcbFrameCap` with a buffer** (l4v `install_tcb_frame_cap_reads_respects`): `capDelete` of slot 2, the `threadSet` of the buffer pointer, the optional frame-cap installation (`frameStep`) and, when the target is the current thread, `rescheduleRequired`
(`hNSs`/`hNSt` [S]: `NoSwitch` after the frame step; C5 removes it). `hCPs`/`hCPt` [P] as in `installTcbCap_rr`, for the source slot and the TCB's slot 2. -/
theorem installTcbFrameCap_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {target : ObjRef} {slot : CslotPtr}
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (R : RdR aag l K (.cTEDeleteCall (target, tcbCnodeIndex 2) true) s t) {ptr : VSpaceRef} {frame : Option (Cap × CslotPtr)}
    (hsrc : ∀ nc sr, frame = some (nc, sr) → aag.canRead sr.1) (hslot : aag.canRead slot.1) (htgt : aag.canRead target)
    (hlab : ∀ nc sr, frame = some (nc, sr) → aag.objAbs sr.1 = aag.objAbs target)
    (hCPs : ∀ s', (Except.ok (), s') ∈ ((capDelete (target, tcbCnodeIndex 2)).run s).1 →
      ∀ nc sr, frame = some (nc, sr) → CdtParentSame aag s' sr ∧ CdtParentSame aag s' (target, tcbCnodeIndex 2))
    (hCPt : ∀ t', (Except.ok (), t') ∈ ((capDelete (target, tcbCnodeIndex 2)).run t).1 →
      ∀ nc sr, frame = some (nc, sr) → CdtParentSame aag t' sr ∧ CdtParentSame aag t' (target, tcbCnodeIndex 2))
    (hNSs : ∀ s1 s2 s3, (Except.ok (), s1) ∈ ((capDelete (target, tcbCnodeIndex 2)).run s).1 →
      ((), s2) ∈ ((threadSet (fun t => { t with tcbIpcBuffer := ptr }) target : SMonad DetExt Unit) s1).1 →
      ((), s3) ∈ ((frameStep target slot frame : SMonad DetExt Unit) s2).1 → NoSwitch s3)
    (hNSt : ∀ s1 s2 s3, (Except.ok (), s1) ∈ ((capDelete (target, tcbCnodeIndex 2)).run t).1 →
      ((), s2) ∈ ((threadSet (fun t => { t with tcbIpcBuffer := ptr }) target : SMonad DetExt Unit) s1).1 →
      ((), s3) ∈ ((frameStep target slot frame : SMonad DetExt Unit) s2).1 → NoSwitch s3)
    {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((installTcbFrameCap target slot (some (ptr, frame)) : PMonad DetExt Unit).run s).1)
    (hy : y ∈ ((installTcbFrameCap target slot (some (ptr, frame)) : PMonad DetExt Unit).run t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold installTcbFrameCap at hx hy
  rcases bindE_mem hx with ⟨u, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
  · rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · obtain ⟨-, hI1, hA1⟩ := capDelete_rr ctx R h1 g1
      rcases bindE_mem hx1 with ⟨u2, s2, h2, hx2⟩ | ⟨e, s2, h2, rfl⟩
      · rcases bindE_mem hy1 with ⟨u2', t2, g2, hy2⟩ | ⟨e', t2, g2, rfl⟩
        · have ha2 := liftE_okD h2
          have hb2 := liftE_okD g2
          obtain ⟨xs, hks, exs⟩ := threadSet_memT ha2
          obtain ⟨xt, hkt, eyt⟩ := threadSet_memT hb2
          have es2 : s2 = updK s1 target (.tcb { xs with tcbIpcBuffer := ptr }) := (Prod.mk.inj exs).2
          have hkh : s1.kheap target = t1.kheap target := kheap_eq_of_obs hI1 hA1 (Or.inl htgt)
          have hxx : xs = xt := by
            rw [hks, hkt] at hkh
            exact KernelObject.tcb.inj (Option.some.inj hkh)
          subst hxx
          have et2 : t2 = updK t1 target (.tcb { xs with tcbIpcBuffer := ptr }) := (Prod.mk.inj eyt).2
          have hI2 : ReadsEquiv aag s2 t2 := by rw [es2, et2]; exact hI1.write_same target (NonArch.tcb _)
          have hA2 : AffectsEquiv aag l s2 t2 := by rw [es2, et2]; exact hA1.write_same target (NonArch.tcb _)
          rcases bindE_mem hx2 with ⟨u3, s3, h3, hx3⟩ | ⟨e, s3, h3, rfl⟩
          · rcases bindE_mem hy2 with ⟨u3', t3, g3, hy3⟩ | ⟨e', t3, g3, rfl⟩
            · have ha3 : (u3, s3) ∈ ((frameStep target slot frame : SMonad DetExt Unit) s2).1 := liftE_okD h3
              have hb3 : (u3', t3) ∈ ((frameStep target slot frame : SMonad DetExt Unit) t2).1 := liftE_okD g3
              have hF : ReadsEquiv aag s3 t3 ∧ AffectsEquiv aag l s3 t3 := by
                cases frame with
                | none =>
                  have e1 : (u3, s3) = ((), s2) := pure_mem ha3
                  have e2 : (u3', t3) = ((), t2) := pure_mem hb3
                  rw [(Prod.mk.inj e1).2, (Prod.mk.inj e2).2]
                  exact ⟨hI2, hA2⟩
                | some p =>
                  obtain ⟨nc, sr⟩ := p
                  have hps : CdtParentSame aag s2 sr := (hCPs s1 h1 nc sr rfl).1.of_cdt (by rw [es2]; rfl)
                  have hpd : CdtParentSame aag s2 (target, tcbCnodeIndex 2) := (hCPs s1 h1 nc sr rfl).2.of_cdt (by rw [es2]; rfl)
                  have hpts : CdtParentSame aag t2 sr := (hCPt t1 g1 nc sr rfl).1.of_cdt (by rw [et2]; rfl)
                  have hptd : CdtParentSame aag t2 (target, tcbCnodeIndex 2) := (hCPt t1 g1 nc sr rfl).2.of_cdt (by rw [et2]; rfl)
                  exact checkCapAt_rr aag l hI2 hA2 (hsrc nc sr rfl) (fun x' hx' y' hy' =>
                    checkCapAt_rr aag l hI2 hA2 hslot (fun x'' hx'' y'' hy'' =>
                      capInsert_rrD aag l hI2 hA2 (hsrc nc sr rfl) htgt (hlab nc sr rfl) hps hpd hpts hptd hx'' hy'') hx' hy') ha3 hb3
              rcases bindE_mem hx3 with ⟨c4, s4, h4, hx4⟩ | ⟨e, s4, h4, rfl⟩
              · rcases bindE_mem hy3 with ⟨c4', t4, g4, hy4⟩ | ⟨e', t4, g4, rfl⟩
                · have ha4 : (c4, s4) ∈ ((NonDet.gets fun s : State DetExt => s.curThread) s3).1 := liftE_okD h4
                  have hb4 : (c4', t4) ∈ ((NonDet.gets fun s : State DetExt => s.curThread) t3).1 := liftE_okD g4
                  obtain ⟨hc4, hs4⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp ha4)
                  obtain ⟨hc4', ht4⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hb4)
                  have hcur : c4 = c4' := by rw [hc4, hc4']; exact hF.1.curThread
                  subst hcur
                  obtain ⟨a, s', ha, ex⟩ := liftE_mem hx4
                  obtain ⟨b, t', hb, ey⟩ := liftE_mem hy4
                  subst ex ey
                  rw [hs4] at ha
                  rw [ht4] at hb
                  unfold NonDet.when at ha hb
                  by_cases hc : target = c4
                  · rw [if_pos hc] at ha hb
                    have hns := hNSs s1 s2 s3 h1 ha2 ha3
                    have hnt := hNSt t1 t2 t3 g1 hb2 hb3
                    rw [rescheduleRequired_eq hns] at ha
                    rw [rescheduleRequired_eq hnt] at hb
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp ha)
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hb)
                    exact ⟨rfl, hF.1.schedUpd_same _, hF.2.schedUpd_any _ _⟩
                  · rw [if_neg hc] at ha hb
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_mem ha)
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_mem hb)
                    exact ⟨rfl, hF.1, hF.2⟩
                · exact (liftE_noerr g4).elim
              · exact (liftE_noerr h4).elim
            · exact (liftE_noerr g3).elim
          · exact (liftE_noerr h3).elim
        · exact (liftE_noerr g2).elim
      · exact (liftE_noerr h2).elim
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
  · rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
    · exact ⟨rfl, (capDelete_rr ctx R h1 g1).2⟩

end

end Fl4ProofsA64.P4
