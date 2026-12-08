/-
P4 (DESIGN.md §9), confidentiality **C9 top-level witness of a C8 arm** (`ConfWitTopC8`): `callKernel (.syscallEvent .sysNBSend)` whose invocation is `performPageGetAddress`
(`archPerformInvocation`, the `pageGetAddr` arm of `handleInvocation_rr8`), through `handleInvocation_rr8_arch`.

The family `pT D o` is the live family of `ConfWitTopLive` with the CNode `4` holding a **frame cap** in `[false]` (no endpoint) and the thread's message-info register set to
`ARMPageGetAddress` (`mP`; `TmM`'s `m`).
-/
import Fl4ProofsA64.P4.ConfWitTopLive
import Fl4ProofsA64.P4.ConfDecRelArch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The frame object of the cap: unmapped small page. -/
def fa : ObjRef := 8192
def capP : Cap := .archObjectCap (.frameCap fa ∅ .armSmallPage false none)
def csP : CnodeContents := fun l => if l = [false] then some capP else if l = [true] then some .nullCap else none
/-- `ARMPageGetAddress`, no message words. -/
def mP : Word := messageInfoToData ⟨0, 0, 0, (InvocationLabel.archInvocationLabel .armPageGetAddress).fromEnum⟩

theorem csP_wf : wellFormedCnodeN 1 csP := by
  ext l
  show csP l ≠ none ↔ l.length = 1
  unfold csP
  match l with
  | [] => simp
  | [false] => simp
  | [true] => simp
  | _ :: _ :: _ => simp

def uP (D : Word64) : State DetExt :=
  { u0 D with
    kheap := fun p => if p = 1 then some (.tcb (tLc cU mP)) else if p = 2 then some (.endpoint .idleEP)
      else if p = 4 then some (.cnode 1 csP) else if p = 7 then some (.schedContext scT 0) else none }

/-- The live witness state: the common state with the hidden notification `3`, the clock `updateTimeStamp` reads. -/
def pT (D : Word64) (o : Notification) : State DetExt := tmF (updK (uP D) 3 (.notification o))

theorem pT_k (D : Word64) (o : Notification) : (pT D o).kheap 1 = some (.tcb (tLc cU mP)) ∧ (pT D o).kheap 2 = some (.endpoint .idleEP) ∧
    (pT D o).kheap 4 = some (.cnode 1 csP) ∧ (pT D o).kheap 7 = some (.schedContext scT 0) := by simp [pT, tmF, uP, u0, updK_kheap]

theorem pT_TmS (D : Word64) (hD : D ≠ 0) (o : Notification) : TmM cU (pT D o) mP := ⟨(pT_k D o).2.2.2, (pT_k D o).1, rfl, rfl, rfl, rfl, hD, rfl, rfl⟩

theorem pT_pair (D : Word64) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (pT D o) (pT D o') ∧ AffectsEquiv wAagS ExL.lo (pT D o) (pT D o') ∧ pT D o ≠ pT D o' :=
  ⟨((ReadsEquiv.refl wAagS (uP D)).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF,
    ((AffectsEquiv.refl wAagS ExL.lo (uP D)).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF,
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [pT, tmF, uP, u0, updK_kheap] at this
      exact this)⟩

/-! ### The five objects, the caps, `PasRefined` -/

abbrev LoP (x : ObjRef) : Prop := x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ (fa.toNat ≤ x.toNat ∧ x.toNat < fa.toNat + 4096)

theorem lo_P {p : ObjRef} (hp : LoP p) : wAagS.objAbs p = ExL.lo := if_neg (by
  rcases hp with rfl | rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · decide
  · rintro (rfl | rfl | rfl | rfl) <;> exact absurd h (by decide +kernel))

theorem pT_obj {D : Word64} {o : Notification} {p : ObjRef} {ko : KernelObject} (hk : (pT D o).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tLc cU mP)) ∨ (p = 2 ∧ ko = .endpoint .idleEP) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csP) ∨
      (p = 7 ∧ ko = .schedContext scT 0) := by
  simp only [pT, tmF, uP, u0, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all

def tP (st : ThreadState) : Tcb := { tLc cU mP with tcbState := st }

/-- The live heap with the thread `1` in state `st` (`running` before the call, `restart` inside it). -/
def pR (D : Word64) (o : Notification) (st : ThreadState) : State DetExt := updK (pT D o) 1 (.tcb (tP st))

theorem pR_run (D : Word64) (o : Notification) : pR D o .running = pT D o := updK_same (pT_k D o).1

theorem pR_obj {D : Word64} {o : Notification} {st : ThreadState} {p : ObjRef} {ko : KernelObject} (hk : (pR D o st).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tP st)) ∨ (p = 2 ∧ ko = .endpoint .idleEP) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csP) ∨
      (p = 7 ∧ ko = .schedContext scT 0) := by
  by_cases hp : p = 1
  · subst hp
    simp [pR, updK_kheap] at hk
    exact Or.inl ⟨rfl, hk.symm⟩
  · have e : (pR D o st).kheap p = (pT D o).kheap p := by simp only [pR, updK_kheap]; exact Function.update_of_ne hp _ _
    rw [e] at hk
    rcases pT_obj hk with ⟨h, -⟩ | h | h | h | h
    · exact absurd h hp
    all_goals tauto

theorem pR_tcb {D : Word64} {o : Notification} {st : ThreadState} {p : ObjRef} {x : Tcb} (hk : (pR D o st).kheap p = some (.tcb x)) : p = 1 ∧ x = tP st := by
  rcases pR_obj hk with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨rfl, KernelObject.tcb.inj e⟩
  all_goals cases e

theorem pR_caps {D : Word64} {o : Notification} {st : ThreadState} {sl : CslotPtr} {c : Cap} (h : capsOfState (pR D o st) sl = some c) :
    (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capP) := by
  unfold capsOfState at h
  rcases hk : (pR D o st).kheap sl.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases pR_obj hk with ⟨e1, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e1, rfl⟩ | ⟨-, rfl⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [tP, tLc, tLo, tcbF, defaultTcb, ExtTcb.default]
    · simp [capOf] at h
    · simp [capOf] at h
    · simp only [capOf, csP] at h
      split_ifs at h <;> simp_all [capP]
    · simp [capOf] at h

theorem pR_objs {D : Word64} {o : Notification} {st : ThreadState} (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (pR D o st) x a y) : LoP x ∧ LoP y := by
  have tc : ∀ t (z : Tcb), tcbOf (pR D o st) t = some z → t = 1 ∧ z = tP st := fun t z hz => pR_tcb (kheap_of_tcbOf hz)
  have na : ∀ {p : ObjRef} {ko : KernelObject}, (pR D o st).kheap p = some ko → (∀ z, ko ≠ .archObj z) ∧ (∀ z, ko ≠ .reply z) := fun hk => by
    rcases pR_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have cdn : ∀ sl sl', (pR D o st).cdt sl' ≠ some sl := fun sl sl' hc => by
    have e : (pR D o st).cdt sl' = none := rfl
    rw [e] at hc; cases hc
  rcases h with ⟨ptr, cap, oref, a, h1, h2, -⟩ | ⟨ptr, cap, oref, h1, h2⟩ | ⟨oref, oref', sx, a, h1, h2⟩ | ⟨oref, oref', a, ⟨z, hz, hb⟩, -⟩ | ⟨sl, sl', hc⟩ |
    ⟨sl, sl', hc⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩ | ⟨t, sc, ⟨z, hz, hs⟩⟩ |
    ⟨n, sc, ⟨z, hk, hs⟩⟩ | ⟨ptr, r, t, a, ⟨r', hc, -⟩⟩ | ⟨sc, r, ⟨z, n, hk, hr⟩⟩ | ⟨r, t, ⟨z, hk, -⟩⟩ | ⟨p, p', a, ⟨sh, ko, -, hk, he⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩
  · obtain ⟨hp, hc⟩ := pR_caps h1
    rcases hc with rfl | rfl | rfl
    · simp [objRefsAc, objRefs] at h2
    · simp [objRefsAc, objRefs, cU] at h2
      subst h2
      exact ⟨by rcases hp with e | e <;> simp [LoP, e], by simp [LoP]⟩
    · have h3 : fa.toNat ≤ y.toNat ∧ y.toNat < fa.toNat + 4096 := by simpa [objRefsAc, archObjRefsAc, ptrRange, capP, pageBitsForSize, pageBits] using h2
      exact ⟨by rcases hp with e | e <;> simp [LoP, e], Or.inr (Or.inr (Or.inr (Or.inr h3)))⟩
  · obtain ⟨-, hc⟩ := pR_caps h1
    rcases hc with rfl | rfl | rfl <;> simp [untypedRange, cU, capP] at h2
  · unfold tcbStates at h1
    rcases hq : tcbOf (pR D o st) x with _ | z
    · simp [hq] at h1
    · obtain ⟨-, rfl⟩ := tc _ _ hq
      obtain rfl : (tP st).tcbState = sx := by simpa [hq] using h1
      rcases hst with rfl | rfl <;> simp [tcbStToAuth, tP, tLc, tLo, tcbF, defaultTcb] at h2
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tP, tLc, tLo, tcbF, defaultTcb] at hb
  · exact absurd hc (cdn _ _)
  · exact absurd hc (cdn _ _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tP, tLc, tLo, tcbF, defaultTcb, defaultArchTcb] at hv
  · exact absurd rfl ((na hk).1 _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tP, tLc, tLo, tcbF, defaultTcb, ExtTcb.default] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ <;> cases e
    simp [scT] at hs; exact ⟨by simp [LoP], by simp [LoP, ← hs]⟩
  · obtain ⟨rfl, rfl⟩ := tc _ _ hz
    simp [tP, tLc, tLo, tcbF, defaultTcb] at hs; exact ⟨by simp [LoP, ← hs], by simp [LoP]⟩
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rw [ho] at hs; cases hs
  · obtain ⟨-, hc'⟩ := pR_caps hc
    rcases hc' with e | e | e <;> simp [cU, capP] at e
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hr
  · exact absurd rfl ((na hk).2 _)
  · rcases pR_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [VsEdge, PoolEnt, PteIn] at he
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hs

theorem pR_refined (D : Word64) (o : Notification) (st : ThreadState) (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) : PasRefined wAagS (pR D o st) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_obj (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = wAagS.irqAbs i; simp [wAagS, wAag]; decide
  domMap p t hk := by
    obtain ⟨rfl, rfl⟩ := pR_tcb (D := D) (o := o) (st := st) hk
    rw [lo_obj (Or.inl rfl)]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  objs x a y h := by
    obtain ⟨hx, hy⟩ := pR_objs hst ho h
    rw [lo_P hx, lo_P hy]
    show (ExL.lo, a, ExL.lo) ∈ gD
    rfl
  asids l a l' h := by
    rcases h with ⟨ptr, a, asid, h1, h2⟩ | ⟨asid, pp, h1, -⟩ | ⟨asid, pp, root, h1, -⟩
    · rcases (pR_caps h1).2 with e | e | e <;> simp [cU, capP] at e <;> (subst e; simp [acapAsid] at h2)
    all_goals cases h1
  irqs l a l' h := by
    rcases h with ⟨ptr, cap, irq, h1, h2⟩
    rcases (pR_caps h1).2 with rfl | rfl | rfl <;> simp [capIrqsControlled, cU, capP] at h2
  replyCapLabel sl r rr h := by rcases (pR_caps h).2 with e | e | e <;> simp [cU, capP] at e
  recvReplyLabel t x ep r pl hk hs := by
    obtain ⟨-, rfl⟩ := pR_tcb (D := D) (o := o) (st := st) hk
    rcases hst with rfl | rfl <;> cases hs
  replyGrantLabel sl r rr h _ := by rcases (pR_caps h).2 with e | e | e <;> simp [cU, capP] at e


end

end Fl4ProofsA64.P4
