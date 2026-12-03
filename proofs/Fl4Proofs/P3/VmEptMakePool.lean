import Fl4Proofs.P3.JAtZBMakePool
import Fl4Proofs.P3.EptCore
import Fl4Proofs.P3.EptStep2
import Fl4Proofs.P3.EptFinRoot
import Fl4Proofs.P3.EptDelRoot
import Fl4Proofs.P3.XTopJointMakePool
import Fl4Proofs.P3.VsMakePool
import Fl4Proofs.P3.RetFoot

/-!
Guest ASID and EPT naming facts for the installation of a fresh empty
native pool after the matched MakePool detype.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Vs Notif Sched

noncomputable section

private theorem freshPoolNotNamed {P : Set U64} {m : U64 → U64} {kb : U64}
    {σ : Fl4Spec.State Unit} (R : VsRel P m kb σ) {pool : Fl4Spec.ObjRef}
    (hFresh : σ.kheap pool = none) (hi : Fl4Spec.AsidHighIndex) :
    σ.archState.x64AsidTable hi ≠ some pool := by
  have hlt : hi.toNat < 2048 := hi.isLt
  let i : U64 := ⟨BitVec.ofNat 64 hi.toNat⟩
  have hval : i.val = hi.toNat := by
    change (BitVec.ofNat 64 hi.toNat).toNat = hi.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcast : (Fl4Spec.ucast 11 i.bv : BitVec 11) = hi := by
    apply BitVec.eq_of_toNat_eq
    simp only [Fl4Spec.ucast, BitVec.toNat_setWidth]
    change i.val % (2 ^ 11) = hi.toNat
    rw [hval, Nat.mod_eq_of_lt (by omega)]
  intro hEntry
  rw [← hcast, R.table i (by omega)] at hEntry
  have hNonzero : m (atA kb i) ≠ 0#u64 := fun h => by
    rw [h, optRef_zero] at hEntry
    cases hEntry
  obtain ⟨f, hPool, -⟩ := R.pool _ (R.tmem i (by omega) hNonzero)
  rw [optRef_some hNonzero] at hEntry
  rw [Option.some.inj hEntry, hFresh] at hPool
  cases hPool

/-- The pair of VM facts needed after MakePool's fresh pool insertion.
Every populated entry is kept at the same ASID. The newly named pool is
empty, and its object address could not be named before allocation. -/
theorem EptNamed.frameEmptyNativePool
    {th : TypedHeap} {m m' : U64 → U64} {σ σ' : Fl4Spec.State Unit}
    (N : EptNamed th m σ) {P : Set U64} {kb : U64} (R : VsRel P m kb σ)
    {pool : Fl4Spec.ObjRef} {slot : Fl4Spec.AsidHighIndex} (hFresh : σ.kheap pool = none)
    (hTable : σ'.archState.x64AsidTable = Function.update σ.archState.x64AsidTable slot (some pool))
    (hEmpty : σ'.kheap pool = some (.archObj (.asidPool fun _ => none)))
    (hArch : ∀ o ao, o ≠ pool → σ'.kheap o = some (.archObj ao) → σ.kheap o = some (.archObj ao))
    (hCaps : ∀ y, IsSlot th y → ∀ p l mm a v, capV m y = .Ept p l mm a v ↔ capV m' y = .Ept p l mm a v) :
    (∀ e, GuestEntry σ' e → GuestEntry σ e) ∧ EptNamed th m' σ' := by
  have hOld (hi : Fl4Spec.AsidHighIndex) := freshPoolNotNamed R hFresh hi
  have hAt : σ'.archState.x64AsidTable slot = some pool := by rw [hTable, Function.update_self]
  have hNeTab : ∀ hi, hi ≠ slot → σ'.archState.x64AsidTable hi = σ.archState.x64AsidTable hi := by
    intro hi h
    rw [hTable, Function.update_of_ne h]
  have hBack : ∀ hi lo e, PoolAt σ' hi lo e → PoolAt σ hi lo e := by
    rintro hi lo e ⟨p, f, htab, hk, he⟩
    by_cases hs : hi = slot
    · subst hi
      rw [hAt] at htab
      have hp : p = pool := (Option.some.inj htab).symm
      subst p
      rw [hEmpty] at hk
      injection hk with hk
      injection hk with hk
      injection hk with hk
      subst f
      cases he
    · rw [hNeTab hi hs] at htab
      have hn : p ≠ pool := fun e => hOld hi (e ▸ htab)
      exact ⟨p, f, htab, hArch p (.asidPool f) hn hk, he⟩
  have hInj : PoolInj σ' := by
    refine ⟨?_, fun hi lo hi' lo' e e' h h' ht ht' he => N.inj.root hi lo hi' lo' e e'
      (hBack hi lo e h) (hBack hi' lo' e' h') ht ht' he⟩
    intro hi hi' p h h'
    by_cases h1 : hi = slot <;> by_cases h2 : hi' = slot
    · exact h1.trans h2.symm
    · subst hi
      rw [hAt] at h
      have hp : p = pool := (Option.some.inj h).symm
      subst p
      exact (hOld hi' ((hNeTab _ h2).symm.trans h')).elim
    · subst hi'
      rw [hAt] at h'
      have hp : p = pool := (Option.some.inj h').symm
      subst p
      exact (hOld hi ((hNeTab _ h1).symm.trans h)).elim
    · exact N.inj.tab hi hi' p ((hNeTab _ h1).symm.trans h) ((hNeTab _ h2).symm.trans h')
  have hEpt : ∀ o l es, σ'.kheap o = some (.archObj (.ept l es)) → σ.kheap o = some (.archObj (.ept l es)) := by
    intro o l es h
    exact hArch o (.ept l es) (fun e => by rw [e, hEmpty] at h; cases h) h
  have hck : ∀ y p l mm a v, IsSlot th y → capV m y = .Ept p l mm a v → capV m' y = .Ept p l mm a v :=
    fun y p l mm a v hy h => (hCaps y hy p l mm a v).1 h
  have hcb : ∀ y p l mm a v, IsSlot th y → capV m' y = .Ept p l mm a v → ∃ z, IsSlot th z ∧ capV m z = .Ept p l mm a v :=
    fun y p l mm a v hy h => ⟨y, hy, (hCaps y hy p l mm a v).2 h⟩
  refine ⟨?_, N.keep (GPath.mono' (fun hi lo e h _ => Or.inl (hBack hi lo e h))
    (fun o l es h => Or.inl (hEpt o l es h))) hInj
    (fun y p l a v hy h _ => ⟨y, hy, hck y p l true a v hy h⟩)
    (fun y p l mm a v hy h => Or.inl (hcb y p l mm a v hy h))
    (N.rootK (fun hi lo e h _ => hBack hi lo e h)
      (fun _ _ _ _ _ _ y p l a v hy _ hzero h => ⟨y, l, a, v, hy, hzero, hck y p l true a v hy h⟩)
      (fun _ _ _ _ _ _ y p l mm a v hy _ h => hcb y p l mm a v hy h))⟩
  rintro e ⟨hi, p, f, lo, ht, hk, he⟩
  exact (hBack hi lo e ⟨p, f, ht, hk, he⟩).guest

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac D X : Set U64}
variable {Lst : U64 → List U64} {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The post-drop MakePool write keeps the EPT state. Its only new heap
object is the empty native pool, in the selected free 4 KiB frame. -/
theorem EptCore.frameMakePool
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {p hi : U64} (hh : hi.val < 2048)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    (hFresh : σ.kheap p.bv = none)
    {pp pd : U64} {rs rd : Nat} {idx idxd : List Bool} {fi : U64}
    (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    (hpd : Z.th pd = some (.cnode rd)) (hld : idxd.length = rd)
    (hsrc0 : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi false))
    (hnull : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null)
    {s' : S} {σ' : Fl4Spec.State Unit}
    (hw : P1.WritesIn st s s' (MpW Z.th p (L.ksb s) hi))
    (F : MpFr σ σ')
    (hNew : ∀ o ao, σ'.kheap o = some (.archObj ao) → σ.kheap o = none → o = p.bv)
    (hkp : σ'.kheap p.bv = some (.archObj (.asidPool fun _ => none)))
    (hat : σ'.archState.x64AsidTable = Function.update σ.archState.x64AsidTable (Fl4Spec.ucast 11 hi.bv) (some p.bv))
    (hsrc : capV (L.mem s') (cslotAddr (pp.bv, idx)) = .Untyped p fl4_abi.consts.bits.ASID_POOL 4096#u64 false)
    (hdst : ∃ base, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p base)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pp.bv, idx) → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s) y) :
    EptCore (L := L) X XL Z.th s' σ' := by
  have hpApart : ∀ t ∈ X, t.val + 4096 ≤ p.val ∨ p.val + 4096 ≤ t.val := by
    intro t ht
    have h := hHo t _ (B.eptHeap C ht)
    simpa [P1.HKind.bits] using h
  have hW : ∀ b, MpW Z.th p (L.ksb s) hi b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht
    rcases hb with ⟨x, off, hIs, hOff, e⟩ | hRg | rfl
    · exact JAtZB.slotWd_ept B C b ⟨x, hIs, off, hOff, e⟩ t ht
    · rcases hpApart t ht with h | h
      · exact Or.inr (h.trans hRg.1)
      · exact Or.inl (lt_of_lt_of_le hRg.2 h)
    · obtain ⟨es, hEpt, -⟩ := C.rel.obj t ht
      have h := B.vsW_apart (t := t) (n := 4096) (fun o ko hk hn => C.sep t ht o ko hk hn)
        (C.ks t ht)
        (fun q hq e => by
          obtain ⟨obj, hk, -, hn, -⟩ := B.vsFrSpec hq
          rw [e, hEpt] at hk
          cases hk
          exact hn _ _ rfl)
        (show VsW Z (L.ksb s) (atA (L.ksb s) hi) from Or.inr (Or.inl ⟨hi, hh, rfl⟩))
      omega
  obtain ⟨base, hdst⟩ := hdst
  have hOldSrc := capV_of_capAt hsrc0
  have hOldDst := capV_of_capAt hnull
  have hCaps : ∀ y, IsSlot Z.th y → ∀ ptr lv mm asid va,
      capV (L.mem s) y = .Ept ptr lv mm asid va ↔ capV (L.mem s') y = .Ept ptr lv mm asid va := by
    intro y hy ptr lv mm asid va
    by_cases hsrcEq : y = cslotAddr (pp.bv, idx)
    · rw [hsrcEq, hsrc, hOldSrc]
      constructor <;> intro h <;> cases h
    by_cases hdstEq : y = cslotAddr (pd.bv, idxd)
    · rw [hdstEq, hdst, hOldDst]
      constructor <;> intro h <;> cases h
    · rw [hcap y hy hsrcEq hdstEq]
  have hArch : ∀ o ao, o ≠ p.bv → σ'.kheap o = some (.archObj ao) → σ.kheap o = some (.archObj ao) := by
    intro o ao hn hk
    rcases F.kh o with e | ⟨r, cs, cs', h0, h1⟩ | ⟨h0, ao', h1⟩
    · rwa [e] at hk
    · rw [h1] at hk; cases hk
    · exact (hn (hNew o ao hk h0)).elim
  have hkEpt : ∀ o l es, σ'.kheap o = some (.archObj (.ept l es)) → σ.kheap o = some (.archObj (.ept l es)) := by
    intro o l es hk
    exact hArch o (.ept l es) (fun e => by rw [e, hkp] at hk; cases hk) hk
  have hxk : ∀ t ∈ X, σ'.kheap t.bv = σ.kheap t.bv := by
    intro t ht
    obtain ⟨es, hk, -⟩ := C.rel.obj t ht
    exact (F.arch hk).trans hk.symm
  obtain ⟨hge, hnm⟩ := C.named.frameEmptyNativePool B.xtop.fin.2.1 hFresh hat hkp hArch hCaps
  have hEx : JExtEpt (L := L) X Z.th s' := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      by_cases hs : y = cslotAddr (pp.bv, idx)
      · rw [hs, hsrc]; trivial
      by_cases hd : y = cslotAddr (pd.bv, idxd)
      · rw [hd, hdst]; trivial
      rw [hcap y hy hs hd]
      exact C.exte.cap y hy
    · intro y hy ptr lv asid va hc
      exact C.exte.vtop.1 y hy ptr lv asid va ((hCaps y hy ptr lv true asid va).2 hc)
    · intro y hy ptr sz rt dev asid va hc
      by_cases hs : y = cslotAddr (pp.bv, idx)
      · rw [hs, hsrc] at hc; cases hc
      by_cases hd : y = cslotAddr (pd.bv, idxd)
      · rw [hd, hdst] at hc; cases hc
      · rw [hcap y hy hs hd] at hc
        exact C.exte.vtop.2 y hy ptr sz rt dev asid va hc
    · intro y hy ptr lv asid va hc
      exact C.exte.anz y hy ptr lv asid va ((hCaps y hy ptr lv true asid va).2 hc)
  have h5 : EptSlotStep Z.th Z.th (L.mem s) (L.mem s') := by
    intro t ht
    refine Or.inr (Or.inr ⟨ht, hcap _ (isSlot_eptSlot ht) ?_ ?_⟩)
    · exact (cnode_slot_ne_tcb B.xtop.rel.1 hpp hidx ht 5 (by decide)).symm
    · exact (cnode_slot_ne_tcb B.xtop.rel.1 hpd hld ht 5 (by decide)).symm
  have hSep : ∀ t ∈ X, ∀ o ko, σ'.kheap o = some ko → o ≠ t.bv → EptApart t o ko := by
    intro t ht o ko hk hn
    rcases F.kh o with e | ⟨r, cs, cs', h0, h1⟩ | ⟨h0, ao, h1⟩
    · rw [e] at hk
      exact C.sep t ht o ko hk hn
    · rw [h1] at hk
      cases hk
      have h := C.sep t ht o (.cnode r cs) h0 hn
      simpa only [EptApart, Fl4Spec.objBits] using h
    · have he := hNew o ao h1 h0
      subst o
      rw [hkp] at hk
      cases hk
      unfold EptApart
      rw [objBits_pool]
      exact (hpApart t ht).elim Or.inr Or.inl
  have hEmpty : ∀ t : U64, t ∈ (∅ : Set U64) → False := fun _ h => h.elim
  have hC := C.growS (T := ∅) (fun t h => (hEmpty t h).elim) XL (fun _ _ => rfl)
    hw hW (fun t h => (hEmpty t h).elim) (fun t h => (hEmpty t h).elim)
    (fun t h => (hEmpty t h).elim) hxk
    (fun o l es h => Or.inr ⟨l, es, hkEpt o l es h⟩)
    (fun y hy ptr lv asid va mm hc => Or.inr ⟨hy, (hCaps y hy ptr lv mm asid va).2 hc⟩)
    (fun t h => (hEmpty t h).elim) (by simpa only [Set.empty_union] using hEx)
    hge (fun t h => (hEmpty t h).elim)
    (by simpa only [Set.empty_union] using hSep) h5 hnm (fun t h => (hEmpty t h).elim)
  simpa only [Set.empty_union] using hC

variable {V : Set U64}

/-- Fresh installation of the native pool adds its heap object outside
the VCPU regions. The only other changes are same-size CNode updates. -/
theorem JVm.frameMakePool (J : JVm (L := L) V H s σ) {p : U64}
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    {s' : S} {σ' : Fl4Spec.State Unit} (hk : L.ksb s' = L.ksb s) (F : MpFr σ σ')
    (hNew : ∀ o ao, σ'.kheap o = some (.archObj ao) → σ.kheap o = none → o = p.bv)
    (hkp : σ'.kheap p.bv = some (.archObj (.asidPool fun _ => none))) :
    JVm (L := L) V (hAddP H p) s' σ' := by
  have hOut (v) (hv : v ∈ V) : v.val + 32768 ≤ p.val ∨ p.val + 4096 ≤ v.val := by
    simpa only [P1.HKind.bits, Nat.reducePow] using hHo v _ (J.heap v hv)
  refine J.step (fun _ h => h) (fun v hv => hAddP_ne (fun e => by
    have hh := hOut v hv
    rw [e] at hh
    omega)) hk (fun v hv => ?_) (fun o ko ho => ?_)
  · obtain ⟨x, hx⟩ := J.spec v hv
    exact ⟨x, F.arch hx⟩
  · rcases F.kh o with e | ⟨r, cs, cs', h1, h2⟩ | ⟨h1, ao, h2⟩
    · rw [e] at ho
      exact Or.inl ⟨ko, ho, rfl⟩
    · rw [h2] at ho
      cases ho
      exact Or.inl ⟨.cnode r cs, h1, rfl⟩
    · have e := hNew o ao h2 h1
      subst o
      rw [hkp] at ho
      cases ho
      right
      intro v hv _
      unfold VcpuApart
      rw [objBits_pool]
      exact (hOut v hv).elim Or.inr Or.inl

/-- The slot writes, the new pool page, and the ASID table word miss
the guest VCPU words, VCPU list head, and TCB binding/state words. -/
theorem JAtZB.makePoolRetFootV (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (C : VcpuCore (L := L) V Z H s σ) {p hi : U64} (hh : hi.val < 2048)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    (Ad : P1.AddOKP st H (· = p) (.other 12) Cs s) :
    RetFootV (L := L) V Z.th s (MpW Z.th p (L.ksb s) hi) := by
  intro b hb
  rcases hb with ⟨y, off, hy, hOff, rfl⟩ | hRg | rfl
  · exact B.retFootV_slot C _ ⟨y, hy, off, hOff, rfl⟩
  · refine ⟨fun v hv => ?_, ?_, fun t ht => ?_⟩
    · have e := hHo v _ (C.vm.heap v hv)
      simp only [P1.HKind.bits, Nat.reducePow] at e
      omega
    · intro e
      have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
      rw [e, hvh] at hRg
      have hKs := Ad.ks p rfl
      simp only [P1.HKind.bits, Nat.reducePow] at hKs
      omega
    · obtain ⟨hV, hS⟩ := B.tcbVS ht
      have hT := hHo t _ (B.zH.1 t (B.thT t ht))
      simp only [P1.HKind.bits, Nat.reducePow] at hT
      constructor <;> intro e <;> have eq := congrArg UScalar.val e <;> omega
  · have hAt : VsW Z (L.ksb s) (atA (L.ksb s) hi) := Or.inr (Or.inl ⟨hi, hh, rfl⟩)
    refine ⟨fun v hv => ?_, B.vsW_head hAt, fun t ht => ?_⟩
    · obtain ⟨x, hx⟩ := C.vm.spec v hv
      have h := B.vsW_apart (C.vm.sep v hv) (C.vm.ks v hv)
        (fun q hq e => by
          obtain ⟨ao, ha, -, -, hnv⟩ := B.vsFrSpec hq
          rw [e, hx] at ha
          cases ha
          exact hnv x rfl) hAt
      omega
    · obtain ⟨hV, hS⟩ := B.tcbVS ht
      have h := B.vsObjW ⟨B.scOut⟩ hAt (B.zH.1 t (B.thT t ht)) (fun _ he => by cases he)
      simp only [P1.HKind.bits, Nat.reducePow] at h
      constructor <;> intro e <;> have eq := congrArg UScalar.val e <;> omega

/-- The VCPU overlay after the exact native MakePool step. The insertion
supplies its `MdbStep`, with the new native pool disjoint from every VCPU. -/
theorem VcpuCore.frameMakePool
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {p hi : U64} (hh : hi.val < 2048)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    (Ad : P1.AddOKP st H (· = p) (.other 12) Cs s)
    {ps ds : U64} {fi : U64}
    (hsrc0 : capV (L.mem s) ps = .Untyped p fl4_abi.consts.bits.ASID_POOL fi false)
    (hnull : capV (L.mem s) ds = .Null)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost}
    (hw : P1.WritesIn st s s' (MpW Z.th p (L.ksb s) hi)) (F : MpFr σ σ')
    (hNew : ∀ o ao, σ'.kheap o = some (.archObj ao) → σ.kheap o = none → o = p.bv)
    (hkp : σ'.kheap p.bv = some (.archObj (.asidPool fun _ => none)))
    (hsrc : capV (L.mem s') ps = .Untyped p fl4_abi.consts.bits.ASID_POOL 4096#u64 false)
    (hdst : ∃ base, capV (L.mem s') ds = .AsidPool p base)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ ps → y ≠ ds → capV (L.mem s') y = capV (L.mem s) y)
    (hStep : MdbStep (L.mem s) Z.G (L.mem s') G') :
    VcpuCore (L := L) V (Z.mp G' p) (hAddP H p) s' σ' := by
  have hFoot := B.makePoolRetFootV C hh hHo Ad
  have nV : ∀ v ∈ V, ∀ b, MpW Z.th p (L.ksb s) hi b → b.val < v.val ∨ v.val + 32768 ≤ b.val :=
    fun v hv b hb => (hFoot b hb).1 v hv
  have Ly := B.jvLay C.vm
  have Pw := B.jwPl C.vm
  have kTV : VKeep (L := L) Z.th s s' := fun t ht =>
    hw.mem_eq (Pw.jw _ (Or.inr (Or.inl ⟨t, ht, rfl⟩))) fun hW => ((hFoot _ hW).2.2 t ht).1 rfl
  have kSt : ∀ t, Z.th t = some .tcb → L.mem s' (P1.stA t) = L.mem s (P1.stA t) := fun t ht =>
    hw.mem_eq (Pw.sw _ ⟨t, ht, rfl⟩) fun hW => ((hFoot _ hW).2.2 t ht).2 rfl
  have kVT := B.kVn C.vm hw nV
  have hvk : ∀ v ∈ V, σ'.kheap v.bv = σ.kheap v.bv := fun v hv => by
    obtain ⟨x, hx⟩ := C.vm.spec v hv
    exact (F.arch hx).trans hx.symm
  have hnv : ∀ o x, σ'.kheap o = some (.archObj (.vcpu x)) → σ.kheap o = some (.archObj (.vcpu x)) := by
    intro o x ho
    rcases F.kh o with e | ⟨r, cs, cs', -, e⟩ | ⟨h0, ao, h1⟩
    · rwa [e] at ho
    · rw [e] at ho
      cases ho
    · have e := hNew o ao h1 h0
      rw [e, hkp] at ho
      cases ho
  obtain ⟨base, hdst⟩ := hdst
  have E : JExtVcpu (L := L) V Z.th s' := by
    refine ⟨fun y hy => ?_, fun t ht => ?_, fun v hv => ?_, C.extv.nz⟩
    · by_cases hs : y = ps
      · rw [hs, hsrc]
        trivial
      by_cases hd : y = ds
      · rw [hd, hdst]
        trivial
      rw [hcap y hy hs hd]
      exact C.extv.cap y hy
    · rw [kTV t ht]
      rcases C.extv.bnd t ht with e | ⟨hv, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨hv, by rw [kVT _ hv]; exact e⟩
    · rw [kVT v hv]
      rcases C.extv.back v hv with e | ⟨ht, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨ht, by rw [kTV _ ht]; exact e⟩
  have R : RunVmB (L := L) Z.th s' := fun t ht hst => by
    rw [kTV t ht]
    exact C.rvm t ht (by rwa [kSt t ht] at hst)
  have Vl : VList st V Z.th s' := C.vl.writes hw fun b hb => by
    refine ⟨C.vl.lw_al Ly.vfit hb, fun hW => ?_⟩
    rcases hb with rfl | ⟨v, hv, rfl | rfl⟩
    · exact (hFoot _ hW).2.1 rfl
    · have h := lay_next_val (Ly.vfit v hv).2
      rcases nV v hv _ hW with e | e <;> omega
    · have h := lay_prev_val (Ly.vfit v hv).2
      rcases nV v hv _ hW with e | e <;> omega
  have keepSlot : ∀ y, IsSlot Z.th y → ∀ cap, capV (L.mem s) y = cap →
      (∀ q sb f d, cap ≠ .Untyped q sb f d) → cap ≠ .Null → capV (L.mem s') y = cap := by
    intro y hy cap hc hU hN
    have hs : y ≠ ps := fun e => by rw [e, hsrc0] at hc; exact hU _ _ _ _ hc.symm
    have hd : y ≠ ds := fun e => by rw [e, hnull] at hc; exact hN hc.symm
    exact (hcap y hy hs hd).trans hc
  exact ⟨E, C.vo.frame hnv,
    C.vr.frame (fun v _ vs hk => hnv _ vs hk) (v3_agreeW hw (fun v hv => (Ly.vfit v hv).2) nV),
    (VirtRngOne.mdbStep_rngOne hStep B.ut C.rngOne).2,
    R, C.vm.frameMakePool hHo hw.1 F hNew hkp, Vl, C.vb.ofV hvk kVT,
    fun v hv => by
      obtain ⟨y, hy, hc⟩ := C.vcap v hv
      exact ⟨y, hy, keepSlot y hy _ hc (fun _ _ _ _ e => by cases e) (fun e => by cases e)⟩,
    C.tcap.of_caps (fun v hv _ => ⟨hv, kVT v hv⟩) fun y hy t hc =>
      ⟨y, hy, keepSlot y hy _ hc (fun _ _ _ _ e => by cases e) (fun e => by cases e)⟩⟩

/-- Reassemble the VM state from the native MakePool base and the two
architecture overlays, using the native step's exact writes and insertion. -/
theorem VmEptState.frameMakePool
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {p hi : U64} (hh : hi.val < 2048)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    (Ad : P1.AddOKP st H (· = p) (.other 12) Cs s)
    (hFresh : σ.kheap p.bv = none)
    {pp pd : U64} {rs rd : Nat} {idx idxd : List Bool} {fi : U64}
    (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    (hpd : Z.th pd = some (.cnode rd)) (hld : idxd.length = rd)
    (hsrc0 : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi false))
    (hnull : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {G' : MdbGhost}
    (B' : JAtZB (L := L) arI AR (Z.mp G' p) (hAddP H p) Cs Ac Lst D s' a' σ')
    (hw : P1.WritesIn st s s' (MpW Z.th p (L.ksb s) hi)) (F : MpFr σ σ')
    (hkh : ∀ o, o ≠ p.bv → σ'.kheap o = σ.kheap o ∨
      (o ∈ regionSet p.bv 12 ∧ σ'.kheap o = none) ∨
      ∃ r cs cs', σ.kheap o = some (.cnode r cs) ∧ σ'.kheap o = some (.cnode r cs'))
    (hkp : σ'.kheap p.bv = some (.archObj (.asidPool fun _ => none)))
    (hat : σ'.archState.x64AsidTable = Function.update σ.archState.x64AsidTable (Fl4Spec.ucast 11 hi.bv) (some p.bv))
    (hsrc : capV (L.mem s') (cslotAddr (pp.bv, idx)) = .Untyped p fl4_abi.consts.bits.ASID_POOL 4096#u64 false)
    (hdst : ∃ base, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p base)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pp.bv, idx) → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s) y)
    (hStep : MdbStep (L.mem s) Z.G (L.mem s') G') :
    VmEptState (L := L) arI V X XL AR (Z.mp G' p) (hAddP H p) Cs Ac Lst D s' a' σ' := by
  obtain ⟨⟨B, Cv⟩, Ce⟩ := J
  have hNew : ∀ o ao, σ'.kheap o = some (.archObj ao) → σ.kheap o = none → o = p.bv := by
    intro o ao h' h0
    by_contra he
    rcases hkh o he with h | ⟨-, h⟩ | ⟨r, cs, cs', -, h⟩
    · rw [h, h0] at h'
      cases h'
    · rw [h] at h'
      cases h'
    · rw [h] at h'
      cases h'
  exact ⟨⟨B', Cv.frameMakePool B hh hHo Ad (capV_of_capAt hsrc0) (capV_of_capAt hnull)
    hw F hNew hkp hsrc hdst hcap hStep⟩,
    Ce.frameMakePool B hh hHo hFresh hpp hidx hpd hld hsrc0 hnull hw F hNew hkp hat hsrc hdst hcap⟩

end

end

end Fl4Proofs.P3
