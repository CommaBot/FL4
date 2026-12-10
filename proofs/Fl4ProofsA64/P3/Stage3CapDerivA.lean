/-
P3 (AArch64, merge line, D8 step 5 (iii)): **`JStage3A` across slot writes whose caps are derived from old caps**
(CNode copy / mint / move / mutate / rotate).

Unlike the in-place class `MapAlikeA` (`P3/Stage3MapAlikeA`), these writes move caps between slots and change the
ghost `G`. `DerivA d c` says `d` is `c` up to badge, rights, CNode guard, frame rights / mapping data, or a grown
untyped free index. `CapsFromA` relates the two states' slot caps in both directions: every new cap is null or
derived from an old one, and every old non-null cap survives (derived) in some slot. From it one keep lemma per
cap-reading field of `JStage3A`, assembled in `JStage3A.of_capDerivA`. The MDB slot, J7, `sysl`, the joint relation
and the fields that read the mapped flag or the TCB buffer slots stay arm hypotheses here.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapFrameA
import Fl4ProofsA64.P1.S1aSubIns
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem pageBits_frameSizeA (sz : capability.FrameSize) (bits : U64) (hb : capability.FrameSize.bits sz = ok bits) :
    Fl4SpecA64.pageBitsForSize (frameSizeOfA sz) = bits.val := by
  cases sz <;> simp [frameSizeOfA, Fl4SpecA64.pageBitsForSize, capability.FrameSize.bits] at hb ⊢ <;>
    cases hb <;> decide

/-- **A cap derived from an old cap** (module docstring): `DerivA d c` is `d` from `c`. -/
inductive DerivA : capability.Cap → capability.Cap → Prop
  | refl (c : capability.Cap) : DerivA c c
  | ep (p b : U64) (x y z w : Bool) (b' : U64) (x' y' z' w' : Bool) :
      DerivA (.Endpoint p b' x' y' z' w') (.Endpoint p b x y z w)
  | ntfn (p b : U64) (x y : Bool) (b' : U64) (x' y' : Bool) :
      DerivA (.Notification p b' x' y') (.Notification p b x y)
  | reply (p : U64) (g g' : Bool) : DerivA (.Reply p g') (.Reply p g)
  | cnode (p r g gs g' gs' : U64) : DerivA (.CNode p r g' gs') (.CNode p r g gs)
  | frame (p : U64) (sz : capability.FrameSize) (r : U64) (dv m e : Bool) (a v r' : U64) (m' e' : Bool)
      (a' v' : U64) : DerivA (.Frame p sz r' dv m' e' a' v') (.Frame p sz r dv m e a v)
  | ut (p b i i' : U64) (dv : Bool) (h : i.val ≤ i'.val) : DerivA (.Untyped p b i' dv) (.Untyped p b i dv)
  /-- (Lift 1b) `IRQControl` issue's handler cap is derived from the control cap. -/
  | irqH (i : U64) : DerivA (.IrqHandler i) .IrqControl
  /-- (E0.5) A `Small` subframe cap of a non-device frame cap: `p' = p + k·4096` inside `[p, p + 2^bits)`, which does
  not wrap. -/
  | sub (p p' : U64) (sz : capability.FrameSize) (r r' : U64) (m e : Bool) (a v : U64) (m' e' : Bool) (a' v' : U64)
      (k : Nat) (hp : p'.val = p.val + k * 4096)
      (hk : ∀ bits, capability.FrameSize.bits sz = ok bits →
        k * 4096 + 4096 ≤ 2 ^ bits.val ∧ p.val + 2 ^ bits.val ≤ 2 ^ 64) :
      DerivA (.Frame p' .Small r' false m' e' a' v') (.Frame p sz r false m e a v)

/-- The cap kinds a derivation may change. -/
def FixedCapA : capability.Cap → Prop
  | .Endpoint .. => False
  | .Notification .. => False
  | .Reply .. => False
  | .CNode .. => False
  | .IrqHandler _ => False
  | .IrqControl => False
  | .Frame .. => False
  | .Untyped .. => False
  | _ => True

section deriv
variable {d c : capability.Cap}

theorem DerivA.back_eq (h : DerivA d c) {e : capability.Cap} (he : FixedCapA e) (hd : d = e) : c = e := by
  cases h with
  | refl => exact hd
  | _ => subst hd; exact he.elim

theorem DerivA.fwd_eq (h : DerivA d c) {e : capability.Cap} (he : FixedCapA e) (hc : c = e) : d = e := by
  cases h with
  | refl => exact hc
  | _ => subst hc; exact he.elim

theorem DerivA.ut_back (h : DerivA d c) {q b fi : U64} {dv : Bool} (hd : d = .Untyped q b fi dv) :
    ∃ fi0 : U64, c = .Untyped q b fi0 dv ∧ fi0.val ≤ fi.val := by
  cases h with
  | refl => exact ⟨fi, hd, le_refl _⟩
  | ut p b0 i i' dv0 h =>
    injection hd with h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨i, rfl, h⟩
  | _ => cases hd

/-- A frame cap derived from `c` is `c`'s frame at the same base and size, or a subframe of it (E0.5). -/
theorem DerivA.frame_back (h : DerivA d c) {p : U64} {sz : capability.FrameSize} {r : U64} {dv m e : Bool}
    {a v : U64} (hd : d = .Frame p sz r dv m e a v) :
    (∃ r0 m0 e0 a0 v0, c = .Frame p sz r0 dv m0 e0 a0 v0) ∨
      (dv = false ∧ sz = .Small ∧ ∃ p0 sz0 r0 m0 e0 a0 v0 k, c = .Frame p0 sz0 r0 false m0 e0 a0 v0 ∧
        p.val = p0.val + k * 4096 ∧
        ∀ bits, capability.FrameSize.bits sz0 = ok bits →
          k * 4096 + 4096 ≤ 2 ^ bits.val ∧ p0.val + 2 ^ bits.val ≤ 2 ^ 64) := by
  cases h with
  | refl => exact Or.inl ⟨r, m, e, a, v, hd⟩
  | frame p1 sz1 r1 dv1 m1 e1 a1 v1 r2 m2 e2 a2 v2 =>
    injection hd with h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h4
    exact Or.inl ⟨r1, m1, e1, a1, v1, rfl⟩
  | sub p0 p1 sz0 r0 r1 m0 e0 a0 v0 m1 e1 a1 v1 k hp hk =>
    injection hd with h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h4
    exact Or.inr ⟨rfl, rfl, p0, sz0, r0, m0, e0, a0, v0, k, rfl, hp, hk⟩
  | _ => cases hd

theorem DerivA.isFr (h : DerivA d c) : isFrA d = isFrA c := by cases h <;> rfl

theorem DerivA.isUt (h : DerivA d c) : isUtA d = isUtA c := by cases h <;> rfl

/-- A derivation keeps the object pointer and size, or is a subframe (E0.5). -/
theorem DerivA.same_or_sub (h : DerivA d c) :
    (capability.Cap.ptr d = capability.Cap.ptr c ∧ objects.cap_size_bits d = objects.cap_size_bits c) ∨
      ∃ p p' sz r r' m e a v m' e' a' v' k,
      d = .Frame p' .Small r' false m' e' a' v' ∧ c = .Frame p sz r false m e a v ∧ p'.val = p.val + k * 4096 ∧
      ∀ bits, capability.FrameSize.bits sz = ok bits → k * 4096 + 4096 ≤ 2 ^ bits.val ∧ p.val + 2 ^ bits.val ≤ 2 ^ 64 := by
  cases h <;> first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ‹_›, ‹_›⟩

theorem DerivA.ptr (h : DerivA d c) (hnf : isFrA d = false) : ptrA d = ptrA c := by
  rcases h.same_or_sub with ⟨h1, -⟩ | ⟨p, p', sz, r, r', m, e, a, v, m', e', a', v', k, hd, -⟩
  · exact okinj ((ptrA_eq d).symm.trans (h1.trans (ptrA_eq c)))
  · subst hd; simp [isFrA] at hnf

/-- A large frame cap derived from `c` has `c`'s range (a derivation to a larger size is a subframe: `Small`). -/
theorem DerivA.large_range (h : DerivA d c) {p rt : U64} {mp e : Bool} {a v : U64}
    (hd : d = .Frame p .Large rt false mp e a v) : baseA d = baseA c ∧ topA d = topA c := by
  rcases h.same_or_sub with ⟨h1, h2⟩ | ⟨p0, p', sz, r, r', m, e0, a0, v0, m', e', a', v', k, hd', -⟩
  · have p1 : ptrA d = ptrA c := okinj ((ptrA_eq d).symm.trans (h1.trans (ptrA_eq c)))
    have p2 : sizeA d = sizeA c := okinj ((sizeA_eq d).symm.trans (h2.trans (sizeA_eq c)))
    exact ⟨by unfold baseA; rw [p1], by unfold topA; rw [p1, p2]⟩
  · rw [hd] at hd'; cases hd'

/-- The address range of a derived cap: unchanged, or (a subframe) inside the source's and non-wrapping (E0.5). -/
theorem DerivA.range (h : DerivA d c) :
    (baseA d = baseA c ∧ topA d = topA c) ∨
      (isFrA d = true ∧ baseA c ≤ baseA d ∧ baseA d ≤ topA d ∧ topA d ≤ topA c) := by
  rcases h.same_or_sub with ⟨h1, h2⟩ | ⟨p, p', sz, r, r', m, e, a, v, m', e', a', v', k, hd, hc, hp, hk⟩
  · left
    have p1 : ptrA d = ptrA c := okinj ((ptrA_eq d).symm.trans (h1.trans (ptrA_eq c)))
    have p2 : sizeA d = sizeA c := okinj ((sizeA_eq d).symm.trans (h2.trans (sizeA_eq c)))
    exact ⟨by unfold baseA; rw [p1], by unfold topA; rw [p1, p2]⟩
  · right
    subst hd hc
    obtain ⟨bits0, hb0⟩ := frameBits_ex sz
    obtain ⟨hk1, hk2⟩ := hk bits0 hb0
    have f1 := frA_size (ptr := p) (rights := r) (x3 := a) (x4 := v) (dv := false) (x1 := m) (x2 := e) (size := sz) hb0
    have f2 := frA_size (ptr := p') (rights := r') (x3 := a') (x4 := v') (dv := false) (x1 := m') (x2 := e')
      (size := .Small) (bits := 12#u64) rfl
    have e12 : (12#u64 : U64).val = 12 := rfl
    have b1 : baseA (.Frame p sz r false m e a v) = p.val := by unfold baseA; rw [f1.1]
    have b2 : baseA (.Frame p' .Small r' false m' e' a' v') = p'.val := by unfold baseA; rw [f2.1]
    have h1 : 1 ≤ 2 ^ bits0.val := Nat.one_le_two_pow
    have t1 : topA (.Frame p sz r false m e a v) = p.val + (2 ^ bits0.val - 1) := by
      unfold topA
      rw [f1.1, f1.2.1, wa_val, mskA_val f1.2.2.1]
      exact Nat.mod_eq_of_lt (by omega)
    have t2 : topA (.Frame p' .Small r' false m' e' a' v') = p'.val + 4095 := by
      unfold topA
      rw [f2.1, f2.2.1, wa_val, mskA_val (by rw [e12]; norm_num), e12]
      have h4 : (2 : Nat) ^ 12 - 1 = 4095 := by norm_num
      rw [h4]
      exact Nat.mod_eq_of_lt (by omega)
    have e12' : (2 : Nat) ^ 12 = 4096 := by norm_num
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [b1, b2]; omega
    · rw [b2, t2]; omega
    · rw [t1, t2]; omega

theorem DerivA.phys (h : DerivA d c) : physA d = physA c := by
  have e : objects.cap_is_physical d = objects.cap_is_physical c := by cases h <;> rfl
  rw [physA_eq, physA_eq] at e
  exact okinj e

theorem DerivA.rngKey (h : DerivA d c) : RngKeyA d ↔ RngKeyA c := by
  unfold RngKeyA
  rw [h.phys, h.isUt, h.isFr]

theorem DerivA.names (h : DerivA d c) {k : DKindA} {p : U64} (hn : NamesDA k p c) : NamesDA k p d := by
  cases h with
  | refl => exact hn
  | reply q g g' =>
    cases k
    · cases (show capability.Cap.Reply q g = .Vcpu p from hn)
    · obtain ⟨g0, e⟩ := hn; injection e with e1 e2; subst e1; exact ⟨g', rfl⟩
    · obtain ⟨_, e⟩ := hn; cases e
    · rcases hn with e | ⟨_, e⟩ <;> cases e
  | _ =>
    exfalso
    cases k
    · exact capability.Cap.noConfusion (show _ = capability.Cap.Vcpu p from hn)
    · obtain ⟨_, e⟩ := hn; cases e
    · obtain ⟨_, e⟩ := hn; cases e
    · rcases hn with e | ⟨_, e⟩ <;> cases e

/-- `CapKindA` across a derivation: the pointed object is kept. -/
theorem CapKindA.derivA {H : Heap} (h : DerivA d c) (k : CapKindA H c) : CapKindA H d := by
  refine ⟨fun p b x y z w e => ?_, fun p b x y e => ?_, fun p g e => ?_,
    fun p sz e => k.2.2.2.1 p sz (h.back_eq (e := .SchedContext p sz) trivial e),
    fun cpu e => k.2.2.2.2 cpu (h.back_eq (e := .SchedControl cpu) trivial e)⟩
  · cases h with
    | refl => exact k.1 p b x y z w e
    | ep q b0 x0 y0 z0 w0 => injection e with e1; subst e1; exact k.1 _ _ _ _ _ _ rfl
    | _ => cases e
  · cases h with
    | refl => exact k.2.1 p b x y e
    | ntfn q b0 x0 y0 => injection e with e1; subst e1; exact k.2.1 _ _ _ _ rfl
    | _ => cases e
  · cases h with
    | refl => exact k.2.2.1 p g e
    | reply q g0 g' => injection e with e1; subst e1; exact k.2.2.1 _ _ rfl
    | _ => cases e

end deriv

section keep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {s s' : S}

variable (st) in
/-- **The slot caps of `s'` are derived from those of `s`**, both ways (module docstring). -/
structure CapsFromA (OS : Set U64) (s s' : S) : Prop where
  back : ∀ u ∈ OS, capA st s' u = .Null ∨ ∃ v ∈ OS, DerivA (capA st s' u) (capA st s v)
  fwd : ∀ v ∈ OS, capA st s v = .Null ∨ ∃ u ∈ OS, DerivA (capA st s' u) (capA st s v)
  /-- (E0.5b) the revocable bit of a frame slot comes from the old state or is clear -/
  rev : RevFromA st OS s s'

variable (F : CapsFromA st OS s s')
include F

/-- A non-null new cap has an old source. -/
theorem CapsFromA.src {u : U64} (hu : u ∈ OS) {e : capability.Cap} (hc : capA st s' u = e) (hn : e ≠ .Null) :
    ∃ v ∈ OS, DerivA e (capA st s v) := by
  rcases F.back u hu with h | ⟨v, hv, h⟩
  · exact absurd (hc.symm.trans h) hn
  · exact ⟨v, hv, hc ▸ h⟩

/-- A new cap of a kind derivation does not change is an old cap. -/
theorem CapsFromA.fixed {u : U64} (hu : u ∈ OS) {e : capability.Cap} (he : FixedCapA e) (hn : e ≠ .Null)
    (hc : capA st s' u = e) : ∃ v ∈ OS, capA st s v = e := by
  obtain ⟨v, hv, h⟩ := F.src hu hc hn
  exact ⟨v, hv, h.back_eq he rfl⟩

/-- A new untyped cap is an old one with a smaller or equal free index. -/
theorem CapsFromA.untyped {u : U64} (hu : u ∈ OS) {q b fi : U64} {d : Bool} (hc : capA st s' u = .Untyped q b fi d) :
    ∃ v ∈ OS, ∃ fi0 : U64, capA st s v = .Untyped q b fi0 d ∧ fi0.val ≤ fi.val := by
  obtain ⟨v, hv, h⟩ := F.src hu hc (by simp)
  obtain ⟨fi0, e, le⟩ := h.ut_back rfl
  exact ⟨v, hv, fi0, e, le⟩

theorem UtFreeA.derivBack {dev : Bool → Prop} {a : Nat} (hf : UtFreeA st OS s' dev a) : UtFreeA st OS s dev a := by
  obtain ⟨u, hu, q, b, fi, d, hc, hd, h1, h2⟩ := hf
  obtain ⟨v, hv, fi0, e, le⟩ := F.untyped hu hc
  exact ⟨v, hv, q, b, fi0, d, e, hd, by omega, h2⟩

theorem ObjAllocA.derivA {Z Z' : XSetsA} {H : Heap}
    (hJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes) (o : ObjAllocA (st := st) Z H OS s) :
    ObjAllocA (st := st) Z' H OS s' := fun p bytes hp u hu q b fi d hc => by
  obtain ⟨v, hv, fi0, e, le⟩ := F.untyped hu hc
  rcases o p bytes (hJ p bytes hp) v hv q b fi0 d e with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, by omega⟩)

theorem IdleAnchorOffA.derivA (o : IdleAnchorOffA (st := st) OS s) : IdleAnchorOffA (st := st) OS s' :=
  fun u hu q b fi d hc => by
    obtain ⟨v, hv, fi0, e, -⟩ := F.untyped hu hc
    exact o v hv q b fi0 d e

theorem UtBlk39A.derivA (o : UtBlk39A st OS s) : UtBlk39A st OS s' := fun u hu q b fi d hc => by
  obtain ⟨v, hv, fi0, e, -⟩ := F.untyped hu hc
  exact o v hv q b fi0 d e

theorem UtWinCapA.derivA (o : UtWinCapA st OS s) : UtWinCapA st OS s' := fun u hu q b fi hc => by
  obtain ⟨v, hv, fi0, e, -⟩ := F.untyped hu hc
  exact o v hv q b fi0 e

theorem DevWinCapA.derivA (o : DevWinCapA st OS s) : DevWinCapA st OS s' := fun u hu =>
  ⟨fun q b fi hc => by
    obtain ⟨v, hv, fi0, e, -⟩ := F.untyped hu hc
    exact (o v hv).1 q b fi0 e,
   fun p sz r m e a v hc bits hb => by
    obtain ⟨w, hw, d⟩ := F.src hu hc (by simp)
    rcases d.frame_back rfl with ⟨r0, m0, e0, a0, v0, e1⟩ | ⟨hdv, -⟩
    · exact (o w hw).2 p sz r0 m0 e0 a0 v0 e1 bits hb
    · cases hdv⟩

theorem UtZombieA.derivA (o : UtZombieA st OS s) : UtZombieA st OS s' := fun u hu p t n hc => by
  obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Zombie p t n) trivial (by simp) hc
  exact o v hv p t n e

theorem ZombieTcbTA.derivA {H : Heap} (o : ZombieTcbTA st H OS s) : ZombieTcbTA st H OS s' := fun u hu p n hc => by
  obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Zombie p capability.ZOMBIE_TCB n) trivial (by simp) hc
  exact o v hv p n e

theorem ZombieTcbNoVcpuA.derivA {H : Heap} (hT : ZombieTcbTA st H OS s)
    (w : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (o : ZombieTcbNoVcpuA st OS s) : ZombieTcbNoVcpuA st OS s' := fun u hu p n hc => by
  obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Zombie p capability.ZOMBIE_TCB n) trivial (by simp) hc
  rw [w p (hT v hv p n e)]
  exact o v hv p n e

theorem CapTyA.derivA {H : Heap} (h : CapTyA st H OS s) : CapTyA st H OS s' := fun u hu => by
  rcases F.back u hu with e | ⟨v, hv, d⟩
  · rw [e]
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact CapKindA.derivA d (h v hv)

theorem DevUtOffA.derivA {Z Z' : XSetsA} {H : Heap} {ia ie : Nat} (hk : L.ksb s' = L.ksb s)
    (eJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes) (eC : Z'.Cs = Z.Cs)
    (h : DevUtOffA st Z H OS ia ie s) : DevUtOffA st Z' H OS ia ie s' := by
  refine ⟨fun u hu q b fi hc p bytes hj => ?_, fun u hu q b fi hc => ?_, fun u hu q b fi hc => ?_,
    fun u hu q b fi hc v hv q' b' fi' hc' => ?_⟩
  · obtain ⟨u0, hu0, fi0, e, -⟩ := F.untyped hu hc
    exact h.obj u0 hu0 q b fi0 e p bytes (eJ p bytes hj)
  · obtain ⟨u0, hu0, fi0, e, -⟩ := F.untyped hu hc
    have hnb : ∀ c, L.nodeBase s' c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hk]
    have r := h.ks u0 hu0 q b fi0 e
    unfold RegionOffNodes at r ⊢
    rw [eC, hk]
    exact ⟨fun c hcs => by rw [hnb c]; exact r.1 c hcs, r.2⟩
  · obtain ⟨u0, hu0, fi0, e, -⟩ := F.untyped hu hc
    exact h.idle u0 hu0 q b fi0 e
  · obtain ⟨u0, hu0, fi0, e, -⟩ := F.untyped hu hc
    obtain ⟨v0, hv0, fi1, e', -⟩ := F.untyped hv hc'
    exact h.sep u0 hu0 q b fi0 e v0 hv0 q' b' fi1 e'

theorem FrLamA.derivA (h : FrLamA st OS s) : FrLamA st OS s' := by
  intro y hy p rt mp e asid va hc z hz pz
  obtain ⟨y0, hy0, d⟩ := F.src hy hc (by simp)
  obtain ⟨bY0, tY0⟩ := d.large_range rfl
  have bY : baseA (capA st s' y) = baseA (capA st s y0) := by rw [hc]; exact bY0
  have tY : topA (capA st s' y) = topA (capA st s y0) := by rw [hc]; exact tY0
  obtain ⟨r0, m0, e0, a0, v0, e1⟩ | ⟨-, hsz, -⟩ := d.frame_back rfl
  swap
  · cases hsz
  by_cases fz : isFrA (capA st s' z) = true
  · rcases F.rev z hz fz with hr | ⟨v, hv, fv, bv, tv, hrv'⟩
    · exact Or.inr (Or.inl ⟨fz, hr⟩)
    · rcases h y0 hy0 p r0 m0 e0 a0 v0 e1 v hv (isFrA_phys fv).1 with dj | ⟨f, r⟩ | w
      · left; unfold DisjA at dj ⊢; rw [bv, tv, ← bY, ← tY] at dj; exact dj
      · exact Or.inr (Or.inl ⟨fz, by rw [← hrv']; exact r⟩)
      · right; right; unfold WithinA at w ⊢; rw [bv, tv, ← bY, ← tY] at w; exact w
  · have nz : capA st s' z ≠ .Null := fun e' => by
      have h0 := physA_eq capability.Cap.Null
      simp only [objects.cap_is_physical] at h0
      rw [e', ← okinj h0] at pz
      cases pz
    obtain ⟨z0, hz0, dz⟩ := F.src hz rfl nz
    have fz0 : isFrA (capA st s z0) = false := by rw [← dz.isFr]; simpa using fz
    have bz : baseA (capA st s' z) = baseA (capA st s z0) ∧ topA (capA st s' z) = topA (capA st s z0) := by
      rcases dz.range with r | ⟨f, -⟩
      · exact r
      · exact absurd f fz
    rcases h y0 hy0 p r0 m0 e0 a0 v0 e1 z0 hz0 (by rw [← dz.phys]; exact pz) with dj | ⟨f, -⟩ | w
    · left; unfold DisjA at dj ⊢; rw [bz.1, bz.2, bY, tY]; exact dj
    · rw [fz0] at f; cases f
    · right; right; unfold WithinA at w ⊢; rw [bz.1, bz.2, bY, tY]; exact w

theorem FrBaseApartA.derivA (h : FrBaseApartA st OS s) : FrBaseApartA st OS s' := by
  have key : ∀ y ∈ OS, ∀ z ∈ OS, isFrA (capA st s' y) = true → RngKeyA (capA st s' z) →
      ∃ y0 ∈ OS, ∃ z0 ∈ OS, isFrA (capA st s y0) = true ∧ RngKeyA (capA st s z0) ∧
        baseA (capA st s' z) = baseA (capA st s z0) ∧
        ((baseA (capA st s' y) = baseA (capA st s y0) ∧ topA (capA st s' y) = topA (capA st s y0)) ∨
          (baseA (capA st s y0) ≤ baseA (capA st s' y) ∧ baseA (capA st s' y) ≤ topA (capA st s' y) ∧
            topA (capA st s' y) ≤ topA (capA st s y0))) := by
    intro y hy z hz fy kz
    have ny : capA st s' y ≠ .Null := fun e => by rw [e] at fy; cases fy
    have nz : capA st s' z ≠ .Null := fun e => by
      have h0 := physA_eq capability.Cap.Null
      simp only [objects.cap_is_physical] at h0
      have := kz.1
      rw [e, ← okinj h0] at this
      cases this
    obtain ⟨y0, hy0, dy⟩ := F.src hy rfl ny
    obtain ⟨z0, hz0, dz⟩ := F.src hz rfl nz
    have fz : isFrA (capA st s' z) = false := by
      have := kz.2.2
      simpa using this
    refine ⟨y0, hy0, z0, hz0, by rw [← dy.isFr]; exact fy, dz.rngKey.1 kz, by unfold baseA; rw [dz.ptr fz], ?_⟩
    rcases dy.range with r | ⟨-, r1, r2, r3⟩
    · exact Or.inl r
    · exact Or.inr ⟨r1, r2, r3⟩
  refine ⟨fun y hy z hz fy kz e => ?_, fun y hy z hz fy kz => ?_, FrLamA.derivA F h.2.2⟩
  · obtain ⟨y0, hy0, z0, hz0, fy0, kz0, bz, hr⟩ := key y hy z hz fy kz
    rcases hr with ⟨hb, -⟩ | ⟨r1, r2, r3⟩
    · have : baseA (capA st s' z) = baseA (capA st s' y) := by unfold baseA; rw [e]
      have e0 : ptrA (capA st s z0) = ptrA (capA st s y0) := by
        have : baseA (capA st s z0) = baseA (capA st s y0) := by rw [← bz, this, hb]
        unfold baseA at this; exact UScalar.eq_of_val_eq this
      exact h.1 y0 hy0 z0 hz0 fy0 kz0 e0
    · have hz' : baseA (capA st s' z) = baseA (capA st s' y) := by unfold baseA; rw [e]
      by_cases hb : baseA (capA st s y0) = baseA (capA st s' y)
      · have e0 : ptrA (capA st s z0) = ptrA (capA st s y0) := by
          have : baseA (capA st s z0) = baseA (capA st s y0) := by rw [← bz, hz', hb]
          unfold baseA at this; exact UScalar.eq_of_val_eq this
        exact h.1 y0 hy0 z0 hz0 fy0 kz0 e0
      · refine h.2.1 y0 hy0 z0 hz0 fy0 kz0 ⟨?_, ?_⟩
        · rw [← bz, hz']; omega
        · rw [← bz, hz']; omega
  · obtain ⟨y0, hy0, z0, hz0, fy0, kz0, bz, hr⟩ := key y hy z hz fy kz
    intro ⟨c1, c2⟩
    rcases hr with ⟨hb, ht⟩ | ⟨r1, r2, r3⟩
    · exact h.2.1 y0 hy0 z0 hz0 fy0 kz0 ⟨by rw [← hb, ← bz]; exact c1, by rw [← ht, ← bz]; exact c2⟩
    · have hne : baseA (capA st s y0) ≤ baseA (capA st s' y) := r1
      rcases Nat.lt_or_ge (baseA (capA st s y0)) (baseA (capA st s z0)) with hl | hg
      · exact h.2.1 y0 hy0 z0 hz0 fy0 kz0 ⟨hl, by rw [← bz]; omega⟩
      · -- the range key's base is the source's base: excluded by the base clause
        have hz1 : baseA (capA st s z0) = baseA (capA st s y0) := by rw [← bz]; omega
        have e0 : ptrA (capA st s z0) = ptrA (capA st s y0) := by
          unfold baseA at hz1; exact UScalar.eq_of_val_eq hz1
        exact h.1 y0 hy0 z0 hz0 fy0 kz0 e0

theorem UserFrSpecA.derivA {H : Heap} {σ σ' : Fl4SpecA64.State Unit}
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : UserFrSpecA st H OS s σ) : UserFrSpecA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc
  obtain ⟨v, hv, d⟩ := F.src hy hc (by simp)
  rcases d.frame_back rfl with ⟨r0, m0, e0, a0, v0, e⟩ | ⟨-, hsz, p0, sz0, r0, m0, e0, a0, v0, k, hc0, hp, hk⟩
  · obtain ⟨b, pg, hb, hk, h1, h2⟩ := h v hv p size r0 m0 e0 a0 v0 e
    exact ⟨b, pg, hb, dp _ _ _ hk, h1, h2⟩
  · subst hsz
    obtain ⟨b, pg, hb, hk', h1, h2⟩ := h v hv p0 sz0 r0 m0 e0 a0 v0 hc0
    obtain ⟨bits0, hb0⟩ := frameBits_ex sz0
    obtain ⟨hk1, -⟩ := hk bits0 hb0
    have e0' := pageBits_frameSizeA sz0 bits0 hb0
    have e1' : Fl4SpecA64.pageBitsForSize (frameSizeOfA .Small) = 12 := by
      first | rfl | (simp [frameSizeOfA, Fl4SpecA64.pageBitsForSize]; rfl) | simp [frameSizeOfA, Fl4SpecA64.pageBitsForSize]
    rw [e0'] at h2
    rw [e1']
    have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
    rw [e12]
    exact ⟨b, pg, hb, dp _ _ _ hk', by omega, by omega⟩

theorem DevFrDisjA.derivA {H : Heap} {σ σ' : Fl4SpecA64.State Unit}
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : DevFrDisjA st H OS s σ) : DevFrDisjA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc k hk
  obtain ⟨v, hv, d⟩ := F.src hy hc (by simp)
  rcases d.frame_back rfl with ⟨r0, m0, e0, a0, v0, e⟩ | ⟨hdv, -⟩
  · obtain ⟨h1, dev, pg, h2⟩ := h v hv p size r0 m0 e0 a0 v0 e k hk
    exact ⟨h1, dev, pg, dp _ _ _ h2⟩
  · cases hdv

theorem FrThA.derivA {th th' : TypedHeapA} (thE : ∀ p z, th p = some (.other z) → th' p = some (.other z))
    (h : FrThA st th OS s) : FrThA st th' OS s' := fun y hy p size rights x1 x2 x3 x4 bits hc hb => by
  obtain ⟨v, hv, d⟩ := F.src hy hc (by simp)
  rcases d.frame_back rfl with ⟨r0, m0, e0, a0, v0, e⟩ | ⟨-, hsz, p0, sz0, r0, m0, e0, a0, v0, k, hc0, hp, hk⟩
  · obtain ⟨b0, len, hb0, g1, g2⟩ := h v hv p size r0 m0 e0 a0 v0 bits e hb
    exact ⟨b0, len, thE _ _ hb0, g1, g2⟩
  · subst hsz
    obtain ⟨bits0, hb0⟩ := frameBits_ex sz0
    obtain ⟨hk1, -⟩ := hk bits0 hb0
    obtain ⟨b0, len, hb1, g1, g2⟩ := h v hv p0 sz0 r0 m0 e0 a0 v0 bits0 hc0 hb0
    have e12 := smallBits hb
    have e12' : (2 : Nat) ^ 12 = 4096 := by norm_num
    refine ⟨b0, len, thE _ _ hb1, by omega, ?_⟩
    rw [e12, e12']
    omega

theorem SpecZeroFreeA.derivA {σ σ' : Fl4SpecA64.State Unit}
    (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (h : SpecZeroFreeA st OS s σ) :
    SpecZeroFreeA st OS s' σ' := fun a hf => by rw [um]; exact h a (UtFreeA.derivBack F hf)

theorem DeadA.derivBack {k : DKindA} {p : U64} (hd : DeadA st OS k s' p) : DeadA st OS k s p := fun v hv hn => by
  rcases F.fwd v hv with e | ⟨u, hu, d⟩
  · exact not_namesD_nullA k p (e ▸ hn)
  · exact hd u hu (d.names hn)

theorem DeadExtA.derivA {Z Z' : XSetsA} {Rp : Set U64} {stack : U64 → List U64} {σ σ' : Fl4SpecA64.State Unit}
    (HS : SpecSlotA σ σ') (eV : Z'.V = Z.V) (eC : Z'.C = Z.C) (eT : Z'.T = Z.T)
    (tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (vw : ∀ v ∈ Z.V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)) (h : DeadExtA st Z OS Rp stack s σ) :
    DeadExtA st Z' OS Rp stack s' σ' where
  vcpu := fun v hv hd x hx => by
    rw [eV] at hv
    refine h.vcpu v hv (DeadA.derivBack F hd) x ?_
    exact HS.back hx (fun _ _ e => by cases e) (fun _ e => by cases e)
  reply := fun r hr hd c hc => by
    rw [eC] at hc
    exact h.reply r hr (DeadA.derivBack F hd) c hc
  asid := fun i p hi hd => h.asid i p (by rw [← HS.asid]; exact hi) (DeadA.derivBack F hd)
  tvcpu := fun t ht hd => by
    rw [eT] at ht
    rw [tw t ht]
    exact h.tvcpu t ht (DeadA.derivBack F hd)
  vcDeadRun := fun v hv hd => by
    rw [eV] at hv
    rw [vw v hv]
    exact h.vcDeadRun v hv (DeadA.derivBack F hd)
  replyTcb := fun r hr hd x hx =>
    h.replyTcb r hr (DeadA.derivBack F hd) x (HS.back hx (fun _ _ e => by cases e) (fun _ e => by cases e))

/-- **J3 across a derivation.** The new CDT edges and original flags are old ones or sit at slots of existing
objects. -/
theorem SpecFreeA.derivA {σ σ' : Fl4SpecA64.State Unit} (HS : SpecSlotA σ σ')
    (hcdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ'.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (h : SpecFreeA st OS s σ) : SpecFreeA st OS s' σ' := by
  have heap : ∀ p : U64, UtFreeA st OS s (fun _ => True) p.val → ∀ q, σ.kheap q ≠ none → q ≠ specPtr p :=
    fun p hf q hq e => hq (e ▸ h.heap p hf)
  refine ⟨fun p hf => ?_, fun x y hx p hf => ?_, fun x hx p hf => ?_⟩
  · have e := h.heap p (UtFreeA.derivBack F hf)
    rcases HS.kh (specPtr p) with e' | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
    · rw [e', e]
    · rw [e] at e1; cases e1
    · rw [e] at e1; cases e1
  · have hf0 := UtFreeA.derivBack F hf
    have key : ∀ sl, sl = x ∨ sl = y → sl.1 ≠ specPtr p := fun sl hsl => by
      rcases hcdt x y hx sl hsl with hk | ⟨x0, y0, e, rfl | rfl⟩
      · exact heap p hf0 _ hk
      · exact (h.cdt _ _ e p hf0).1
      · exact (h.cdt _ _ e p hf0).2
    exact ⟨key x (Or.inl rfl), key y (Or.inr rfl)⟩
  · have hf0 := UtFreeA.derivBack F hf
    rcases horig x hx with hk | e
    · exact heap p hf0 _ hk
    · exact h.orig x e p hf0

end keep

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 2000000 in
/-- **`of_capDerivFhA` with the tracked-buffer set changing from `Bf` to `Bf'`** (`of_slotWBfA`). -/
theorem JStage3A.of_capDerivBfA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {Bf' : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S}
    {Rj : Set U64 → JSlotA S} {s s' : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {G' : MdbGhostA} (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (F : CapsFromA st OS s s')
    (HS : SpecSlotA σ σ') (W : WfKeepA σ σ') (hms : σ'.machineState = σ.machineState)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (hcdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ'.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (hsc : ∀ sl a, specCapAtA σ' sl = some a → (∃ sl0, specCapAtA σ sl0 = some a) ∨ NoIdleCapV m n a)
    (hvt : IdleSlotNewA σ σ' m n)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (fhOK' : ∀ t ∈ Z.T, NullOrEp H (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh' : VfhA st Z.T s')
    (symL : SymL st H Z.Cs s')
    (sysl : SysL st H Z.Cs OS ia ie s')
    (jx : JAtZAX (L := L) AR { Z with G := G' } s' a σ' m)
    (sinv : SInvXA σ' m n)
    (ep' : EpStateRel Z.T E Rp Bf' (L.mem s) σ) (iplaced' : IPlacedA N Z.T E Rp Bf')
    (ipcPlace' : IpcSchedPlacementA Z.th N E Rp Bf')
    (bufVs' : ∀ b, BufW Bf' b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b) (bfSpec' : ∀ bp ∈ Bf', bp.2 = specPtr bp.1)
    (bufCover : BufCover st Z.T Bf' s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (unmPt : UnmPtSpecA st { Z with G := G' } m OS s' σ')
    (bufOff : BufOffA st { Z with G := G' } OS s' Bf')
    (j5 : J5 { Z with G := G' } H OS s' σ' m)
    (j7 : J7A st Rj { Z with G := G' } H OS s' σ' m) :
    JStage3A st AR { Z with G := G' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf' stack κ n J5 (J7A st Rj) s' a σ' m := by
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hH := J.sys.ent.heap
  have wA : WritesIn st s s' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) :=
    ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have twH : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    fld t ht 3664#u64 (by simp) (by simp) (by simp)
  have tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    twH t (by rw [J.tcbs]; exact ht)
  have um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [hms]
  have dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)) :=
    fun p dev pg h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have sidle : SIdleA σ' m n := by
    refine J.sidle.slotA HS (fun sl a h => ?_) hvt
    rcases hsc sl a h with ⟨sl0, h0⟩ | h1
    · refine Or.inr ⟨fun c hc e => ?_, fun b e => ?_, (J.sidle.f6 sl0).2.2 a h0⟩
      · exact (J.sidle.f6 sl0).1 c hc (e ▸ h0)
      · exact (J.sidle.f6 sl0).2.1 b (e ▸ h0)
    · exact Or.inr h1
  -- a new cap of a kind derivation does not change is the cap of an old typed slot
  have old : ∀ u, IsSlotA Z.th u → ∀ e : capability.Cap, FixedCapA e → e ≠ .Null → capA st s' u = e →
      ∃ v, IsSlotA Z.th v ∧ capA st s v = e := fun u hu e he hn hc => by
    obtain ⟨v, hv, h⟩ := F.fixed (hsub u hu) he hn hc
    refine ⟨v, ?_, h⟩
    by_contra hv'
    exact hn (h.symm.trans (hnul v hv hv'))
  have zwf2 : DelInvA st Z.th s' := fun y hy p zt k h => by
    obtain ⟨v, hv, e⟩ := old y hy (.Zombie p zt k) trivial (by simp) h
    exact J.zwf v hv p zt k e
  have fh2 := fhOK'
  have pt2 : PtCapInA { Z with G := G' } (L.mem s') := fun y hy p a v h => by
    obtain ⟨u, hu, e⟩ := old y hy (.PageTable p true a v) trivial (by simp) h
    exact J.ptCapIn u hu p a v e
  exact JStage3A.of_slotWBfA (ep' := ep') (iplaced' := iplaced') (ipcPlace' := ipcPlace') (bufVs' := bufVs')
    (bfSpec' := bfSpec') (symL := symL) (zwf := zwf2) (fhOK := fh2) (vfh := vfh') (ptCapIn := pt2) (G' := G') J w HS hms hoff sysl jx sinv
    (ObjAllocA.derivA F (fun _ _ h => h) J.objAlloc) (IdleAnchorOffA.derivA F J.idleAnchor)
    bufCover bufNative
    (DeadExtA.derivA F (Z := Z) (Z' := { Z with G := G' }) HS rfl rfl rfl tw
      (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl)))) J.deadExt)
    (SpecFreeA.derivA F HS hcdt horig J.specFree) (UtBlk39A.derivA F J.utBlk) unmPt
    (SpecZeroFreeA.derivA F um J.specZero) origLive nullOrig
    (FrBaseApartA.derivA F J.frBase) (DevFrDisjA.derivA F dp J.devFr) (FinCovA.ofWfA J.finCov HS W)
    (ZombieTcbNoVcpuA.derivA F J.zombieTcb twH J.zombieNoVcpu) (ZombieTcbTA.derivA F J.zombieTcb) bufOff
    (UtZombieA.derivA F J.zombieBnd)
    (DevUtOffA.derivA F (Z := Z) (Z' := { Z with G := G' }) w.1 (fun _ _ h => h) rfl J.devUtOff)
    sidle (CapTyA.derivA F J.capTy)
    (J.vcRun.keepA tw (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl))))
      (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (hoff _ (.vcpu v _ hv (Or.inl rfl))))
      (fun t ht => fld t (by rw [J.tcbs]; exact ht) 3672#u64 (by simp) (by simp) (by simp)))
    (J.vcSym1.keepA J.vcRun tw fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (hoff _ (.vcpu v _ hv (Or.inl rfl))))
    (J.vcSym2.keepA J.vcRun (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl))))
      (fun t ht => fld t (by rw [J.tcbs]; exact ht) 3672#u64 (by simp) (by simp) (by simp)))
    (UtWinCapA.derivA F J.utWin) (DevWinCapA.derivA F J.devWin) (UserFrSpecA.derivA F dp J.userFr) (FrThA.derivA F (fun _ _ e => e) J.frTh)
    j5 j7

/-- **`JStage3A` across slot writes whose caps are derived from old caps** (module docstring), with the fault-handler
words' validity as a hypothesis instead of their being kept (`of_capDerivA` is the wrapper that keeps them). -/
theorem JStage3A.of_capDerivFhA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {G' : MdbGhostA} (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (F : CapsFromA st OS s s')
    (HS : SpecSlotA σ σ') (W : WfKeepA σ σ') (hms : σ'.machineState = σ.machineState)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (hcdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ'.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (hsc : ∀ sl a, specCapAtA σ' sl = some a → (∃ sl0, specCapAtA σ sl0 = some a) ∨ NoIdleCapV m n a)
    (hvt : IdleSlotNewA σ σ' m n)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (fhOK' : ∀ t ∈ Z.T, NullOrEp H (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh' : VfhA st Z.T s')
    (symL : SymL st H Z.Cs s')
    (sysl : SysL st H Z.Cs OS ia ie s')
    (jx : JAtZAX (L := L) AR { Z with G := G' } s' a σ' m)
    (sinv : SInvXA σ' m n)
    (bufCover : BufCover st Z.T Bf s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (unmPt : UnmPtSpecA st { Z with G := G' } m OS s' σ')
    (bufOff : BufOffA st { Z with G := G' } OS s' Bf)
    (j5 : J5 { Z with G := G' } H OS s' σ' m)
    (j7 : J7A st Rj { Z with G := G' } H OS s' σ' m) :
    JStage3A st AR { Z with G := G' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s' a σ' m :=
  JStage3A.of_capDerivBfA J (w := w) (F := F) (HS := HS) (W := W) (hms := hms) (hoff := hoff) (hal := hal)
    (hcdt := hcdt) (horig := horig) (origLive := origLive) (nullOrig := nullOrig) (hsc := hsc) (hvt := hvt)
    (hsub := hsub) (hnul := hnul) (fhOK' := fhOK') (vfh' := vfh') (symL := symL) (sysl := sysl) (jx := jx) (sinv := sinv)
    (ep' := J.ep) (iplaced' := J.iplaced) (ipcPlace' := J.ipcPlace) (bufVs' := J.bufVs) (bfSpec' := J.bfSpec)
    (bufCover := bufCover) (bufNative := bufNative) (unmPt := unmPt) (bufOff := bufOff) (j5 := j5) (j7 := j7)

/-- **`JStage3A` across slot writes whose caps are derived from old caps** (module docstring). -/
theorem JStage3A.of_capDerivA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {G' : MdbGhostA} (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (F : CapsFromA st OS s s')
    (HS : SpecSlotA σ σ') (W : WfKeepA σ σ') (hms : σ'.machineState = σ.machineState)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (hcdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ'.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (hsc : ∀ sl a, specCapAtA σ' sl = some a → (∃ sl0, specCapAtA σ sl0 = some a) ∨ NoIdleCapV m n a)
    (hvt : IdleSlotNewA σ σ' m n)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hfh : ∀ t ∈ Z.T, capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))
    (htmo : ∀ t ∈ Z.T, capA st s' (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))
    (symL : SymL st H Z.Cs s')
    (sysl : SysL st H Z.Cs OS ia ie s')
    (jx : JAtZAX (L := L) AR { Z with G := G' } s' a σ' m)
    (sinv : SInvXA σ' m n)
    (bufCover : BufCover st Z.T Bf s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (unmPt : UnmPtSpecA st { Z with G := G' } m OS s' σ')
    (bufOff : BufOffA st { Z with G := G' } OS s' Bf)
    (j5 : J5 { Z with G := G' } H OS s' σ' m)
    (j7 : J7A st Rj { Z with G := G' } H OS s' σ' m) :
    JStage3A st AR { Z with G := G' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s' a σ' m :=
  JStage3A.of_capDerivFhA J w F HS W hms hoff hal hcdt horig origLive nullOrig hsc hvt hsub hnul
    (fun t ht => by rw [hfh t ht]; exact J.fhOK t ht)
    (fun t ht => ⟨by rw [hfh t ht]; exact (J.vfh t ht).1, by rw [htmo t ht]; exact (J.vfh t ht).2⟩) symL sysl jx sinv bufCover bufNative unmPt bufOff j5 j7

end

end

end Fl4ProofsA64.P3
