/-
P3 (AArch64, Stage 6 `dev`, D2): **fresh device caps** and the cap-reading keeps of `JStage3A` across a device Retype.

A device Retype writes a fresh cap (a device Untyped with free index `0`, or a device Frame) into each destination slot.
That cap is not derived from an old cap (`DerivA`), so `CapsFromA` (`P3/Stage3CapDerivA`, not edited) does not apply.
`FreshDevA` is the sibling relation: the new cap's range lies in the free part `[q + fi, q + 2^b)` of a device Untyped
cap held in some `OS` slot of the old state. `CapsFromDevA` relates the two states' slot caps (every new cap is null,
derived from an old one, or fresh), and each cap-reading field of `JStage3A` gets a `*.devNewA` keep lemma from it, in
the style of the `*.derivA` family. The fresh case of each field comes from the parent's old facts and the
containment of the new range in the parent's range.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapDerivA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {s s' : S}

variable (st) in
/-- **A range in the free part of a device Untyped** of an `OS` slot of `s`. -/
def FreshRegA (OS : Set U64) (s : S) (base : U64) (len : Nat) : Prop :=
  ∃ u ∈ OS, ∃ q b fi : U64, capA st s u = .Untyped q b fi true ∧ q.val + fi.val ≤ base.val ∧
    base.val + len ≤ q.val + 2 ^ b.val

variable (st) in
/-- **A fresh device cap** (module docstring): a device Untyped with free index `0` or a device Frame whose range
lies in the free part of a device Untyped of `s`. -/
def FreshDevA (OS : Set U64) (s : S) (d : capability.Cap) : Prop :=
  (∃ q b : U64, d = .Untyped q b 0#u64 true ∧ FreshRegA st OS s q (2 ^ b.val)) ∨
    (∃ p sz r m e a v, d = .Frame p sz r true m e a v ∧
      ∀ bits : U64, capability.FrameSize.bits sz = ok bits → FreshRegA st OS s p (2 ^ bits.val))

theorem FreshDevA.not_fixed {e : capability.Cap} (h : FreshDevA st OS s e) : ¬ FixedCapA e := by
  rcases h with ⟨q, b, rfl, -⟩ | ⟨p, sz, r, m, e', a, v, rfl, -⟩ <;> simp [FixedCapA]

variable (st) in
/-- **The slot caps of `s'` are derived from, or fresh against, those of `s`** (module docstring). -/
structure CapsFromDevA (OS : Set U64) (s s' : S) : Prop where
  back : ∀ u ∈ OS, capA st s' u = .Null ∨ (∃ v ∈ OS, DerivA (capA st s' u) (capA st s v)) ∨
    FreshDevA st OS s (capA st s' u)
  fwd : ∀ v ∈ OS, capA st s v = .Null ∨ ∃ u ∈ OS, DerivA (capA st s' u) (capA st s v)

variable (F : CapsFromDevA st OS s s')
include F

theorem CapsFromDevA.src {u : U64} (hu : u ∈ OS) {e : capability.Cap} (hc : capA st s' u = e) (hn : e ≠ .Null) :
    (∃ v ∈ OS, DerivA e (capA st s v)) ∨ FreshDevA st OS s e := by
  rcases F.back u hu with h | ⟨v, hv, h⟩ | h
  · exact absurd (hc.symm.trans h) hn
  · exact Or.inl ⟨v, hv, hc ▸ h⟩
  · exact Or.inr (hc ▸ h)

/-- A new cap of a kind that derivation and freshness do not produce is an old cap. -/
theorem CapsFromDevA.fixed {u : U64} (hu : u ∈ OS) {e : capability.Cap} (he : FixedCapA e) (hn : e ≠ .Null)
    (hc : capA st s' u = e) : ∃ v ∈ OS, capA st s v = e := by
  rcases F.src hu hc hn with ⟨v, hv, h⟩ | h
  · exact ⟨v, hv, h.back_eq he rfl⟩
  · exact absurd he h.not_fixed

/-- A new Untyped cap is an old one with a smaller or equal free index, or a fresh device one. -/
theorem CapsFromDevA.untyped {u : U64} (hu : u ∈ OS) {q b fi : U64} {d : Bool}
    (hc : capA st s' u = .Untyped q b fi d) :
    (∃ v ∈ OS, ∃ fi0 : U64, capA st s v = .Untyped q b fi0 d ∧ fi0.val ≤ fi.val) ∨
      (d = true ∧ fi = 0#u64 ∧ FreshRegA st OS s q (2 ^ b.val)) := by
  rcases F.src hu hc (by simp) with ⟨v, hv, h⟩ | h
  · obtain ⟨fi0, e, le⟩ := h.ut_back rfl
    exact Or.inl ⟨v, hv, fi0, e, le⟩
  · rcases h with ⟨q', b', e, hr⟩ | ⟨p, sz, r, m, e', a, v, e, -⟩
    · injection e with e1 e2 e3 e4
      subst e1 e2 e3 e4
      exact Or.inr ⟨rfl, rfl, hr⟩
    · cases e

/-- A new non-device Frame cap is derived from an old cap. -/
theorem CapsFromDevA.frameNd {u : U64} (hu : u ∈ OS) {p : U64} {sz : capability.FrameSize} {r : U64}
    {m e : Bool} {a v : U64} (hc : capA st s' u = .Frame p sz r false m e a v) :
    ∃ w ∈ OS, DerivA (.Frame p sz r false m e a v) (capA st s w) := by
  rcases F.src hu hc (by simp) with h | ⟨q, b, e', -⟩ | ⟨p', sz', r', m', e', a', v', e'', -⟩
  · exact h
  · cases e'
  · injection e'' with e1 e2 e3 e4
    cases e4

/-- A new device Frame cap is derived from an old cap or fresh. -/
theorem CapsFromDevA.frameDv {u : U64} (hu : u ∈ OS) {p : U64} {sz : capability.FrameSize} {r : U64}
    {m e : Bool} {a v : U64} (hc : capA st s' u = .Frame p sz r true m e a v) :
    (∃ w ∈ OS, ∃ r0 m0 e0 a0 v0, capA st s w = .Frame p sz r0 true m0 e0 a0 v0) ∨
      ∀ bits : U64, capability.FrameSize.bits sz = ok bits → FreshRegA st OS s p (2 ^ bits.val) := by
  rcases F.src hu hc (by simp) with ⟨w, hw, d⟩ | ⟨q, b, e', -⟩ | ⟨p', sz', r', m', e', a', v', e'', hb⟩
  · rcases d.frame_back rfl with ⟨r0, m0, e0, a0, v0, e1⟩ | ⟨hdv, -⟩
    · exact Or.inl ⟨w, hw, r0, m0, e0, a0, v0, e1⟩
    · cases hdv
  · cases e'
  · injection e'' with e1 e2 e3 e4 e5 e6 e7 e8
    subst e1 e2
    exact Or.inr hb

theorem UtFreeA.devNewBack {dev : Bool → Prop} {a : Nat} (hf : UtFreeA st OS s' dev a) :
    UtFreeA st OS s dev a := by
  obtain ⟨u, hu, q, b, fi, d, hc, hd, h1, h2⟩ := hf
  rcases F.untyped hu hc with ⟨v, hv, fi0, e, le⟩ | ⟨hdt, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
  · exact ⟨v, hv, q, b, fi0, d, e, hd, by omega, h2⟩
  · subst hdt
    have : fi.val = 0 := by rw [hfi]; rfl
    exact ⟨w, hw, q0, b0, fi0, true, hcw, hd, by omega, by omega⟩


theorem ObjAllocA.devNewA {Z Z' : XSetsA} {H : Heap} {ia ie : Nat}
    (hJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes)
    (hD : DevUtOffA st Z H OS ia ie s) (o : ObjAllocA (st := st) Z H OS s) :
    ObjAllocA (st := st) Z' H OS s' := fun p bytes hp u hu q b fi d hc => by
  rcases F.untyped hu hc with ⟨v, hv, fi0, e, le⟩ | ⟨hdt, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
  · rcases o p bytes (hJ p bytes hp) v hv q b fi0 d e with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, by omega⟩)
  · rcases hD.obj w hw q0 b0 fi0 hcw p bytes (hJ p bytes hp) with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

theorem IdleAnchorOffA.devNewA (o : IdleAnchorOffA (st := st) OS s) : IdleAnchorOffA (st := st) OS s' :=
  fun u hu q b fi d hc => by
    rcases F.untyped hu hc with ⟨v, hv, fi0, e, -⟩ | ⟨hdt, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
    · exact o v hv q b fi0 d e
    · rcases o w hw q0 b0 fi0 true hcw with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

theorem UtBlk39A.devNewA (o : UtBlk39A st OS s) : UtBlk39A st OS s' := fun u hu q b fi d hc => by
  rcases F.untyped hu hc with ⟨v, hv, fi0, e, -⟩ | ⟨hdt, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
  · exact o v hv q b fi0 d e
  · have hb0 := o w hw q0 b0 fi0 true hcw
    by_contra hcon
    have : 2 ^ b0.val < 2 ^ b.val := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

theorem UtWinCapA.devNewA (o : UtWinCapA st OS s) : UtWinCapA st OS s' := fun u hu p sb fi hc => by
  rcases F.untyped hu hc with ⟨v, hv, fi0, e, -⟩ | ⟨hdt, -⟩
  · exact o v hv p sb fi0 e
  · exact absurd hdt (by simp)

theorem DevWinCapA.devNewA (o : DevWinCapA st OS s) : DevWinCapA st OS s' := fun u hu =>
  ⟨fun q b fi hc => by
    rcases F.untyped hu hc with ⟨v, hv, fi0, e, -⟩ | ⟨-, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
    · exact (o v hv).1 q b fi0 e
    · have := (o w hw).1 q0 b0 fi0 hcw
      omega,
   fun p sz r m e a v hc bits hb => by
    rcases F.frameDv hu hc with ⟨w, hw, r0, m0, e0, a0, v0, e1⟩ | hf
    · exact (o w hw).2 p sz r0 m0 e0 a0 v0 e1 bits hb
    · obtain ⟨w, hw, q0, b0, fi0, hcw, h3, h4⟩ := hf bits hb
      have := (o w hw).1 q0 b0 fi0 hcw
      omega⟩

theorem UtZombieA.devNewA (o : UtZombieA st OS s) : UtZombieA st OS s' := fun u hu p t n hc => by
  obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Zombie p t n) trivial (by simp) hc
  exact o v hv p t n e

theorem ZombieTcbTA.devNewA {H : Heap} (o : ZombieTcbTA st H OS s) : ZombieTcbTA st H OS s' :=
  fun u hu p n hc => by
    obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Zombie p capability.ZOMBIE_TCB n) trivial (by simp) hc
    exact o v hv p n e

theorem ZombieTcbNoVcpuA.devNewA {H : Heap} (hT : ZombieTcbTA st H OS s)
    (w : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (o : ZombieTcbNoVcpuA st OS s) : ZombieTcbNoVcpuA st OS s' := fun u hu p n hc => by
  obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Zombie p capability.ZOMBIE_TCB n) trivial (by simp) hc
  rw [w p (hT v hv p n e)]
  exact o v hv p n e

theorem CapTyA.devNewA {H : Heap} (h : CapTyA st H OS s) : CapTyA st H OS s' := fun u hu => by
  have none_ : ∀ c : capability.Cap, (∀ p b x y z w, c ≠ .Endpoint p b x y z w) →
      (∀ p b x y, c ≠ .Notification p b x y) → (∀ p g, c ≠ .Reply p g) → (∀ p sz, c ≠ .SchedContext p sz) →
      (∀ cpu, c ≠ .SchedControl cpu) → CapKindA H c := fun c h1 h2 h3 h4 h5 =>
    ⟨fun p b x y z w e => absurd e (h1 p b x y z w), fun p b x y e => absurd e (h2 p b x y),
      fun p g e => absurd e (h3 p g), fun p sz e => absurd e (h4 p sz), fun cpu e => absurd e (h5 cpu)⟩
  rcases F.back u hu with e | ⟨v, hv, d⟩ | fr
  · rw [e]
    exact none_ _ (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  · exact CapKindA.derivA d (h v hv)
  · rcases fr with ⟨q, b, e, -⟩ | ⟨p, sz, r, m, e', a, v, e, -⟩ <;> rw [e] <;>
      exact none_ _ (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)

theorem DevUtOffA.devNewA {Z Z' : XSetsA} {H : Heap} {ia ie : Nat} (hk : L.ksb s' = L.ksb s)
    (eJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes) (eC : Z'.Cs = Z.Cs)
    (h : DevUtOffA st Z H OS ia ie s) : DevUtOffA st Z' H OS ia ie s' := by
  have hnb : ∀ c, L.nodeBase s' c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hk]
  have reg : ∀ {q0 b0 q b : U64}, RegionOffNodes st Z.Cs s q0.val (q0.val + 2 ^ b0.val) →
      q0.val ≤ q.val → q.val + 2 ^ b.val ≤ q0.val + 2 ^ b0.val →
      RegionOffNodes st Z'.Cs s' q.val (q.val + 2 ^ b.val) := fun {q0 b0 q b} r h1 h2 => by
    unfold RegionOffNodes at r ⊢
    rw [eC, hk]
    exact ⟨fun c hcs => by rw [hnb c]; rcases r.1 c hcs with g | g <;> [exact Or.inl (by omega); exact Or.inr (by omega)],
      by rcases r.2 with g | g <;> [exact Or.inl (by omega); exact Or.inr (by omega)]⟩
  refine ⟨fun u hu q b fi hc p bytes hj => ?_, fun u hu q b fi hc => ?_, fun u hu q b fi hc => ?_,
    fun u hu q b fi hc v hv q' b' fi' hc' => ?_⟩
  · rcases F.untyped hu hc with ⟨u0, hu0, fi0, e, -⟩ | ⟨-, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
    · exact h.obj u0 hu0 q b fi0 e p bytes (eJ p bytes hj)
    · rcases h.obj w hw q0 b0 fi0 hcw p bytes (eJ p bytes hj) with g | g
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · rcases F.untyped hu hc with ⟨u0, hu0, fi0, e, -⟩ | ⟨-, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
    · exact reg (h.ks u0 hu0 q b fi0 e) (le_refl _) (le_refl _)
    · exact reg (h.ks w hw q0 b0 fi0 hcw) (by omega) (by omega)
  · rcases F.untyped hu hc with ⟨u0, hu0, fi0, e, -⟩ | ⟨-, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
    · exact h.idle u0 hu0 q b fi0 e
    · rcases h.idle w hw q0 b0 fi0 hcw with g | g
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · rcases F.untyped hv hc' with ⟨v0, hv0, fi1, e', -⟩ | ⟨hdt, -⟩
    · rcases F.untyped hu hc with ⟨u0, hu0, fi0, e, -⟩ | ⟨-, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
      · exact h.sep u0 hu0 q b fi0 e v0 hv0 q' b' fi1 e'
      · rcases h.sep w hw q0 b0 fi0 hcw v0 hv0 q' b' fi1 e' with g | g
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    · exact absurd hdt (by simp)

theorem SpecZeroFreeA.devNewA {σ σ' : Fl4SpecA64.State Unit}
    (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (h : SpecZeroFreeA st OS s σ) :
    SpecZeroFreeA st OS s' σ' := fun a hf => by rw [um]; exact h a (UtFreeA.devNewBack F hf)

theorem DeadA.devNewBack {k : DKindA} {p : U64} (hd : DeadA st OS k s' p) : DeadA st OS k s p := fun v hv hn => by
  rcases F.fwd v hv with e | ⟨u, hu, d⟩
  · exact not_namesD_nullA k p (e ▸ hn)
  · exact hd u hu (d.names hn)

theorem DeadExtA.devNewA {Z Z' : XSetsA} {Rp : Set U64} {stack : U64 → List U64} {σ σ' : Fl4SpecA64.State Unit}
    (HS : SpecSlotA σ σ') (eV : Z'.V = Z.V) (eC : Z'.C = Z.C) (eT : Z'.T = Z.T)
    (tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (vw : ∀ v ∈ Z.V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)) (h : DeadExtA st Z OS Rp stack s σ) :
    DeadExtA st Z' OS Rp stack s' σ' where
  vcpu := fun v hv hd x hx => by
    rw [eV] at hv
    refine h.vcpu v hv (DeadA.devNewBack F hd) x ?_
    exact HS.back hx (fun _ _ e => by cases e) (fun _ e => by cases e)
  reply := fun r hr hd c hc => by
    rw [eC] at hc
    exact h.reply r hr (DeadA.devNewBack F hd) c hc
  asid := fun i p hi hd => h.asid i p (by rw [← HS.asid]; exact hi) (DeadA.devNewBack F hd)
  tvcpu := fun t ht hd => by
    rw [eT] at ht
    rw [tw t ht]
    exact h.tvcpu t ht (DeadA.devNewBack F hd)
  vcDeadRun := fun v hv hd => by
    rw [eV] at hv
    rw [vw v hv]
    exact h.vcDeadRun v hv (DeadA.devNewBack F hd)
  replyTcb := fun r hr hd x hx =>
    h.replyTcb r hr (DeadA.devNewBack F hd) x (HS.back hx (fun _ _ e => by cases e) (fun _ e => by cases e))

theorem UserFrSpecA.devNewA {H : Heap} {σ σ' : Fl4SpecA64.State Unit}
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : UserFrSpecA st H OS s σ) : UserFrSpecA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc
  obtain ⟨v, hv, d⟩ := F.frameNd hy hc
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

theorem FrThA.devNewA {th th' : TypedHeapA} (thE : ∀ p z, th p = some (.other z) → th' p = some (.other z))
    (h : FrThA st th OS s) : FrThA st th' OS s' := fun y hy p size rights x1 x2 x3 x4 bits hc hb => by
  obtain ⟨v, hv, d⟩ := F.frameNd hy hc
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

theorem SpecFreeA.devNewA {σ σ' : Fl4SpecA64.State Unit} (HS : SpecSlotA σ σ')
    (hcdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ'.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (h : SpecFreeA st OS s σ) : SpecFreeA st OS s' σ' := by
  have heap : ∀ p : U64, UtFreeA st OS s (fun _ => True) p.val → ∀ q, σ.kheap q ≠ none → q ≠ specPtr p :=
    fun p hf q hq e => hq (e ▸ h.heap p hf)
  refine ⟨fun p hf => ?_, fun x y hx p hf => ?_, fun x hx p hf => ?_⟩
  · have e := h.heap p (UtFreeA.devNewBack F hf)
    rcases HS.kh (specPtr p) with e' | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
    · rw [e', e]
    · rw [e] at e1; cases e1
    · rw [e] at e1; cases e1
  · have hf0 := UtFreeA.devNewBack F hf
    have key : ∀ sl, sl = x ∨ sl = y → sl.1 ≠ specPtr p := fun sl hsl => by
      rcases hcdt x y hx sl hsl with hk | ⟨x0, y0, e, rfl | rfl⟩
      · exact heap p hf0 _ hk
      · exact (h.cdt _ _ e p hf0).1
      · exact (h.cdt _ _ e p hf0).2
    exact ⟨key x (Or.inl rfl), key y (Or.inr rfl)⟩
  · have hf0 := UtFreeA.devNewBack F hf
    rcases horig x hx with hk | e
    · exact heap p hf0 _ hk
    · exact h.orig x e p hf0

theorem DevFrDisjA.devNewA {Z : XSetsA} {H : Heap} {ia ie : Nat} {σ σ' : Fl4SpecA64.State Unit}
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (hD : DevUtOffA st Z H OS ia ie s) (hH : ∀ p k, H p = some k → JointObjectA Z H p (2 ^ k.bits))
    (h : DevFrDisjA st H OS s σ) : DevFrDisjA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc k hk
  rcases F.frameDv hy hc with ⟨v, hv, r0, m0, e0, a0, v0, e⟩ | hf
  · obtain ⟨h1, dev, pg, h2⟩ := h v hv p size r0 m0 e0 a0 v0 e k hk
    exact ⟨h1, dev, pg, dp _ _ _ h2⟩
  · obtain ⟨bits, hb⟩ := frameBits_ex size
    obtain ⟨w, hw, q0, b0, fi0, hcw, h3, h4⟩ := hf bits hb
    have := hD.obj w hw q0 b0 fi0 hcw p _ (hH p k hk)
    have hpos : 0 < 2 ^ k.bits := Nat.two_pow_pos _
    have hp1 : 0 < 2 ^ bits.val := Nat.two_pow_pos _
    omega


end

end

end Fl4ProofsA64.P3
