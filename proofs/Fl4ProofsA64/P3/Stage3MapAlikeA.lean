/-
P3 (AArch64, merge line, D8 step 5 `of_capFrame`, part (i)): **the in-place single-slot cap class `MapAlikeA`** and
one generic keep lemma per cap-reading field of `JStage3A`.

An in-place write (frame map / unmap, page-table map / unmap, ASID assign, frame-cap update) replaces the cap at one
slot by a cap that differs only in the mapping data of a `Frame` / `PageTable` / `Pml4` / `Ept` / `HighVSpace` cap
(`MapAlikeA d c`: `d` for `c`; the object pointer, the size and, for a frame, the rights and device flag are kept).
Every other cap kind is *stable* (`StableCapA`): `d = e ↔ c = e` for a stable `e`. The fields that read only stable
caps (untyped, zombie, VCPU, reply, pool, thread namers) or only the pointer / shape are kept with one lemma each,
parameterised by `hM : ∀ u ∈ OS, MapAlikeA (capA s' u) (capA s u)`:

`ObjAllocA`, `IdleAnchorOffA`, `UtBlk39A`, `UtZombieA`, `ZombieTcbTA`, `ZombieTcbNoVcpuA`, `DevUtOffA`,
`FrBaseApartA`, `DevFrDisjA`, `SpecZeroFreeA`, `SpecFreeA`, `DeadExtA`; the MDB part of J5 (`MdbInvA` by shape).
The fields that read the mapped flag (`UnmPtSpecA`, `SchedPageA`, J7) are per arm.

Also `setCap_khA`: `set_cap` changes only `kheap` (so the CDT, the original-cap map and the machine state are kept).
No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapSlotA
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P1.MdbPtCapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "shpA" => Fl4ProofsA64.P1.W7.R.ST.shapeA

/-- **An in-place cap update** (module docstring): `MapAlikeA d c` is `d` for `c`. -/
inductive MapAlikeA : capability.Cap → capability.Cap → Prop
  | refl (c : capability.Cap) : MapAlikeA c c
  | frame (p : U64) (sz : capability.FrameSize) (r : U64) (dv m e : Bool) (a v : U64) (m' e' : Bool) (a' v' : U64) :
      MapAlikeA (.Frame p sz r dv m' e' a' v') (.Frame p sz r dv m e a v)
  | pt (p : U64) (m : Bool) (a v : U64) (m' : Bool) (a' v' : U64) :
      MapAlikeA (.PageTable p m' a' v') (.PageTable p m a v)
  | pml4 (p : U64) (m : Bool) (a : U64) (m' : Bool) (a' : U64) : MapAlikeA (.Pml4 p m' a') (.Pml4 p m a)
  | ept (p l : U64) (m : Bool) (a v : U64) (m' : Bool) (a' v' : U64) :
      MapAlikeA (.Ept p l m' a' v') (.Ept p l m a v)
  | hv (p : U64) (m : Bool) (a : U64) (m' : Bool) (a' : U64) : MapAlikeA (.HighVSpace p m' a') (.HighVSpace p m a)

/-- `BufPinA` across a step that keeps every `OS` cap up to its mapping data. -/
theorem BufPinA.keepM {S : Type} {st : machine.Store S} [L : Fl4ProofsA64.P1.LawfulStore st] {T OS : Set U64}
    {s s' : S} {b : U64} (h : BufPinA st T OS s b)
    (hk : ∀ u ∈ OS, MapAlikeA (Fl4ProofsA64.P1.W7.R.ST.capA st s' u) (Fl4ProofsA64.P1.W7.R.ST.capA st s u)) :
    BufPinA st T OS s' b :=
  h.keepF fun t ht hO ptr size rights x1 x2 x3 x4 e => ⟨ht, hO, by
    have m := hk _ hO
    rw [e] at m
    generalize Fl4ProofsA64.P1.W7.R.ST.capA st s' (sbWordA t) = c at m ⊢
    cases m <;> exact ⟨_, _, _, _, _, rfl⟩⟩

/-- The cap kinds an in-place update may change. -/
def StableCapA : capability.Cap → Prop
  | .Frame .. => False
  | .PageTable .. => False
  | .Pml4 .. => False
  | .Ept .. => False
  | .HighVSpace .. => False
  | _ => True

section alike
variable {d c : capability.Cap}

theorem MapAlikeA.shape (h : MapAlikeA d c) : shpA d = shpA c := by cases h <;> rfl

theorem MapAlikeA.shape3 (h : MapAlikeA d c) : Fl4ProofsA64.P3.shapeA d = Fl4ProofsA64.P3.shapeA c := by cases h <;> rfl

theorem MapAlikeA.isFr (h : MapAlikeA d c) : isFrA d = isFrA c := isFrA_of_shape h.shape

theorem MapAlikeA.ua (h : MapAlikeA d c) : UA d c :=
  UA.of_shapeA h.shape3 fun hu => by cases h <;> simp_all [isUtA]

theorem MapAlikeA.back_eq (h : MapAlikeA d c) {e : capability.Cap} (he : StableCapA e) (hd : d = e) : c = e := by
  cases h with
  | refl => exact hd
  | _ => subst hd; exact he.elim

theorem MapAlikeA.fwd_eq (h : MapAlikeA d c) {e : capability.Cap} (he : StableCapA e) (hc : c = e) : d = e := by
  cases h with
  | refl => exact hc
  | _ => subst hc; exact he.elim

/-- `CapTyA` across in-place cap writes: the four pointing kinds are untouched. -/
theorem CapKindA.mapA {H : Heap} (h : MapAlikeA d c) (k : CapKindA H c) : CapKindA H d :=
  ⟨fun p b x y z w e => k.1 p b x y z w (h.back_eq (e := .Endpoint p b x y z w) trivial e),
    fun p b x y e => k.2.1 p b x y (h.back_eq (e := .Notification p b x y) trivial e),
    fun p g e => k.2.2.1 p g (h.back_eq (e := .Reply p g) trivial e),
    fun p sz e => k.2.2.2.1 p sz (h.back_eq (e := .SchedContext p sz) trivial e),
    fun cpu e => k.2.2.2.2 cpu (h.back_eq (e := .SchedControl cpu) trivial e)⟩

theorem CapTyA.mapA {S : Type} {st : machine.Store S} [LawfulStore st] {H : Heap} {OS : Set U64} {s s' : S}
    (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (h : CapTyA st H OS s) : CapTyA st H OS s' :=
  fun u hu => CapKindA.mapA (hM u hu) (h u hu)

theorem MapAlikeA.frame_back (h : MapAlikeA d c) {p : U64} {sz : capability.FrameSize} {r : U64} {dv m e : Bool}
    {a v : U64} (hd : d = .Frame p sz r dv m e a v) : ∃ m0 e0 a0 v0, c = .Frame p sz r dv m0 e0 a0 v0 := by
  cases h with
  | refl => exact ⟨m, e, a, v, hd⟩
  | frame p1 sz1 r1 dv1 m1 e1 a1 v1 m2 e2 a2 v2 =>
    injection hd with h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h3 h4
    exact ⟨m1, e1, a1, v1, rfl⟩
  | _ => cases hd

/-- P1's in-place mapping-metadata update (`CapMeta`) is one of ours. -/
theorem MapAlikeA.of_meta (h : CapMeta d c) : MapAlikeA d c := by
  rcases h with ⟨p, sz, r, dv, m, e, a, v, m', e', a', v', rfl, rfl⟩ | ⟨p, m, a, v, m', a', v', rfl, rfl⟩ |
    ⟨p, m, a, m', a', rfl, rfl⟩ | ⟨p, m, a, m', a', rfl, rfl⟩ | ⟨p, l, m, a, v, m', a', v', rfl, rfl⟩
  · exact .frame p sz r dv m e a v m' e' a' v'
  · exact .pt p m a v m' a' v'
  · exact .pml4 p m a m' a'
  · exact .hv p m a m' a'
  · exact .ept p l m a v m' a' v'

/-- ... and conversely a `MapAlikeA` cap is the source or a `CapMeta` update of it (P1's `CapSrcClosed.remap`). -/
theorem MapAlikeA.toMeta (h : MapAlikeA d c) : d = c ∨ CapMeta d c := by
  cases h with
  | refl => exact Or.inl rfl
  | frame p sz r dv m e a v m' e' a' v' => exact Or.inr (Or.inl ⟨p, sz, r, dv, m, e, a, v, m', e', a', v', rfl, rfl⟩)
  | pt p m a v m' a' v' => exact Or.inr (Or.inr (Or.inl ⟨p, m, a, v, m', a', v', rfl, rfl⟩))
  | pml4 p m a m' a' => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, m, a, m', a', rfl, rfl⟩)))
  | hv p m a m' a' => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, m, a, m', a', rfl, rfl⟩))))
  | ept p l m a v m' a' v' => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, l, m, a, v, m', a', v', rfl, rfl⟩))))

/-- A class closed under P1's cap producers is closed under in-place updates. -/
theorem MapAlikeA.closed {Q : capability.Cap → Prop} (hQ : CapSrcClosed Q) (h : MapAlikeA d c) (hc : Q c) : Q d := by
  rcases h.toMeta with rfl | hm
  · exact hc
  · exact hQ.remap hm hc

theorem MapAlikeA.badge (h : MapAlikeA d c) : badgeA d = badgeA c := by cases h <;> rfl

theorem MapAlikeA.rngKey (h : MapAlikeA d c) : RngKeyA d ↔ RngKeyA c := by
  have u := h.ua
  unfold RngKeyA
  rw [u.phys, u.isut, h.isFr]

end alike

section keep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {s s' : S}

theorem UtFreeA.mapBack {dev : Bool → Prop} {a : Nat} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (hf : UtFreeA st OS s' dev a) : UtFreeA st OS s dev a := by
  obtain ⟨u, hu, q, b, fi, d, hc, hd, h1, h2⟩ := hf
  exact ⟨u, hu, q, b, fi, d, (hM u hu).back_eq (e := .Untyped q b fi d) trivial hc, hd, h1, h2⟩

theorem ObjAllocA.mapA {Z Z' : XSetsA} {H : Heap} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (hJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes) (o : ObjAllocA (st := st) Z H OS s) :
    ObjAllocA (st := st) Z' H OS s' := fun p bytes hp u hu q b fi d hc =>
  o p bytes (hJ p bytes hp) u hu q b fi d ((hM u hu).back_eq (e := .Untyped q b fi d) trivial hc)

theorem IdleAnchorOffA.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (o : IdleAnchorOffA (st := st) OS s) : IdleAnchorOffA (st := st) OS s' := fun u hu q b fi d hc =>
  o u hu q b fi d ((hM u hu).back_eq (e := .Untyped q b fi d) trivial hc)

theorem UtBlk39A.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (o : UtBlk39A st OS s) :
    UtBlk39A st OS s' := fun u hu q b fi d hc => o u hu q b fi d ((hM u hu).back_eq (e := .Untyped q b fi d) trivial hc)

theorem UtWinCapA.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (o : UtWinCapA st OS s) :
    UtWinCapA st OS s' := fun u hu q b fi hc => o u hu q b fi ((hM u hu).back_eq (e := .Untyped q b fi false) trivial hc)

theorem UtZombieA.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (o : UtZombieA st OS s) :
    UtZombieA st OS s' := fun u hu p t n hc => o u hu p t n ((hM u hu).back_eq (e := .Zombie p t n) trivial hc)

theorem ZombieTcbTA.mapA {H : Heap} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (o : ZombieTcbTA st H OS s) : ZombieTcbTA st H OS s' := fun u hu p n hc =>
  o u hu p n ((hM u hu).back_eq (e := .Zombie p capability.ZOMBIE_TCB n) trivial hc)

theorem ZombieTcbNoVcpuA.mapA {H : Heap} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (hT : ZombieTcbTA st H OS s) (w : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (o : ZombieTcbNoVcpuA st OS s) : ZombieTcbNoVcpuA st OS s' := fun u hu p n hc => by
  have hc0 := (hM u hu).back_eq (e := .Zombie p capability.ZOMBIE_TCB n) trivial hc
  rw [w p (hT u hu p n hc0)]
  exact o u hu p n hc0

theorem DevUtOffA.mapA {Z Z' : XSetsA} {H : Heap} {ia ie : Nat} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (hk : L.ksb s' = L.ksb s) (eJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes)
    (eC : Z'.Cs = Z.Cs) (h : DevUtOffA st Z H OS ia ie s) : DevUtOffA st Z' H OS ia ie s' := by
  have bk : ∀ u ∈ OS, ∀ q b fi d, capA st s' u = .Untyped q b fi d → capA st s u = .Untyped q b fi d :=
    fun u hu q b fi d hc => (hM u hu).back_eq (e := .Untyped q b fi d) trivial hc
  refine ⟨fun u hu q b fi hc p bytes hj => h.obj u hu q b fi (bk u hu q b fi true hc) p bytes (eJ p bytes hj),
    fun u hu q b fi hc => ?_, fun u hu q b fi hc => h.idle u hu q b fi (bk u hu q b fi true hc),
    fun u hu q b fi hc v hv q' b' fi' hc' =>
      h.sep u hu q b fi (bk u hu q b fi true hc) v hv q' b' fi' (bk v hv q' b' fi' false hc')⟩
  have hnb : ∀ c, L.nodeBase s' c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hk]
  have r := h.ks u hu q b fi (bk u hu q b fi true hc)
  unfold RegionOffNodes at r ⊢
  rw [eC, hk]
  exact ⟨fun c hcs => by rw [hnb c]; exact r.1 c hcs, r.2⟩

theorem revA_of_wordA {s s' : S} {u : U64}
    (h : L.mem s' (core.num.U64.wrapping_add u 24#u64) = L.mem s (core.num.U64.wrapping_add u 24#u64)) :
    Fl4ProofsA64.P1.W7.R.ST.revA st s' u = Fl4ProofsA64.P1.W7.R.ST.revA st s u := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [h]

theorem FrLamA.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (revE : ∀ u ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s' u = Fl4ProofsA64.P1.W7.R.ST.revA st s u)
    (h : FrLamA st OS s) : FrLamA st OS s' :=
  h.tr (fun y hy p rt mp e asid va hc => by
      obtain ⟨m0, e0, a0, v0, hc0⟩ := (hM y hy).frame_back hc
      exact ⟨y, hy, p, rt, m0, e0, a0, v0, hc0, by rw [(hM y hy).ua.base], by rw [(hM y hy).ua.top]⟩)
    (fun z hz pz => ⟨z, hz, by rw [← (hM z hz).ua.phys]; exact pz, (hM z hz).ua.base, (hM z hz).ua.top,
      fun f r => ⟨by rw [(hM z hz).isFr]; exact f, by rw [revE z hz]; exact r⟩⟩)

theorem FrBaseApartA.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (revE : ∀ u ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s' u = Fl4ProofsA64.P1.W7.R.ST.revA st s u)
    (h : FrBaseApartA st OS s) : FrBaseApartA st OS s' :=
  ⟨fun y hy z hz fy kz => by
    have my := hM y hy
    have mz := hM z hz
    rw [my.isFr] at fy
    rw [mz.ua.ptr, my.ua.ptr]
    exact h.1 y hy z hz fy (mz.rngKey.1 kz),
   fun y hy z hz fy kz => by
    have my := hM y hy
    have mz := hM z hz
    rw [my.isFr] at fy
    rw [mz.ua.base, my.ua.base, my.ua.top]
    exact h.2.1 y hy z hz fy (mz.rngKey.1 kz), FrLamA.mapA hM revE h.2.2⟩

theorem DevWinCapA.mapA (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (o : DevWinCapA st OS s) :
    DevWinCapA st OS s' := fun u hu =>
  ⟨fun p sb fi hc => (o u hu).1 p sb fi ((hM u hu).back_eq (e := .Untyped p sb fi true) trivial hc),
    fun p sz r m e a v hc bits hb => by
      obtain ⟨m0, e0, a0, v0, hc0⟩ := (hM u hu).frame_back hc
      exact (o u hu).2 p sz r m0 e0 a0 v0 hc0 bits hb⟩

theorem DevFrDisjA.mapA {H : Heap} {σ σ' : Fl4SpecA64.State Unit} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : DevFrDisjA st H OS s σ) : DevFrDisjA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc k hk
  obtain ⟨m0, e0, a0, v0, hc0⟩ := (hM y hy).frame_back hc
  obtain ⟨h1, dev, pg, h2⟩ := h y hy p size rights m0 e0 a0 v0 hc0 k hk
  exact ⟨h1, dev, pg, dp _ _ _ h2⟩

theorem UserFrSpecA.mapA {H : Heap} {σ σ' : Fl4SpecA64.State Unit} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : UserFrSpecA st H OS s σ) : UserFrSpecA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc
  obtain ⟨m0, e0, a0, v0, hc0⟩ := (hM y hy).frame_back hc
  obtain ⟨b, pg, hb, hk, h1, h2⟩ := h y hy p size rights m0 e0 a0 v0 hc0
  exact ⟨b, pg, hb, dp _ _ _ hk, h1, h2⟩

theorem FrThA.mapA {th th' : TypedHeapA} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (thE : ∀ p z, th p = some (.other z) → th' p = some (.other z)) (h : FrThA st th OS s) : FrThA st th' OS s' :=
  FrThA.ofSrc (fun y hy p size rights x1 x2 x3 x4 hc => by
    obtain ⟨m0, e0, a0, v0, hc0⟩ := (hM y hy).frame_back hc
    exact ⟨y, hy, rights, m0, e0, a0, v0, hc0⟩) thE h

theorem SpecZeroFreeA.mapA {σ σ' : Fl4SpecA64.State Unit} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (h : SpecZeroFreeA st OS s σ) :
    SpecZeroFreeA st OS s' σ' := fun a hf => by rw [um]; exact h a (UtFreeA.mapBack hM hf)

theorem DeadA.mapBack {k : DKindA} {p : U64} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (hd : DeadA st OS k s' p) : DeadA st OS k s p := fun u hu hn => by
  refine hd u hu ?_
  have stable : ∀ e : capability.Cap, NamesDA k p e → StableCapA e := by
    intro e he
    cases k
    · have : e = .Vcpu p := he
      subst this; trivial
    · obtain ⟨g, rfl⟩ := he; trivial
    · obtain ⟨b, rfl⟩ := he; trivial
    · rcases he with rfl | ⟨n, rfl⟩ <;> trivial
  have eq : ∀ e : capability.Cap, NamesDA k p e → capA st s u = e → capA st s' u = e :=
    fun e he hc => (hM u hu).fwd_eq (stable e he) hc
  cases k
  · have : capA st s u = .Vcpu p := hn
    rw [eq _ (show NamesDA .vcpu p (.Vcpu p) from rfl) this]; rfl
  · obtain ⟨g, hg⟩ := hn
    rw [eq _ (show NamesDA .reply p (.Reply p g) from ⟨g, rfl⟩) hg]; exact ⟨g, rfl⟩
  · obtain ⟨b, hb⟩ := hn
    rw [eq _ (show NamesDA .pool p (.AsidPool p b) from ⟨b, rfl⟩) hb]; exact ⟨b, rfl⟩
  · rcases hn with hn | ⟨n, hn⟩
    · rw [eq _ (show NamesDA .tcb p (.Thread p) from Or.inl rfl) hn]; exact Or.inl rfl
    · rw [eq _ (show NamesDA .tcb p (.Zombie p capability.ZOMBIE_TCB n) from Or.inr ⟨n, rfl⟩) hn]
      exact Or.inr ⟨n, rfl⟩

theorem DeadExtA.mapA {Z Z' : XSetsA} {Rp : Set U64} {stack : U64 → List U64} {σ σ' : Fl4SpecA64.State Unit}
    (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u)) (HS : SpecSlotA σ σ') (eV : Z'.V = Z.V)
    (eC : Z'.C = Z.C) (eT : Z'.T = Z.T)
    (tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (vw : ∀ v ∈ Z.V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)) (h : DeadExtA st Z OS Rp stack s σ) :
    DeadExtA st Z' OS Rp stack s' σ' where
  vcpu := fun v hv hd x hx => by
    rw [eV] at hv
    refine h.vcpu v hv (DeadA.mapBack hM hd) x ?_
    exact HS.back hx (fun _ _ e => by cases e) (fun _ e => by cases e)
  reply := fun r hr hd c hc => by
    rw [eC] at hc
    exact h.reply r hr (DeadA.mapBack hM hd) c hc
  asid := fun i p hi hd => h.asid i p (by rw [← HS.asid]; exact hi) (DeadA.mapBack hM hd)
  tvcpu := fun t ht hd => by
    rw [eT] at ht
    rw [tw t ht]
    exact h.tvcpu t ht (DeadA.mapBack hM hd)
  vcDeadRun := fun v hv hd => by
    rw [eV] at hv
    rw [vw v hv]
    exact h.vcDeadRun v hv (DeadA.mapBack hM hd)
  replyTcb := fun r hr hd x hx =>
    h.replyTcb r hr (DeadA.mapBack hM hd) x (HS.back hx (fun _ _ e => by cases e) (fun _ e => by cases e))

theorem SpecFreeA.mapA {σ σ' : Fl4SpecA64.State Unit} (hM : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (HS : SpecSlotA σ σ') (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (h : SpecFreeA st OS s σ) : SpecFreeA st OS s' σ' where
  heap := fun p hf => by
    have e := h.heap p (UtFreeA.mapBack hM hf)
    rcases HS.kh (specPtr p) with e' | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
    · rw [e', e]
    · rw [e] at e1; cases e1
    · rw [e] at e1; cases e1
  cdt := fun x y hx p hf => h.cdt x y (by rw [← hcdt]; exact hx) p (UtFreeA.mapBack hM hf)
  orig := fun x hx p hf => h.orig x (by rw [← horig]; exact hx) p (UtFreeA.mapBack hM hf)

/-! ## The MDB part of J5 across an in-place write -/

end keep

/-! ## `set_cap` changes only the heap -/

/-- Every outcome of `f` differs from the start only in `kheap`. -/
def NdKhA {α : Type} (f : Fl4Spec.NonDet (State Unit) α) : Prop :=
  ∀ σ r, r ∈ (f σ).1 → ∃ kh, r.2 = { σ with kheap := kh }

theorem NdKhA.bind {α β : Type} {m : Fl4Spec.NonDet (State Unit) α} {f : α → Fl4Spec.NonDet (State Unit) β}
    (hm : NdKhA m) (hf : ∀ a, NdKhA (f a)) : NdKhA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨kh1, e1⟩ := hm σ x hx
  obtain ⟨kh2, e2⟩ := hf x.1 x.2 r hr
  refine ⟨kh2, ?_⟩
  rw [e2, e1]

theorem NdKhA.ro {α : Type} {f : Fl4Spec.NonDet (State Unit) α} (h : ∀ σ r, r ∈ (f σ).1 → r.2 = σ) : NdKhA f :=
  fun σ r hr => ⟨σ.kheap, by rw [h σ r hr]⟩

theorem NdKhA.pure {α : Type} (a : α) : NdKhA (Pure.pure a : Fl4Spec.NonDet (State Unit) α) :=
  NdKhA.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem NdKhA.fail {α : Type} : NdKhA (Fl4Spec.NonDet.fail : Fl4Spec.NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem NdKhA.assert (P : Prop) : NdKhA (Fl4Spec.NonDet.assert P : Fl4Spec.NonDet (State Unit) Unit) :=
  NdKhA.ro fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem NdKhA.assertOpt {α : Type} (o : Option α) :
    NdKhA (Fl4Spec.NonDet.assertOpt o : Fl4Spec.NonDet (State Unit) α) := by
  cases o
  · exact NdKhA.fail
  · exact NdKhA.pure _

theorem getObject_khA (p : ObjRef) : NdKhA (getObject (Z := Unit) p) := NdKhA.ro fun _ _ h => (getObject_mem h).1

theorem setObject_khA (p : ObjRef) (o : KernelObject) : NdKhA (setObject (Z := Unit) p o) := fun σ r hr => by
  obtain ⟨_, -, h⟩ := setObject_mem hr
  exact ⟨_, h⟩

/-- **`set_cap` changes only `kheap`** (module docstring). -/
theorem setCap_khA (cap : Cap) (sl : CslotPtr) : NdKhA (setCap (Z := Unit) cap sl) := by
  obtain ⟨oref, cref⟩ := sl
  refine NdKhA.bind (getObject_khA oref) fun obj => ?_
  cases obj <;> dsimp only <;> (try split_ifs) <;> first
    | exact NdKhA.bind (NdKhA.pure _) fun _ => setObject_khA _ _
    | exact NdKhA.bind NdKhA.fail fun _ => setObject_khA _ _
    | exact NdKhA.fail

/-- The CDT, the original-cap map and the machine state across `set_cap`. -/
theorem setCap_keepsA {cap : Cap} {sl : CslotPtr} {σ σ' : State Unit} (h : ((), σ') ∈ (setCap (Z := Unit) cap sl σ).1) :
    σ'.cdt = σ.cdt ∧ σ'.isOriginalCap = σ.isOriginalCap ∧ σ'.machineState = σ.machineState := by
  obtain ⟨kh, e⟩ := setCap_khA cap sl σ ((), σ') h
  have e' : σ' = { σ with kheap := kh } := e
  subst e'
  exact ⟨rfl, rfl, rfl⟩

end

end Fl4ProofsA64.P3
