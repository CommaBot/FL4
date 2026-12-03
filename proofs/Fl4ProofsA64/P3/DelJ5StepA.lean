/-
P3 (AArch64, delete hooks E4; Architect Option H, 09:08Z): **the J5 slot across the loop's three slot steps**, from
A64 P1's state-level step lemmas.

Each step takes the state-level MDB-word facts the twin hook hypotheses export: **`SwapMdbA`** (the links and flags
renamed by the transposition), **`EmpMdbA`** (the facts of `EmpCtxA`) and **`ZombMdbA`** (links and flags kept; the
written zombie covers the old object). Then `J5A` is rebuilt: `MdbInvA` by `MdbInvA.rename` / `EmpCtxA.inv` /
`MdbInvA.set_zombie(_dec)`, `IrqRunA` from the new `DStateA`, `HandlersActiveA` by `.ren` / `.rem` / the kept caps
(the IRQ state words are off the slot words), the slot sets from the new `DStateA`. `ParentAdjA` follows
(`MdbInvA.parentAdj`). No named premise. New module.
-/
import Fl4ProofsA64.P3.DelJ7StepA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P1.MdbInvOpsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {th : TypedHeapA} {OS : Set U64} {s r : S} {σ σ' : State Unit} {G : MdbGhostA}

variable (st) in
/-- The swap's MDB words: links and flags renamed by the transposition of `x` and `p`. -/
def SwapMdbA (G : List (List U64)) (x p : U64) (s r : S) : Prop :=
  ∀ a ∈ G.flatten, NxA st r (Equiv.swap x p a) = Equiv.swap x p (NxA st s a) ∧
    Fl4ProofsA64.P1.W7.R.ST.revA st r (Equiv.swap x p a) = Fl4ProofsA64.P1.W7.R.ST.revA st s a ∧ fbA st r (Equiv.swap x p a) = fbA st s a

variable (st) in
/-- The emptying's MDB words (`EmpCtxA`'s `hrev`, `hfb`, `hnext`). -/
structure EmpMdbA (G : List (List U64)) (x : U64) (s r : S) : Prop where
  rev : ∀ a ∈ G.flatten, a ≠ x → Fl4ProofsA64.P1.W7.R.ST.revA st r a = Fl4ProofsA64.P1.W7.R.ST.revA st s a
  fb : ∀ a ∈ G.flatten, a ≠ x → fbA st r a =
    if NxA st s x ≠ 0#u64 ∧ a = NxA st s x then (fbA st s a || fbA st s x) else fbA st s a
  next : ∀ a ∈ G.flatten, a ≠ x → NxA st r a =
    if L.mem s (wa x 16#u64) ≠ 0#u64 ∧ a = L.mem s (wa x 16#u64) then NxA st s x else NxA st s a

variable (st) in
/-- The zombie write's MDB words, and the zombie covers a replaced thread / CNode object. -/
structure ZombMdbA (G : List (List U64)) (x : U64) (s r : S) : Prop where
  next : ∀ a ∈ G.flatten, NxA st r a = NxA st s a
  rev : ∀ a ∈ G.flatten, Fl4ProofsA64.P1.W7.R.ST.revA st r a = Fl4ProofsA64.P1.W7.R.ST.revA st s a
  fb : ∀ a ∈ G.flatten, fbA st r a = fbA st s a
  cover : ¬ IsZombieA (capA st s x) → UA (capA st r x) (capA st s x)

/-- `kb` is aligned: IRQ node slot 0 is a slot of the typed heap. -/
theorem ksb_alignedA {kb : U64} (P : PlaceA th kb) : Aligned kb := by
  have h := P.align _ _ (P.irq 0#u64 (by simp))
  have hs : (ObjKindA.size (.cnode 0)) = 32 := rfl
  rw [hs] at h
  unfold Aligned
  have e0 : (0#u64 : U64).val = 0 := rfl
  have e32 : (32#u64 : U64).val = 32 := rfl
  have e4 : (43232#u64 : U64).val = 43232 := rfl
  unfold irqSlotA at h
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
    e0, e32, e4] at h
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    first | rfl | decide | (simp [U64.size_def, U64.numBits]; done) |
      (simp [UScalar.size, UScalarTy.numBits, U64.numBits]; done) | (simp [U64.size, U64.numBits]; done)
  simp only [hs] at h
  omega

/-- **The IRQ state words are off the slot words**, so a slot-only step keeps them. -/
theorem irqSt_keptA {H : Heap} {Ub : Set U64} (hH : HeapOK H) (ts : TcbSlotsOS H.tcbs OS)
    (kb : KsBridge st H OS Ub s) (P : PlaceA th (L.ksb s))
    (hksw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) :
    ∀ i : U64, i.val < 5376 → L.mem r (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) := by
  intro i hi
  have hal := ksb_alignedA P
  have hv : (irqStAddrA (L.ksb s) i).val = (L.ksb s).val + 224 + i.val * 8 := by
    unfold irqStAddrA
    have e224 : (224#u64 : U64).val = 224 := rfl
    have e8 : (8#u64 : U64).val = 8 := rfl
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
      e224, e8]
    have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
      first | rfl | decide | (simp [U64.size_def, U64.numBits]; done) |
        (simp [UScalar.size, UScalarTy.numBits, U64.numBits]; done) | (simp [U64.size, U64.numBits]; done)
    simp only [hs]; omega
  have notOS : ¬ InOS OS (irqStAddrA (L.ksb s) i) := by
    rintro ⟨y, hy, h1, h2⟩
    rcases (kb.slotKs y hy).1 with h | h <;> omega
  refine w.mem_eq (by unfold Aligned at hal ⊢; omega) fun h => ?_
  rcases h with h | ⟨h, -⟩
  · exact notOS (tlow_inOSA hH ts h)
  · exact notOS h

/-- A descendant relation of an `MdbOK` ghost has no loop. -/
theorem desc_irreflA {par : U64 → Option U64} {Gl : List (List U64)} (hOk : Fl4Proofs.P3.Mdb.MdbOK par Gl) {x : U64}
    (hx : x ∈ Gl.flatten) : ¬ Fl4Proofs.P3.Mdb.Desc par x x := fun hd => by
  obtain ⟨ch, hch, hxch⟩ := List.mem_flatten.1 hx
  obtain ⟨A, B, hsp⟩ := List.append_of_mem hxch
  obtain ⟨dd, rest, hB, hdd⟩ := hOk.seg ch hch A x B hsp
  have hxdd : x ∈ dd := (hdd x).1 hd
  have hnd : (A ++ x :: (dd ++ rest)).Nodup := by
    rw [← hB, ← hsp]; exact (List.nodup_flatten.1 hOk.nodup).1 _ hch
  rw [List.nodup_append, List.nodup_cons] at hnd
  exact hnd.2.1.1 (List.mem_append_left rest hxdd)

/-- A thread or CNode cap. -/
def IsTcbCnA (c : capability.Cap) : Prop := (∃ t, c = .Thread t) ∨ ∃ q rb gs g, c = .CNode q rb gs g

/-- A thread / CNode cap is a range key (not an untyped or frame). -/
theorem tcbCn_rngA {e : capability.Cap} (he : IsTcbCnA e) : RngKeyA e := by
  refine ⟨?_, ?_, ?_⟩
  · have p := physA_eq e
    rcases he with ⟨t, rfl⟩ | ⟨q, rb, gs, g, rfl⟩ <;>
      (simp only [objects.cap_is_physical] at p; exact (okinj p).symm)
  · rcases he with ⟨t, rfl⟩ | ⟨q, rb, gs, g, rfl⟩ <;> rfl
  · rcases he with ⟨t, rfl⟩ | ⟨q, rb, gs, g, rfl⟩ <;> rfl

theorem ptrA_thA (t : U64) : ptrA (.Thread t) = t := by
  have h := ptrA_eq (.Thread t)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

theorem ptrA_cnA (q rb gs g : U64) : ptrA (.CNode q rb gs g) = q := by
  have h := ptrA_eq (.CNode q rb gs g)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

/-- A non-untyped cap whose region holds a thread / CNode cap names the same object. -/
theorem sra_obj_leftA {c d : capability.Cap} (h : sraA c d = true) (hu : isUtA c = false) (hd : IsTcbCnA d) :
    RngKeyA c ∧ ptrA c = ptrA d := by
  have h' : objects.same_region_as c d = ok true := h ▸ sraA_eq c d
  rcases hd with ⟨t, rfl⟩ | ⟨q, rb, gs, g, rfl⟩
  · cases c <;> first
      | (simp [isUtA] at hu; done)
      | (simp [objects.same_region_as] at h'; done)
      | skip
    case Thread p =>
      by_cases e : p = t
      · subst e; exact ⟨tcbCn_rngA (Or.inl ⟨_, rfl⟩), rfl⟩
      · have e' : ¬ t = p := fun h => e h.symm
        simp [objects.same_region_as, e, e'] at h'
  · cases c <;> first
      | (simp [isUtA] at hu; done)
      | (simp [objects.same_region_as] at h'; done)
      | skip
    case CNode p r' gs' g' =>
      by_cases e : p = q
      · subst e; exact ⟨tcbCn_rngA (Or.inr ⟨_, _, _, _, rfl⟩), by rw [ptrA_cnA, ptrA_cnA]⟩
      · have e' : ¬ q = p := fun h => e h.symm
        simp [objects.same_region_as, e, e'] at h'

/-- A cap in the region of a thread / CNode cap names the same object. -/
theorem sra_obj_rightA {c d : capability.Cap} (h : sraA d c = true) (hd : IsTcbCnA d) :
    RngKeyA c ∧ ptrA c = ptrA d := by
  have h' : objects.same_region_as d c = ok true := h ▸ sraA_eq d c
  rcases hd with ⟨t, rfl⟩ | ⟨q, rb, gs, g, rfl⟩
  · cases c <;> first
      | (simp [objects.same_region_as] at h'; done)
      | skip
    case Thread p =>
      by_cases e : p = t
      · subst e; exact ⟨tcbCn_rngA (Or.inl ⟨_, rfl⟩), rfl⟩
      · have e' : ¬ t = p := fun h => e h.symm
        simp [objects.same_region_as, e, e'] at h'
  · cases c <;> first
      | (simp [objects.same_region_as] at h'; done)
      | skip
    case CNode p r' gs' g' =>
      by_cases e : p = q
      · subst e; exact ⟨tcbCn_rngA (Or.inr ⟨_, _, _, _, rfl⟩), by rw [ptrA_cnA, ptrA_cnA]⟩
      · have e' : ¬ q = p := fun h => e h.symm
        simp [objects.same_region_as, e, e'] at h'

/-! ## The three steps -/

/-- `J5A`'s slot sets come from the new deletion state. -/
theorem j5_ofA {Z : XSetsA} {H : Heap} {m : McState} (D : DStateA st Z.th OS r σ' Z.G)
    (hM : MdbInvA st Z.G.chains Z.G.par r) (hh : HandlersActiveA st Z.G.chains r) :
    J5A st Z H OS r σ' m :=
  ⟨⟨hM, ⟨D.irq.one, D.irq.chunk⟩, hh⟩, D.sub, D.nul⟩

/-- **J5 across the swap of `x` and `p`.** -/
theorem J5A.swapA {Z : XSetsA} {H : Heap} {m m' : McState} {x p : U64} (J : J5A st Z H OS s σ m)
    (D : DStateA st Z.th OS s σ Z.G) (D' : DStateA st Z.th OS r σ' (swGA Z.G x p)) (hx : x ∈ OS) (hp : p ∈ OS)
    (hcap : ∀ y ∈ OS, capA st r y = if y = x then capA st s p else if y = p then capA st s x else capA st s y)
    (M : SwapMdbA st Z.G.chains x p s r) (hk : L.ksb r = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem r (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    J5A st { Z with G := swGA Z.G x p } H OS r σ' m' := by
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have ec : ∀ a ∈ OS, capA st r (Equiv.swap x p a) = capA st s a := by
    intro a ha
    rw [Equiv.swap_apply_def]
    by_cases h1 : a = x
    · rw [if_pos h1, hcap p hp, h1]
      by_cases h2 : p = x
      · rw [if_pos h2, h2]
      · rw [if_neg h2, if_pos rfl]
    · rw [if_neg h1]
      by_cases h2 : a = p
      · rw [if_pos h2, hcap x hx, if_pos rfl, h2]
      · rw [if_neg h2, hcap a ha, if_neg h1, if_neg h2]
  have esw : swp x p = fun y => Equiv.swap x p y := by
    funext y; rw [Equiv.swap_apply_def]; rfl
  have eren : renG x p Z.G.chains = Z.G.chains.map (List.map (Equiv.swap x p)) := by
    unfold renG; rw [esw]
  have hI := J.1.1.rename (s' := r) D.lk D.tree.tree (Equiv.swap x p)
    (Equiv.swap_apply_of_ne_of_ne (fun e => D.nz x hx e.symm) (fun e => D.nz p hp e.symm))
    (fun a ha => (M a ha).1)
    (fun a ha => by rw [ec a (inOS a ha)]; exact ⟨rfl, rfl⟩)
    (fun a ha => (M a ha).2.1) (fun a ha => (M a ha).2.2)
  have hh := J.1.2.2.ren (s' := r) (x1 := x) (x2 := p) (fun y hy i k => by
      rw [esw] at k
      rwa [ec y (inOS y hy)] at k) hk hst
  refine j5_ofA (Z := { Z with G := swGA Z.G x p }) D' ?_ hh
  show MdbInvA st (renG x p Z.G.chains) _ r
  rw [eren]; exact hI

/-- **J5 across the emptying of `x`.** -/
theorem J5A.emptyA {Z : XSetsA} {H : Heap} {m m' : McState} {x : U64} (J : J5A st Z H OS s σ m)
    (D : DStateA st Z.th OS s σ Z.G) (D' : DStateA st Z.th OS r σ' (remGA Z.G x)) (hx : x ∈ OS)
    (hn : capA st s x ≠ .Null) (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (M : EmpMdbA st Z.G.chains x s r) (hk : L.ksb r = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem r (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    J5A st { Z with G := remGA Z.G x } H OS r σ' m' := by
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have C : EmpCtxA st OS Z.G.chains Z.G.par s r x :=
    ⟨D.nz, D.lk, D.tree.tree, J.1.1, (D.lk.members x).2 ⟨hx, hn⟩, fun a ha ne => hcap a (inOS a ha) ne,
      M.rev, M.fb, M.next⟩
  have hh := J.1.2.2.rem (s' := r) D.lk.nodup (x := x) (fun y hy ne => hcap y (inOS y hy) ne) hk hst
  exact j5_ofA (Z := { Z with G := remGA Z.G x }) D' C.inv hh

/-- **J5 across the zombie write at `x`.** -/
theorem J5A.zombieA {Z : XSetsA} {H : Heap} {m m' : McState} {x q zt n : U64} (J : J5A st Z H OS s σ m)
    (D : DStateA st Z.th OS s σ Z.G) (D' : DStateA st Z.th OS r σ' Z.G) (hx : x ∈ OS)
    (hn : capA st s x ≠ .Null) (hz : capA st r x = .Zombie q zt n)
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (old : IsTcbCnA (capA st s x) ∨ ∃ n', capA st s x = .Zombie q zt n')
    (M : ZombMdbA st Z.G.chains x s r) (hk : L.ksb r = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem r (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    J5A st Z H OS r σ' m' := by
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have hxG : x ∈ Z.G.chains.flatten := (D.lk.members x).2 ⟨hx, hn⟩
  have hoth : ∀ y ∈ Z.G.chains.flatten, y ≠ x → capA st r y = capA st s y := fun y hy ne => hcap y (inOS y hy) ne
  have hI : MdbInvA st Z.G.chains Z.G.par r := by
    rcases old with old | ⟨n', e⟩
    · have nz : ¬ IsZombieA (capA st s x) := by
        rintro ⟨_, _, _, e⟩
        rw [e] at old
        rcases old with ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
      have ua := M.cover nz
      rw [hz] at ua
      have eptr : ptrA (capA st s x) = q := by
        rw [← ua.ptr]; exact ptrA_zombie _ _ _
      have apart : ∀ y ∈ Z.G.chains.flatten, y ≠ x → RngKeyA (capA st s y) → ptrA (capA st s y) ≠ q := by
        intro y hy ne k
        have h := D'.zf x hx q zt n hz y (inOS y hy) ne (by rw [hoth y hy ne]; exact k)
        rwa [hoth y hy ne] at h
      refine J.1.1.set_zombie (s' := r) D.lk D.tree.tree hxG hz ua hoth M.next M.rev M.fb ?_ ?_
      · intro y hy ne nu
        cases h : sraA (capA st s y) (capA st s x) with
        | false => rfl
        | true =>
          have ⟨k, e⟩ := sra_obj_leftA h nu old
          exact absurd (e.trans eptr) (apart y hy ne k)
      · intro y hd
        have hp := J.1.1.desc x y hd
        have hyG := (desc_memA D.tree.tree hd).1
        have ne : y ≠ x := fun e => desc_irreflA D.tree.tree hxG (e ▸ hd)
        unfold isPMA isPFA at hp
        simp only [Bool.and_eq_true] at hp
        have ⟨k, e⟩ := sra_obj_rightA hp.1.2 old
        exact apart y hyG ne k (e.trans eptr)
    · exact J.1.1.set_zombie_dec (s' := r) D.lk D.tree.tree hxG e hz hoth M.next M.rev M.fb
  have hh : HandlersActiveA st Z.G.chains r := fun y hy i k => by
    have ne : y ≠ x := fun e => by rw [e, hz] at k; cases k
    rw [hoth y hy ne] at k
    have ⟨h1, h2⟩ := J.1.2.2 y hy i k
    exact ⟨h1, by rw [hk, hst i h1]; exact h2⟩
  exact j5_ofA D' hI hh

end

end

end Fl4ProofsA64.P3
