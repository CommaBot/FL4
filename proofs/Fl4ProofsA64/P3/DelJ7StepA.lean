/-
P3 (AArch64, delete hooks E4): **the J7 slot across the loop's three slot steps**.

The steps write slot words only (`W7.CapW H.tcbs {InOS OS} ∅`), so every VSpace and ASID-table word of `J7LA`'s `Pt`
is kept (`vsKeep_capwA`); the cap-reading parts are closed under `CapFromA` (`P3/DelCapKeepA`), the word set `Ub`
shrinking to the words the remaining frames cover. What is left per step:

* **swap** (`J7LA.swapA`): `PoolNamed` and R2 by the permutation (`S1aDelM.swap`);
* **zombie write** (`J7LA.zombieA`): the old and new cap at `x` are none that R2 or `PoolNamed` reads;
* **empty** (`J7LA.emptyA`): from the slot-pinned R2 of `Rd` (`J7R2xA.restoreA`), and `PoolNamed` from A64 P1's
  `PoolEm` (the pool's table entry is gone, or another slot names the pool).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelRestoreA
import Fl4ProofsA64.P3.DelCapKeepA
import Fl4ProofsA64.P1.S1aArmDelU
import Fl4ProofsA64.P1.MdbPoolDelR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {OS : Set U64} {s r : S}

/-- A low TCB word lies in one of the TCB's seven cap slots. -/
theorem tlow_inOSA {H : Heap} (hH : HeapOK H) (ts : TcbSlotsOS H.tcbs OS) {b : U64}
    (h : Fl4ProofsA64.P1.W7.TLow H.tcbs b) : InOS OS b := by
  obtain ⟨t, ht, K, hK, e⟩ := h
  have ht' : H t = some .tcb := ht
  have hi : (⟨BitVec.ofNat 64 (K.val / 32)⟩ : U64).val = K.val / 32 := by
    show (BitVec.ofNat 64 (K.val / 32)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hm : (core.num.U64.wrapping_mul ⟨BitVec.ofNat 64 (K.val / 32)⟩ 32#u64).val = K.val / 32 * 32 := by
    have e32 : (32#u64 : U64).val = 32 := rfl
    simp only [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hi, e32]
    have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
      first | rfl | decide | (simp [U64.size_def, U64.numBits]; done) |
        (simp [UScalar.size, UScalarTy.numBits, U64.numBits]; done) | (simp [U64.size, U64.numBits]; done)
    simp only [hs]; omega
  refine ⟨_, ts t ht ⟨BitVec.ofNat 64 (K.val / 32)⟩ (by rw [hi]; omega), ?_⟩
  have hy := wa_val_tcbA hH ht' (K := core.num.U64.wrapping_mul ⟨BitVec.ofNat 64 (K.val / 32)⟩ 32#u64)
    (by rw [hm]; omega)
  have hb := wa_val_tcbA hH ht' (K := K) (by omega)
  unfold slotIdx
  rw [hy, hm, e, hb]
  omega

/-- **The VSpace words are off the slot words** (`VrOK`, with the TCB slots in `OS`). -/
theorem vsKeep_capwA {H : Heap} {Ω Sg Scs : Set U64} {Z : U64 → Nat} {Vc Ub Pt : Set U64} {kb : U64}
    (hH : HeapOK H) (ts : TcbSlotsOS H.tcbs OS) (vr : VrOK Ω Sg Scs Z OS Vc Ub kb Pt)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) : VsKeep st kb Pt s r := fun b hb =>
  w.mem_eq (vr.al b hb) fun h => by
    rcases h with h | ⟨h, -⟩
    · exact vr.os b hb (tlow_inOSA hH ts h)
    · exact vr.os b hb h

/-- A class holding of `Null` and of zombies is kept when every cap after is one of before. -/
theorem CapInv.fromA {P : capability.Cap → Prop} (h : CapFromA st OS s r) (hn : P .Null)
    (hz : ∀ c, IsZombieA c → P c) (o : CapInv st P OS s) : CapInv st P OS r := fun y hy => by
  rcases h y hy with e | e | ⟨z, hz', e⟩
  · rw [e]; exact hn
  · exact hz _ e
  · rw [e]; exact o z hz'

theorem vcCap_fromA {V : Set U64} (h : CapFromA st OS s r) (o : VcCap st V OS s) : VcCap st V OS r :=
  CapInv.fromA h (VcCapP.null V) (fun c ⟨p, t, n, e⟩ => e ▸ VcCapP.zombie V p t n) o

theorem devFrAl_fromA (h : CapFromA st OS s r) (o : DevFrAl st OS s) : DevFrAl st OS r :=
  CapInv.fromA h (fun _ _ _ _ _ _ _ e => by cases e)
    (fun c ⟨_, _, _, e⟩ => e ▸ (fun _ _ _ _ _ _ _ e' => by cases e')) o

theorem frameOK_fromA {H : Heap} (h : CapFromA st OS s r) (o : FrameOK st H OS s) : FrameOK st H OS r := by
  intro y hy ptr size rights x1 x2 x3 x4 hc
  obtain ⟨z, hz, ez⟩ := h.src hy hc (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
  exact o z hz ptr size rights x1 x2 x3 x4 ez

variable (st) in
/-- The words of `Ub` the remaining non-device frames cover. -/
def ubCovA (OS Ub : Set U64) (r : S) : Set U64 :=
  {b | b ∈ Ub ∧ ∃ y ∈ OS, ∃ ptr size rights x1 x2 x3 x4 bits,
    capA st r y = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
    ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val}

/-- (record edit #5) `FrUb` at the covered words: a frame cap after was one before, and covers its own words. -/
theorem frUb_fromA {OS Ub : Set U64} {s r : S} (fr : CapFromA st OS s r) (h : FrUb st Ub OS s) :
    FrUb st (ubCovA st OS Ub r) OS r := by
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hb b al lo hi
  obtain ⟨z, hz, ez⟩ := fr.src hy hc (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
  exact ⟨h z hz ptr size rights x1 x2 x3 x4 ez bits hb b al lo hi, y, hy, ptr, size, rights, x1, x2, x3, x4, bits,
    hc, hb, lo, hi⟩

/-- A smaller word set keeps `VrOK`. -/
theorem VrOK.subUbA {Ω Sg Scs : Set U64} {Z : U64 → Nat} {Vc Ub Ub' Pt : Set U64} {kb : U64}
    (h : Ub' ⊆ Ub) (vr : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) : VrOK Ω Sg Scs Z OS Vc Ub' kb Pt :=
  { vr with ub := fun b hb hm => vr.ub b hb (h hm) }

theorem poolNamed_ofA (hk : L.ksb r = L.ksb s)
    (ht : ∀ j, L.mem r (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)))
    (hc : ∀ z ∈ OS, ∀ p b, capA st s z = .AsidPool p b → ∃ y ∈ OS, capA st r y = .AsidPool p b)
    (o : PoolNamed st OS s) : PoolNamed st OS r := by
  intro i
  have h0 := o i
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [hk, ht i]
  refine (WP.spec_ok _).2 fun hne => ?_
  obtain ⟨z, hz, b, e⟩ := (WP.spec_ok _).1 h0 hne
  obtain ⟨y, hy, ey⟩ := hc z hz _ _ e
  exact ⟨y, hy, b, ey⟩

/-- **J7 across a slot-only step** (module docstring): `pn` and `hR` are what a step has to give. -/
theorem J7LA.stepA {Z Z' : XSetsA} {H : Heap} {σ σ' : State Unit} {m m' : McState} {R R' : Set U64 → JSlotA S}
    (J : J7LA st R Z H OS s σ m) (hH : HeapOK H)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (eC : Z'.Cs = Z.Cs) (eV : Z'.V = Z.V) (e1 : Z'.Pp = Z.Pp) (e2 : Z'.S1 = Z.S1) (e3 : Z'.T2 = Z.T2)
    (e4 : Z'.X = Z.X) (e5 : Z'.Y = Z.Y)
    (fr : CapFromA st OS s r)
    (hY : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad → q ∈ Z.Y)
    (pn : (∀ j, L.mem r (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))) →
      PoolNamed st OS s → PoolNamed st OS r)
    (hR : ∀ Pt, VsKeep st (L.ksb s) Pt s r → R Pt Z H OS s σ m → R' Pt Z' H OS r σ' m') :
    J7LA st R' Z' H OS r σ' m' := by
  obtain ⟨Pt, Ub, vr, hpn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, RR⟩ := J
  have hk : L.ksb r = L.ksb s := w.1
  have mem : VsKeep st (L.ksb s) Pt s r := vsKeep_capwA hH arm.case.ts vr w
  have ht : ∀ j, L.mem r (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) :=
    fun j => mem _ (Or.inr (asW_at _ j))
  have tk : TabKeep st s r := ⟨hk, fun j => by rw [hk]; exact ht j⟩
  have sub : ubCovA st OS Ub r ⊆ Ub := fun b hb => hb.1
  have arm' := (S1aArmCol.ofTab tk arm).sub sub
  refine ⟨Pt, ubCovA st OS Ub r, by rw [hk, eV]; exact VrOK.subUbA sub vr, pn ht hpn, by rw [eC, eV]; exact arm',
    ⟨fun b hb => hb.2, frameOK_fromA fr capc.2⟩, by rw [eV]; exact vcCap_fromA fr vc, devFrAl_fromA fr df,
    ?_, fun p hp => link p (SchedPageA.fromA fr e1 e2 e3 e4 e5 hp), by rw [eV, hk]; exact vcks, frUb_fromA fr fu, fun b hb => ual b hb.1,
    fun b hv hb => vcu b (eV ▸ hv) hb.1, hR Pt mem RR⟩
  intro y hy p mp a hc
  obtain ⟨z, hz, ez⟩ := fr.src hy hc (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
  have hp : p ∈ Pt := link p (by
    unfold SchedPageA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hY z hz _ _ _ ez)))))))
  have e : L.mem r (wa p 4088#u64) = L.mem s (wa p 4088#u64) :=
    mem _ (Or.inl ⟨p, hp, 4088#u64, by simp, by simp, rfl⟩)
  rw [e]; exact hicap z hz p mp a ez

/-! ## The three steps -/

variable {Z : XSetsA} {G' : MdbGhostA} {H : Heap} {σ σ' : State Unit} {m m' : McState} {ipa : U64}

/-- **J7 across the swap of `x` and `p`.** -/
theorem J7LA.swapA {x p : U64} (J : J7LA st (J7R2A st ar ipa) Z H OS s σ m) (hH : HeapOK H)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) (hx : x ∈ OS) (hp : p ∈ OS)
    (hcap : ∀ y ∈ OS, capA st r y = if y = x then capA st s p else if y = p then capA st s x else capA st s y)
    (hY : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad → q ∈ Z.Y) :
    J7LA st (J7R2A st ar ipa) { Z with G := G' } H OS r σ' m' := by
  have fr := CapFromA.of_swap (st := st) hx hp hcap
  have tc := CapToA.of_swap (st := st) hx hp hcap
  have first : capA st r x = capA st s p := by rw [hcap x hx, if_pos rfl]
  have second : capA st r p = capA st s x := by
    rw [hcap p hp]
    by_cases e : p = x
    · rw [if_pos e, e]
    · rw [if_neg e, if_pos rfl]
  refine J.stepA hH w rfl rfl rfl rfl rfl rfl rfl fr hY (fun ht o => poolNamed_ofA w.1 ht (fun z hz q b e => ?_) o)
    (fun Pt mem R => ?_)
  · obtain ⟨y, hy, ey⟩ := tc z hz
    exact ⟨y, hy, ey.trans e⟩
  · obtain ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, R2, sep, kt, KLv, ktK, hik⟩ := R
    have hik' : S1aHiK st OS Kt KLv r := S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 mem, fun y hy R m a c => by
      obtain ⟨z, hz, ez⟩ := fr.src hy c (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, m, a, ez⟩⟩
    have M := S1aDelM.swap (r := r) R2.toDelM hx hp w.1 mem first second (fun z hz a b => by
      rw [hcap z hz, if_neg a, if_neg b])
    refine ⟨Pp, Tb, _, Te, Kt, Lv, Re, bits, M, sep.ofRanges fun y hy q b i d e => ?_, kt, KLv, ktK, hik'⟩
    obtain ⟨z, hz, ez⟩ := fr.untyped hy e
    exact ⟨z, hz, q, b, i, d, ez, Nat.le_refl _, Nat.le_refl _⟩

/-- A zombie is read neither by R2 nor as an `AsidPool`. -/
theorem zombie_unreadA {c : capability.Cap} (h : IsZombieA c) : ¬ S1aR2Reads c := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact id

/-- **J7 across the zombie write at `x`** (the old cap is a thread, a CNode or a zombie). -/
theorem J7LA.zombieA {x q zt n : U64} (J : J7LA st (J7R2A st ar ipa) Z H OS s σ m) (hH : HeapOK H)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) (hx : x ∈ OS)
    (hz : capA st r x = .Zombie q zt n) (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (old : (∃ t, capA st s x = .Thread t) ∨ (∃ c rb gs g, capA st s x = .CNode c rb gs g) ∨ IsZombieA (capA st s x))
    (hY : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad → q ∈ Z.Y) :
    J7LA st (J7R2A st ar ipa) { Z with G := G' } H OS r σ' m' := by
  have fr := CapFromA.of_zombie (st := st) (OS := OS) (s := s) hz hcap
  have unread : ¬ S1aR2Reads (capA st s x) := by
    rcases old with ⟨t, e⟩ | ⟨c, rb, gs, g, e⟩ | h
    · rw [e]; exact id
    · rw [e]; exact id
    · exact zombie_unreadA h
  have notAp : ∀ p b, capA st s x ≠ .AsidPool p b := fun p b e => unread (by rw [e]; trivial)
  refine J.stepA hH w rfl rfl rfl rfl rfl rfl rfl fr hY (fun ht o => poolNamed_ofA w.1 ht (fun z hz' p b e => ?_) o)
    (fun Pt mem R => ?_)
  · have ne : z ≠ x := fun h => notAp p b (h ▸ e)
    exact ⟨z, hz', (hcap z hz' ne).trans e⟩
  · obtain ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, R2, sep, kt, KLv, ktK, hik⟩ := R
    have hik' : S1aHiK st OS Kt KLv r := S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 mem, fun y hy R m a c => by
      obtain ⟨z, hz, ez⟩ := fr.src hy c (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, m, a, ez⟩⟩
    have M := S1aDelPn.restore (r := r) (S1aDelM.drop R2.toDelM unread) w.1 mem
      (fun y hy ne => Or.inl (hcap y hy ne)) (zombie_unreadA ⟨q, zt, n, hz⟩)
    refine ⟨Pp, Tb, _, Te, Kt, Lv, Re, bits, M, sep.ofRanges fun y hy p b i d e => ?_, kt, KLv, ktK, hik'⟩
    obtain ⟨z, hz', ez⟩ := fr.untyped hy e
    exact ⟨z, hz', p, b, i, d, ez, Nat.le_refl _, Nat.le_refl _⟩

/-- **J7 across the emptying of `x`**, from the slot-pinned R2 of `Rd`. -/
theorem J7LA.emptyA {x : U64} (J : J7LA st (J7R2xA st ar ipa x) Z H OS s σ m) (hH : HeapOK H)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (h0 : capA st r x = .Null) (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (pe : PoolEm st OS s x)
    (hY : ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad → q ∈ Z.Y) :
    J7LA st (J7R2A st ar ipa) { Z with G := G' } H OS r σ' m' := by
  have fr := CapFromA.of_empty (st := st) (OS := OS) (s := s) h0 hcap
  refine J.stepA hH w rfl rfl rfl rfl rfl rfl rfl fr hY (fun ht o => ?_) (fun Pt mem R => ?_)
  · intro i
    have h0' := o i
    rw [vspace.asid_table.eq] at h0' ⊢
    rw [w.1, ht i]
    refine (WP.spec_ok _).2 fun hne => ?_
    obtain ⟨y, hy, b, e⟩ := (WP.spec_ok _).1 h0' hne
    by_cases ey : y = x
    · subst ey
      rcases pe _ _ e with g | ⟨y', hy', ne, b', e'⟩
      · exact absurd (g i rfl) hne
      · exact ⟨y', hy', b', (hcap y' hy' ne).trans e'⟩
    · exact ⟨y, hy, b, (hcap y hy ey).trans e⟩
  · refine J7R2xA.restoreA (r := r) (Z' := { Z with G := G' }) (σ' := σ') (m' := m') R w.1 mem
      (fun y hy ne => Or.inl (hcap y hy ne)) (by rw [h0]; exact id) (fun y hy => ?_) (fun y hy R m a c => ?_)
    swap
    · have ne : y ≠ x := fun e => by rw [e, h0] at c; cases c
      exact ⟨y, ⟨hy, ne⟩, m, a, (hcap y hy ne).symm.trans c⟩
    by_cases e : y = x
    · subst e
      exact Or.inr fun p b i d h => by rw [h0] at h; cases h
    · exact Or.inl (hcap y hy e)

end

end

end Fl4ProofsA64.P3
