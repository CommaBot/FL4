/-
P1 (aarch64, E0.4): **the insertion of one subframe cap** (`vspace.insert_subframes` inserts
`Frame p' Small r' false false false 0 0` as the child of the `Large` frame cap `Frame p sz r false m e a v`,
`p' = p + k·4096`, `k·4096 + 4096 ≤ 2^bits(sz)`).

`cdt.insert_with_cap.sysLVB` is out (its `InsC` carries `FE` and `UA`, which a subframe does not satisfy: same base and
size). As for the `IrqHandler` insertion (MdbIrqC's `sysLI`) the MDB steps that do not read them are applied one by one;
the tree steps are S1aSubTree's `treeSub` / `trSub` (`SubA`), and the `CapInv` fields that name a frame cap (`FrP`,
`FrOffP`) are carried over from the source by their `sub` lemmas.

* **`FrAt.sub`**: a 4 KiB-aligned subrange of a frame's range is a `Small` frame at the same object.
* **`IsSubFr nc sc`**, **`FrP.sub`**, **`FrOffP.sub`**, **`FrUbP.sub`**, **`CapSrc.sub`**, **`IsSubFr.subA`**.
* **`cdt.insert_with_cap.sysLS`**: the insertion keeps `SysL ∧ SymL`.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aSubTree
import Fl4ProofsA64.P1.MdbIrqC
import Fl4ProofsA64.P1.MdbHiVsArm
import Fl4ProofsA64.P1.MdbFrUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}

/-! ## Subframes of a frame object -/

/-- **A 4 KiB-aligned subrange of a frame's range is a `Small` frame in the same object.** -/
theorem FrAt.sub {H : Heap} {p bits p' bits' : U64} {k : Nat} (h : FrAt H p bits) (hp' : p'.val = p.val + k * 4096)
    (hk : k * 4096 + 4096 ≤ 2 ^ bits.val) (hb' : bits'.val = 12) : FrAt H p' bits' := by
  obtain ⟨b, kk, hb, h1, h2, h3⟩ := FrAt.def.1 h
  have e12 : 2 ^ bits'.val = 4096 := by rw [hb']; norm_num
  have hb12 : 12 ≤ bits.val := by
    by_contra hlt
    have hle : 2 ^ bits.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hle
    omega
  have hd : 4096 ∣ 2 ^ bits.val := by
    have := Nat.pow_dvd_pow 2 hb12
    norm_num at this
    exact this
  have h4 : (p.val - b.val) % 4096 = 0 := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero h3))
  refine FrAt.def.2 ⟨b, kk, hb, by omega, by omega, ?_⟩
  rw [e12]
  omega

/-- **The cap `nc` is a subframe cap of the `Large` non-device frame cap `sc`.** -/
def IsSubFr (nc sc : capability.Cap) : Prop :=
  ∃ p p' sz r r' m e a v k, sc = .Frame p sz r false m e a v ∧
    nc = .Frame p' .Small r' false false false 0#u64 0#u64 ∧ p'.val = p.val + k * 4096 ∧
    ∀ bits, capability.FrameSize.bits sz = ok bits → k * 4096 + 4096 ≤ 2 ^ bits.val

theorem smallBits {bits : U64} (h : capability.FrameSize.bits .Small = ok bits) : bits.val = 12 := by
  have e : capability.FrameSize.bits .Small = ok 12#u64 := rfl
  rw [e] at h
  have h' := okinj h
  rw [← h']
  rfl

theorem frameBits_ex (sz : capability.FrameSize) : ∃ bits, capability.FrameSize.bits sz = ok bits := by
  cases sz <;> exact ⟨_, rfl⟩

theorem FrP.sub {H : Heap} {nc sc : capability.Cap} (hs : IsSubFr nc sc) (h : FrP H sc) : FrP H nc := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  intro ptr size rights x1 x2 x3 x4 hc
  rw [hnc] at hc
  injection hc with h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2
  intro bits hb
  obtain ⟨bits0, hb0⟩ := frameBits_ex sz
  have hF := h p sz r m e a v hsc bits0 hb0
  exact FrAt.sub hF hp (hk bits0 hb0) (smallBits hb)

theorem FrOffP.sub {Cs OS : Set U64} {kb : U64} {nc sc : capability.Cap} (hs : IsSubFr nc sc)
    (h : FrOffP Cs OS kb sc) : FrOffP Cs OS kb nc := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  intro ptr size rights x1 x2 x3 x4 hc bits hb
  rw [hnc] at hc
  injection hc with h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2
  obtain ⟨bits0, hb0⟩ := frameBits_ex sz
  have hF := h p sz r m e a v hsc bits0 hb0
  have e12 : 2 ^ bits.val = 4096 := by rw [smallBits hb]; norm_num
  have hk0 := hk bits0 hb0
  refine ⟨fun y hy => ?_, RegOffK.sub hF.2 (by omega) (by omega)⟩
  have := hF.1 y hy
  omega

theorem FrUbP.sub {Ub : Set U64} {nc sc : capability.Cap} (hs : IsSubFr nc sc) (h : FrUbP Ub sc) : FrUbP Ub nc := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  intro ptr size rights x1 x2 x3 x4 hc bits hb b hal h1 h2
  rw [hnc] at hc
  injection hc with h1' h2' h3 h4 h5 h6 h7 h8
  subst h1' h2'
  obtain ⟨bits0, hb0⟩ := frameBits_ex sz
  have e12 : 2 ^ bits.val = 4096 := by rw [smallBits hb]; norm_num
  have hk0 := hk bits0 hb0
  exact h p sz r m e a v hsc bits0 hb0 b hal (by omega) (by omega)

theorem CapSrc.sub {OS : Set U64} {s0 : S} {nc sc : capability.Cap} (hs : IsSubFr nc sc) (h : CapSrc st OS s0 sc) :
    CapSrc st OS s0 nc := by
  intro Q hQ hI
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  have h0 := h Q hQ hI
  rw [hsc] at h0
  rw [hnc]
  exact hQ.sub (r' := r') k h0 hp hk

theorem IsSubFr.noAp {nc sc : capability.Cap} (hs : IsSubFr nc sc) : NoAp nc := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  intro q b h
  rw [hnc] at h
  cases h

theorem IsSubFr.ne_null {nc sc : capability.Cap} (hs : IsSubFr nc sc) : nc ≠ .Null := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  rw [hnc]
  intro h
  cases h

theorem IsSubFr.sc_ne_null {nc sc : capability.Cap} (hs : IsSubFr nc sc) : sc ≠ .Null := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  rw [hsc]
  intro h
  cases h

theorem RngKeyA.frame_not (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (a v : U64) :
    ¬ RngKeyA (.Frame p sz r d m e a v) := fun h => by
  have := h.2.2
  simp [isFrA] at this

/-- **A subframe cap is a `SubA` of its source frame cap** (`hreg`: the subframe's range does not wrap, `hwin`: it
lies in the source's). -/
theorem IsSubFr.subA {nc sc : capability.Cap} (hs : IsSubFr nc sc)
    (hreg : baseA nc ≤ topA nc) (hwin : WithinA nc sc) : SubA nc sc := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  obtain ⟨bits0, hb0⟩ := frameBits_ex sz
  have f1 := frA_size (ptr := p) (rights := r) (x3 := a) (x4 := v) (dv := false) (x1 := m) (x2 := e) (size := sz) hb0
  have f2 := frA_size (ptr := p') (rights := r') (x3 := 0#u64) (x4 := 0#u64) (dv := false) (x1 := false)
    (x2 := false) (size := .Small) (bits := 12#u64) rfl
  subst hsc hnc
  exact ⟨f2.2.2.2.2, f1.2.2.2.2, f2.2.2.2.1, f1.2.2.2.1, hwin, hreg⟩

theorem IsSubFr.alike {nc sc : capability.Cap} (hs : IsSubFr nc sc) : AlikeA nc sc := by
  obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc, hnc, hp, hk⟩ := hs
  rw [hsc, hnc]
  exact ⟨⟨fun h => absurd h (RngKeyA.frame_not _ _ _ _ _ _ _ _),
    fun h => absurd h (RngKeyA.frame_not _ _ _ _ _ _ _ _)⟩, fun h => absurd h (RngKeyA.frame_not _ _ _ _ _ _ _ _)⟩

/-! ## `insert_with_cap` of a subframe cap keeps `SysL ∧ SymL` -/

set_option maxHeartbeats 4000000 in
/-- **`insert_with_cap` of a subframe cap from its `Large` frame cap's slot keeps `SysL ∧ SymL`** (module docstring). -/
theorem cdt.insert_with_cap.sysLS (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) {x y : U64} {nc sc : capability.Cap}
    (hs : IsSubFr nc sc) (hw : CapRt.EncWf nc) (hS : SubA nc sc) (hx : x ∈ OS) (hy : y ∈ OS)
    (hyc : obj.sext48 y = ok y) (hsc : capA st s x = sc) (hy0 : capA st s y = .Null)
    (hyB : y ∉ BufS H.tcbs) (hyE : y ∉ EptS H.tcbs) (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hm := B.sys.stz.1.1
  have hSm : MdbS st OS s := hm.mdbS
  have hxy : x ≠ y := fun e => by rw [e, hy0] at hsc; exact hs.sc_ne_null hsc.symm
  have hsc0 : sc ≠ .Null := hs.sc_ne_null
  have hnc : nc ≠ .Null := hs.ne_null
  have hal : AlikeA nc sc := hs.alike
  have hnk : ¬ RngKeyA nc := by
    obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk⟩ := hs
    rw [hnc']; exact RngKeyA.frame_not _ _ _ _ _ _ _ _
  have hnz : NZA nc := by
    obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk⟩ := hs
    rw [hnc']; exact fun _ _ _ h => by cases h
  have hnu : ∀ p b i e, nc ≠ .Untyped p b i e := by
    obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk⟩ := hs
    rw [hnc']; exact fun _ _ _ _ h => by cases h
  obtain ⟨-, nn⟩ := hSm.lnk hO hx
  have hS' := hSm
  obtain ⟨G, hM, hRO, hK, hN, hC⟩ := hS'
  have hsm : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hsc]; exact hsc0⟩
  obtain ⟨G', par, hT⟩ := hm.tu
  obtain ⟨⟨-, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  obtain ⟨z0, hz0, hcz⟩ := hcd
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.mdbO hO hM hRO hK hN hC hsm hy hy0 hyc hsc hw hnc hal)
    (cdt.insert_with_cap.trSub hO hT hR hx (by rw [hsc]; exact hsc0) hy hy0 hyc hsc hw hnc hS))
    (WP.spec_and (cdt.insert_with_cap.ubF hO hSm hx hy hxy hyc hsc hsc0 hw (UB.of_not (fun p b i => hnu p b i false))
      (fun p b i e h => by have := hS.cnu; rw [h] at this; simp [isUtA] at this))
      (WP.spec_and (cdt.insert_with_cap.cov hO hCA hSm hx hy hxy hyc hsc hsc0 hw hy0 fun _ => ⟨z0, hz0, hcz.1⟩)
        (cdt.insert_with_cap.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hO B.sys.cz hSm hx hy hxy hyc hsc hsc0
          hw hy0 fun _ _ => ⟨z0, hz0, hcz⟩))))
    (spec_andA (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc hsc hsc0 hw nn)
      (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn))) ?_
  rintro s' ⟨⟨⟨m1, t2⟩, ⟨hW, u⟩, c4, cz⟩, ⟨w, -, ed, -, -, ek, -⟩, hU⟩
  have hxk : capA st s' x = capA st s x := by
    rcases hU.1 with e | ⟨p, b, j, e0, j1, es, -, -⟩
    · rw [e, hsc]
    · have h := hS.cnu
      rw [es] at h
      simp [isUtA] at h
  have hk : ∀ z ∈ OS, z ≠ y → capA st s' z = capA st s z := fun z hz e => by
    by_cases a : z = x
    · rw [a]; exact hxk
    · exact ek z hz a e
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w (fun _ _ hb' => Or.inl hb') u
  have nk : NamesKept st OS s s' := NamesKept.of_alike fun z hz hkz => by
    have hzy : z ≠ y := fun e => by rw [e, hy0] at hkz; exact RngKeyA.not_null hkz
    exact ⟨z, hz, by rw [hk z hz hzy]; exact AlikeA.refl _⟩
  have bi : BufInv st H OS s' := (BufInv.of B.cn B.bh).map fun z hz => by
    by_cases e : z = y
    · subst e
      refine Or.inr (Or.inr ⟨hyB, fun _ _ _ _ h => ?_, fun _ _ _ h => ?_⟩) <;> (rw [ed] at h; obtain ⟨p, p', sz, r, r', m, e', a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h)
    · exact Or.inr (Or.inl (hk z hz e))
  have ksk : L.ksb s' = L.ksb s := hW.1
  have ep' : EptSlot st H OS s' := B.ep.map fun z hz => by
    by_cases e : z = y
    · subst e; exact Or.inr (Or.inr hyE)
    · exact Or.inr (Or.inl (hk z hz e))
  have hFr : FrP H nc := FrP.sub hs (by rw [← hsc]; exact B.sys.fr x hx)
  have hFo : FrOffP Cs OS (L.ksb s) nc := FrOffP.sub hs (by rw [← hsc]; exact B.fo x hx)
  refine ⟨⟨⟨⟨⟨MdbST.of hO.nz ⟨_, m1⟩ t2.1, t2.2, (vzW hH ⟨hV, hZ⟩ hW u).1, (vzW hH ⟨hV, hZ⟩ hW u).2, c4⟩,
      hz.insNK hnk hnz ed hk, hks.of_ub ksk u⟩,
      CapInv.ins (P := FrP H) B.sys.fr hFr ed hk, cz,
      CapInv.ins (P := UtCP H) B.sys.ur (fun p b i d h => absurd h (hnu p b i d)) ed hk⟩,
    B.ln.ag g nk, vr', ly', bi.cn, bi.bh,
    (CapInv.ins B.ci ⟨(fun h => by obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h),
      (fun _ h => by obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h),
      (fun _ _ _ h => by obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h)⟩ ed hk).idleMv g.idle
      (g.idleSc q.idleT),
    CapInv.ins B.sc (fun _ _ h => by obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h) ed hk,
    CtOff.ks ksk (CapInv.ins B.ct (CtOffP.of_not
      (fun _ _ _ _ h => by obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h)
      (fun _ _ _ h => by obtain ⟨p, p', sz, r, r', m, e, a, v, k, hsc', hnc', hp, hk'⟩ := hs; rw [hnc'] at h; cases h)) ed hk),
    FrOff.ks ksk (CapInv.ins B.fo hFo ed hk),
    ep',
    B.ipc.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy)⟩, y'⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
