/-
P1 (aarch64, gen 159, cleanup item 5): **the generic in-place `set_cap` step `obj.Slot.set_cap.sysLG`**, moved here
from MdbVsUnmQ (gen 158) upstream of MdbAsidA, so that MdbAsidA's `obj.Slot.set_cap.sysLA` is its projection
(statement unchanged): `set_cap` of a cap `nc` into an `OS` slot `x` holding `c`, the cap read back `dc` with
`InsC dc c` and the per-cap facts the invariants read (`FrP`, `UtCP`, `CnOP`, `IdP`, `ScCapP`, `CtOffP`, `FrOffP`,
`VcCapP`, the `BufCap` of a buffer slot, the `EptCap` of an EPT slot), keeps `SysL ∧ SymL ∧ VcCap` and `BlkOK`.
The body is gen 158's (MdbAsidA's former `sysLA` body with `VsRootK` replaced by those facts), unchanged.

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.MdbIrqH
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

/-! ## The in-place `set_cap`, generic -/

set_option maxHeartbeats 4000000 in
/-- **`set_cap` in place keeps `SysL ∧ SymL ∧ VcCap` and `BlkOK`** for any new cap with the per-cap facts the
invariants read (module docstring; MdbAsidA's `sysLA` body). -/
theorem obj.Slot.set_cap.sysLG (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x : U64} {c nc dc : capability.Cap} (hx : x ∈ OS) (hc : capA st s x = c)
    (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) (C : InsC dc c)
    (hnc : dc ≠ .Null) (hfr : FrP H dc) (hut : UtCP H dc) (hcn : CnOP H dc)
    (hid : IdP (L.idleW s) (L.mem s (scA (L.idleW s))) dc) (hsc : ScCapP H.scs dc)
    (hct : CtOffP (L.ksb s) dc) (hfo : FrOffP Cs OS (L.ksb s) dc) (hvc : VcCapP Vc dc)
    (hxB : x ∈ BufS H.tcbs → BufCap dc) (hxE : x ∉ EptS H.tcbs ∨ EptCap dc) :
    obj.Slot.set_cap st x s nc ⦃ s' => (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ capA st s' x = dc ∧
      ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have w0 := obj.Slot.set_cap.capw (st := st) (s := s) (c := nc) (hO.slot x hx)
  rw [set_cap_eq (CapRt.encode_eq nc), WP.spec_ok] at w0 ⊢
  generalize hs' : L.wr (L.wr s x ⟨(CapRt.encodeF nc).1⟩) (wa x 8#u64) ⟨(CapRt.encodeF nc).2⟩ = s' at w0
  have hd : capability.Cap.decode ⟨(CapRt.encodeF nc).1⟩ ⟨(CapRt.encodeF nc).2⟩ = ok dc := by
    rw [CapRt.decode_eq]; exact congrArg ok hdc
  have ed : capA st s' x = dc := by rw [← hs']; exact capA_wr2_self hO hx hd
  have hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := fun y hy e => by
    rw [← hs']; exact capA_wr2_other hO hx hy e
  have hc0 : capA st s x ≠ .Null := by rw [hc]; exact C.nn
  have hkey : RngKeyA dc ↔ RngKeyA (capA st s x) := by rw [hc]; exact C.al.1
  have hcl : RngKeyA (capA st s x) → clsA dc = clsA (capA st s x) := fun h => by rw [hc] at h ⊢; exact (C.al.2 h).1
  have hpk : RngKeyA (capA st s x) → ptrA dc = ptrA (capA st s x) ∧ kindA dc = kindA (capA st s x) := fun h =>
    ⟨ptrA_of_cls (hcl h), by rw [hc] at h ⊢; exact (C.al.2 h).2⟩
  have hua : UA dc (capA st s x) := by rw [hc]; exact C.ua
  -- the cap map and the frame
  have u : UBm st OS s s' := fun y hy => by
    by_cases e : y = x
    · subst e; exact ⟨y, hy, by rw [ed, hc]; exact C.ub⟩
    · exact ⟨y, hy, by rw [hk y hy e]; exact UB.refl _⟩
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w0 fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w0 (fun _ _ hb' => Or.inl hb') u
  have ksk : L.ksb s' = L.ksb s := w0.1
  -- the MDB
  obtain ⟨⟨hm, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  obtain ⟨G, par, hM, hRO, hKd, hN, hC, hT, hU⟩ := hm
  have hG : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have hT' := TreeA.set_cap hO (⟨hM, hT, hU⟩ : TreeA st OS G par s) hx hd hnc hc0 hua
  rw [hs'] at hT'
  have hm' : MdbST st OS s' := by
    rw [← hs']
    exact ⟨G, par, hM.set_cap hO hx hd hnc hc0, hRO.set_cap hO hG hx hd hkey hcl, hKd.set_cap hO hx hd hkey hpk,
      hN.set_cap hO hx hd hnc, hC.set_cap hO hx hd hkey hcl, hT, by rw [hs']; exact hT'.ut⟩
  have hR' : UtRev st OS s' := fun v hv hcv => by
    have e24 := (set_cap_links (st := st) (s := s) (w0 := ⟨(CapRt.encodeF nc).1⟩)
      (w1 := ⟨(CapRt.encodeF nc).2⟩) hO hx v hv).2
    rw [hs'] at e24
    rw [revocable_congr e24]
    by_cases e : v = x
    · rw [e, ed, C.ua.isut, C.ut] at hcv; cases hcv
    · rw [hk v hv e] at hcv; exact hR v hv hcv
  -- the covers
  have stepR : ∀ {R : capability.Cap → U64 → Prop}, (∀ y, R c y → R dc y) → CoverR R st OS s → CoverR R st OS s' :=
    fun hRc h => CoverR.stepG h ksk (fun z hz _ => ⟨z, hz, fun y hy => by
        by_cases e : z = x
        · subst e; rw [ed]; rw [hc] at hy; exact hRc y hy
        · rw [hk z hz e]; exact hy⟩)
      (fun y hy _ _ => Or.inl (by
        by_cases e : y = x
        · subst e; exact hc0
        · rw [← hk y hy e]; assumption))
  have hCA' : CoverA st OS s' := stepR (fun y h => CovBy.ua C.ua h) hCA
  have hcz' : CoverZ st OS s' := stepR (fun y h => CovZ.uaF C.ua C.fe C.al h) B.sys.cz
  -- `ZombiesFinal`
  have hz' : ZombiesFinal st OS s' := by
    intro z hzO p t n hcz v hv hvz hkv
    have hzx : z ≠ x := fun e => by rw [e, ed] at hcz; exact C.nz p t n hcz
    rw [hk z hzO hzx] at hcz
    by_cases e : v = x
    · subst e
      rw [ed] at hkv ⊢
      have hk0 := hkey.1 hkv
      rw [(hpk hk0).1]
      exact hz z hzO p t n hcz v hv hvz hk0
    · rw [hk v hv e] at hkv ⊢; exact hz z hzO p t n hcz v hv hvz hkv
  -- the cap-predicate fields
  have hP : ∀ {P : capability.Cap → Prop}, P dc → ∀ {s1 : S}, CapInv st P OS s1 →
      (capA st s' x = dc ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s1 y) → CapInv st P OS s' :=
    fun hp _ h e => CapInv.ins h hp e.1 e.2
  have e0 : capA st s' x = dc ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := ⟨ed, hk⟩
  have bi : BufInv st H OS s' := fun y hy => by
    by_cases e : y = x
    · subst e; rw [ed]; exact ⟨hcn, hxB⟩
    · rw [hk y hy e]; exact BufInv.of B.cn B.bh y hy
  have ep' : EptSlot st H OS s' := fun y hy hE => by
    by_cases e : y = x
    · subst e; rw [ed]; exact hxE.resolve_left (fun h => h hE)
    · rw [hk y hy e]; exact B.ep y hy hE
  refine ⟨⟨⟨⟨⟨⟨hm', hR', (vzW hH ⟨hV, hZ⟩ w0 u).1, (vzW hH ⟨hV, hZ⟩ w0 u).2, hCA'⟩, hz', hks.of_ub ksk u⟩,
      hP (P := FrP H) hfr B.sys.fr e0, hcz', hP (P := UtCP H) hut B.sys.ur e0⟩,
    B.ln.ag g (NamesKept.of_alike fun z hzO _ => ⟨z, hzO, by
      by_cases e : z = x
      · subst e; rw [ed, hc]; exact C.al
      · rw [hk z hzO e]; exact AlikeA.refl _⟩), vr', ly', bi.cn, bi.bh,
    (hP hid B.ci e0).idleMv g.idle (g.idleSc q.idleT),
    hP hsc B.sc e0,
    CtOff.ks ksk (hP hct B.ct e0),
    FrOff.ks ksk (hP hfo B.fo e0),
    ep', B.ipc.keep (IbK.of_w q.tcbs w0 fun y hy => ib_not_cw q hy)⟩, y',
    hP hvc V e0⟩,
    (blk_of_capw hb.blk w0 fun _ h => h).1, ed, hk⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
