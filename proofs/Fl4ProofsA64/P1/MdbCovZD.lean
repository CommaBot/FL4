/-
P1 (aarch64, gen 66): **`CoverZ` through the deletion tops** (ruling of 2026-11-28 08:54Z, item 1) — MdbFrK's six
`DelZF` tops with `CoverZ` carried beside (`DelZF ∧ CoverZ` before ⇒ after): the loops of QueueZombieQ's `LoopME`
form (`cdt.delete.zqIGTME`, `cdt.delete_deferred.zqGME`, MdbFinR's gen 66 `…GE` tops) at MdbCovZL's
`LoopMZ.covZ` over MdbFrK's `LoopMZ.frS2` field.

* **`cdt.delete.zqIGTmdbSTVFZ`**, **`cdt.delete_deferred.zqGmdbSTVFZ`** (the deferred one also with its `EndE` post),
  **`cdt.delete.zqETMVFZ`**, **`threadQETMVFZ`**, **`zqETRMVFZ`**, **`threadQETRMVFZ`**; `CoverA` after by
  `CoverZ.toA`.
* **`untyped.retype.covZD`**: a non-reset retype whose destination comes from `retype_dest` keeps `CoverZ` (MdbCovR's
  `untyped.retype.covR` at `CovZ`, each destination slot covered by the held CNode cap, MdbCovL's `SlotCov.covC`);
  with MdbCovZ's CNode decode tops and `CoverZ.empty` (boot) `CoverZ` / `CoverA` now hold across boot, retype, the
  CNode operations and the deletion loops.

No named premise; hypotheses those of the `…VF` tops / `untyped.retype.stAD` plus `CoverZ` at the start.
-/
import Fl4ProofsA64.P1.MdbCovZL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

section zq
variable {D Fp : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **gen 41's exposed deletion keeps `DelZF ∧ CoverZ`** (module docstring). -/
theorem cdt.delete.zqIGTmdbSTVFZ (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs Fp I Is s) (hX : XQ st K Vc D H.scs Fp I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧ CoverZ st OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY
    (LoopMZ.covZ hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.frS2 hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) fun _ m => m.1.1.1.1) ⟨hd.start, hCZ⟩)
    fun _ ⟨j, y, m, c⟩ => ⟨j, y, DelZF.fin hH h j hUb hd m, c⟩

set_option maxHeartbeats 1000000 in
/-- **gen 39's deferred deletion keeps `DelZF ∧ CoverZ`** (module docstring). -/
theorem cdt.delete_deferred.zqGmdbSTVFZ (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hy : y ∈ D)
    (hD : DomQ st K Vc D H.scs Fp I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) :
    cdt.delete_deferred st ar s a y ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        DomQ st K Vc D H.scs Fp I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ DelZF st H Cs OS r.2.1 ∧ CoverZ st OS r.2.1 ∧
        (r.1 = .Ok () → EndE st y r.2.1) ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY
    (LoopMZ.covZ hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.frS2 hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) fun _ m => m.1.1.1.1) ⟨hd.start, hCZ⟩)
    fun _ ⟨j, d, o, i, is, y, ⟨m, c⟩, e⟩ => ⟨j, d, o, i, is, y, DelZF.fin hH h j hUb hd m, c, e⟩

end zq

section del
variable {D Fp : Set U64} {Pp Tb Pt Hr Te : Set U64} {Lv Re bits : U64 → Nat}
variable {A : Type _} {ar : machine.Arch A}

/-- The loop field the S2 tops run: MdbFrK's `LoopMZ.frS2` with `CoverZ` (`LoopMZ.covZ`). -/
theorem LoopMZ.frS2Z {Ty : S → Prop} {K : capability.Cap → Prop} (hP : P0.ArchTotal ar)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs Fp Ty (L.ksb s0))
      (fun s x p t n => (ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) (EmC st OS)
      (fun s' => ((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ CoverZ st OS s') :=
  LoopMZ.covZ hP hO hA hV hDO hDC hR hK hTy hW hIO hap (LoopMZ.frS2 hP hO hA hV hDO hDC hR hK hTy hW hIO hap s)
    fun _ m => m.1.1.1.1

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETM` keeping `DelZF ∧ CoverZ`** (module docstring). -/
theorem cdt.delete.zqETMVFZ (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s) (hd : DelZF st H Cs OS s)
    (hCZ : CoverZ st OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2Z hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) ⟨hd.start, hCZ⟩)
    fun _ ⟨j, y, z, m, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETM` keeping `DelZF ∧ CoverZ`.** -/
theorem cdt.delete.threadQETMVFZ (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ Fp)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (hd : DelZF st H Cs OS s)
    (hCZ : CoverZ st OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid hpF hcov
    (LoopMZ.frS2Z hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) ⟨hd.start, hCZ⟩)
    fun _ ⟨j, y, z, m, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETRM` keeping `DelZF ∧ CoverZ`.** -/
theorem cdt.delete.zqETRMVFZ (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETRGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2Z hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) ⟨hd.start, hCZ⟩)
    fun _ ⟨j, y, z, m, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETRM` keeping `DelZF ∧ CoverZ`.** -/
theorem cdt.delete.threadQETRMVFZ (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ Fp)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (hd : DelZF st H Cs OS s)
    (hCZ : CoverZ st OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETRGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid hpF hcov
    (LoopMZ.frS2Z hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) ⟨hd.start, hCZ⟩)
    fun _ ⟨j, y, z, m, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c⟩

end del

section ret
variable {A : Type _} {ar : machine.Arch A}

/-- **A non-reset retype with its destination from `retype_dest` keeps `CoverZ`** (module docstring). -/
theorem untyped.retype.covZD {Sg : Set U64} (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} (hSt : StA st H OS s) (hCZ : CoverZ st OS s) (a : A)
    {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (nt us dcn off len base : U64) (device : Bool) (hdv : device = dev) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : base.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hnA : Aligned (nwA st s)) (hnC : ¬ W7.CapW H.tcbs H.omega Sg (nwA st s))
    (hnF : ∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false →
      (nwA st s).val < p.val + i.val ∨ p.val + 2 ^ b.val ≤ (nwA st s).val)
    (hhd0 : L.mem s (nwA st s) = 0#u64 ∨ H (L.mem s (nwA st s)) = some .tcb)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64)
    (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s) {x idx dep : U64} (hx : x ∈ OS)
    (hd : untyped.retype_dest st s x idx dep off len = ok (.Ok dcn)) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => r.1 = .Ok () ∧
      CoverZ st OS r.2.1 ⦄ := by
  obtain ⟨hS, -, hV, hUZ, -⟩ := hSt
  obtain ⟨G, par, hM, -, -, hN, -, hTr, hU⟩ := id hS
  have hdc' := untyped.retype_dest.covC hO hT hS hx hd
  exact untyped.retype.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hA hH hO ⟨hM, hTr, hU⟩ hN hV hUZ hCZ a hsrc
    hcs nt us dcn off len base device hdv hn hz hdev hal hfi hA0 hAw hnA hnC hnF hhd0 (fun j hj => (hdc' j hj).1)
    hdn hdc hinj hcan hus fun j hj => (hdc' j hj).2.elim fun z ⟨hz, _, _, _, _, e, hc⟩ =>
      ⟨z, hz, by rw [e]; exact CovZ.cnode hc⟩

end ret

end ST
end R
end W7

end

end Fl4ProofsA64.P1
