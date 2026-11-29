/-
P1 (aarch64, gen 70): **a cap-local invariant through the deletion tops and the CNode decode; `UtRV` there**
(Architect ruling of 2026-11-28 11:32Z, item 2: deletion is monotone for `UtRV`, the heap `H` fixed).

* **`LoopMZ.frS2ZC`**: MdbCovZD's loop field (`LoopMZ.covZ` over MdbFrK's `LoopMZ.frS2`) with MdbCapI's `CapInv P`
  added below `CoverZ` (`LoopMZ.ciM`), for any `P` holding of `Null` and every `Zombie`.
* Tops (`DelZF ∧ CoverZ ∧ CapInv P` before ⇒ after; hypotheses those of MdbCovZD's `…VFZ` tops): **`cdt.delete.zqIGTmdbSTVFZC`**,
  **`cdt.delete_deferred.zqGmdbSTVFZC`**, **`cdt.delete.zqETMVFZC`**, **`threadQETMVFZC`**, **`zqETRMVFZC`**,
  **`threadQETRMVFZC`**. At `P := UtCP H` (MdbUtV: `UtCP.null`, `UtCP.zombie`) they carry `UtRV H` (the heap is the
  deletion's `H`): **`cdt.delete.zqIGTmdbSTVFZU`** (the exposed deletion) as the instance written out.
* CNode Copy / Mint / Move / Mutate / Rotate: **`cnode.decode.cnode_ur`** (MdbCapI's `cnode.decode.cnode_ci` at
  `UtCP.fe`: the decode keeps every untyped's `(p, sb, dev)`).

With MdbUtV (boot `UtRV.empty`, retype `untyped.retype.ur` / `urU`, the reset in MdbUtR's `stZFCRU` / `stZFCRdU`) and
MdbUtR's `untyped.decode.stZFCRU`, `UtRV` holds across boot, retype, the reset, the CNode operations and deletion.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbCovZD
import Fl4ProofsA64.P1.MdbUtV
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

section fld
variable {D Fp : Set U64} {Pt : Set U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **MdbCovZD's loop field with `CapInv P`** (module docstring). -/
theorem LoopMZ.frS2ZC {Ty : S → Prop} {K : capability.Cap → Prop} {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs Fp Ty (L.ksb s0))
      (fun s x p t n => (ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) (EmC st OS)
      (fun s' => (((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ CapInv st P OS s') ∧
        CoverZ st OS s') :=
  LoopMZ.covZ hP hO hA hV hDO hDC hR hK hTy hW hIO hap
    (LoopMZ.ciM hP0 hPz hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.frS2 hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) fun _ m => m.1.1.1.1.mdbS)
    fun _ m => m.1.1.1.1.1

end fld

section zq
variable {D Fp : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **gen 41's exposed deletion keeps `DelZF ∧ CoverZ ∧ CapInv P`** (module docstring). -/
theorem cdt.delete.zqIGTmdbSTVFZC {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs Fp I Is s) (hX : XQ st K Vc D H.scs Fp I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) (hCI : CapInv st P OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧ CoverZ st OS r.2.1 ∧ CapInv st P OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY
    (LoopMZ.frS2ZC hP0 hPz hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) ⟨⟨hd.start, hCI⟩, hCZ⟩)
    fun _ ⟨j, y, ⟨m, ci⟩, c⟩ => ⟨j, y, DelZF.fin hH h j hUb hd m, c, ci⟩

set_option maxHeartbeats 1000000 in
/-- **gen 39's deferred deletion keeps `DelZF ∧ CoverZ ∧ CapInv P`** (module docstring). -/
theorem cdt.delete_deferred.zqGmdbSTVFZC {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hy : y ∈ D)
    (hD : DomQ st K Vc D H.scs Fp I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) (hCI : CapInv st P OS s) :
    cdt.delete_deferred st ar s a y ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        DomQ st K Vc D H.scs Fp I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ DelZF st H Cs OS r.2.1 ∧ CoverZ st OS r.2.1 ∧ CapInv st P OS r.2.1 ∧
        (r.1 = .Ok () → EndE st y r.2.1) ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY
    (LoopMZ.frS2ZC hP0 hPz hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) ⟨⟨hd.start, hCI⟩, hCZ⟩)
    fun _ ⟨j, d, o, i, is, y, ⟨⟨m, ci⟩, c⟩, e⟩ => ⟨j, d, o, i, is, y, DelZF.fin hH h j hUb hd m, c, ci, e⟩

end zq

section del
variable {D Fp : Set U64} {Pp Tb Pt Hr Te : Set U64} {Lv Re bits : U64 → Nat}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETM` keeping `DelZF ∧ CoverZ ∧ CapInv P`** (module docstring). -/
theorem cdt.delete.zqETMVFZC {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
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
    (hCZ : CoverZ st OS s) (hCI : CapInv st P OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ∧ CapInv st P OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2ZC hP0 hPz hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) ⟨⟨hd.start, hCI⟩, hCZ⟩)
    fun _ ⟨j, y, z, ⟨m, ci⟩, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c, ci⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETM` keeping `DelZF ∧ CoverZ ∧ CapInv P`.** -/
theorem cdt.delete.threadQETMVFZC {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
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
    (hCZ : CoverZ st OS s) (hCI : CapInv st P OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ∧ CapInv st P OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid hpF hcov
    (LoopMZ.frS2ZC hP0 hPz hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) ⟨⟨hd.start, hCI⟩, hCZ⟩)
    fun _ ⟨j, y, z, ⟨m, ci⟩, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c, ci⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETRM` keeping `DelZF ∧ CoverZ ∧ CapInv P`.** -/
theorem cdt.delete.zqETRMVFZC {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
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
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) (hCI : CapInv st P OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ∧ CapInv st P OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETRGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2ZC hP0 hPz hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) ⟨⟨hd.start, hCI⟩, hCZ⟩)
    fun _ ⟨j, y, z, ⟨m, ci⟩, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c, ci⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETRM` keeping `DelZF ∧ CoverZ ∧ CapInv P`.** -/
theorem cdt.delete.threadQETRMVFZC {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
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
    (hCZ : CoverZ st OS s) (hCI : CapInv st P OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧
        CoverZ st OS r.2.1 ∧ CapInv st P OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETRGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid hpF hcov
    (LoopMZ.frS2ZC hP0 hPz hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) ⟨⟨hd.start, hCI⟩, hCZ⟩)
    fun _ ⟨j, y, z, ⟨m, ci⟩, c⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m, c, ci⟩

end del

section zqU
variable {D Fp : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

/-- **gen 41's exposed deletion keeps `DelZF ∧ CoverZ ∧ UtRV`** (`zqIGTmdbSTVFZC` at `UtCP H`). -/
theorem cdt.delete.zqIGTmdbSTVFZU (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs Fp I Is s) (hX : XQ st K Vc D H.scs Fp I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) (hCZ : CoverZ st OS s) (hU : UtRV st H OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        DelZF st H Cs OS r.2.1 ∧ CoverZ st OS r.2.1 ∧ UtRV st H OS r.2.1 ⦄ :=
  cdt.delete.zqIGTmdbSTVFZC (UtCP.null H) (UtCP.zombie H) hP hH hO hA hV hDO hDC hUb hR hK hTy hW hIO hap h hx hxI
    hD hX hI hIs hN hY hd hCZ hU

end zqU

section cn

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `UtRV`** (module docstring). -/
theorem cnode.decode.cnode_ur {A : Type _} {ar : machine.Arch A} {Hu : Heap}
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) (hR : UtRV st Hu OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => UtRV st Hu OS s' ⦄ :=
  cnode.decode.cnode_ci (P := UtCP Hu) (fun e h => UtCP.fe e h) hO hW q hT hm hR a hl c hc hx

end cn

end ST
end R
end W7

end

end Fl4ProofsA64.P1
