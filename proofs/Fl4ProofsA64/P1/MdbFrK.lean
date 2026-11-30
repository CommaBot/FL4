/-
P1 (aarch64, gen 64): **the VZ deletion tops with no `hFw`** — gen 63's six MdbUZD tops at the heap's sets, their
`hFw` (every `HW` word `NodeOffA`) discharged inside from carried facts, and `FrameOK` (MdbNHO) carried through the
deletion loop as a state invariant.

* **The ghost `Ub` binding** (Architect ruling 2026-11-28 07:33Z, guardrail 1, the *pair* form): the tops take the
  state-free placement **`hUb : ∀ b ∈ Ub, b ∈ H.omega`** (the user-frame words are heap words); the other half,
  "every live run frame lies in `Ub`", is `VcTy.buf`, already in `JV`. `hUb` mentions no state, so nothing has to
  carry it across deletion steps (no fixed-`Ub` `UbFr` across a Frame cap's deletion). It is discharged at any one
  state where `Ub` is covered by live non-device frames and `FrameOK` holds (**`UbOm.of_fr`**, from MdbNHO's
  `UbFr.omega`), in particular for **`Ub := FrameWords OS s0`** (the aligned words of the live non-device frames at
  `s0`, **`FrameWords.ubFr`** / **`FrameWords.om`**): `FrameOK s0` alone discharges it.
* **`FrameOK` along the deletion loop**: every loop step's cap map keeps each `OS` slot's cap, nulls it, writes a
  `Zombie`, or copies another `OS` slot's cap (**`FrameOK.cm`**): `fin` (`finXQG`'s `OKA`, **`FrameOK.oka`**),
  `setz` (**`obj.Slot.set_cap.frZ`**), `swap` (**`cdt.cap_swap_for_delete.fr`**, `cdt.swap.lrWF`'s exchange),
  `pre` (`OSKeep`), `emp` (`cdt.empty_slot.capsJ`). **`LoopMZ.frM`** adds `FrameOK Hf` to any `LoopMZ` field whose
  invariant gives `MdbS`.
* (gen 70) The `FrameOK` steps and `LoopMZ.frM` are MdbCapI's cap-local forms at `FrP` (proofs moved there,
  statements unchanged).
* **`DelZF H Cs OS s`** := `(MdbST ∧ UtRev) ∧ ValidUntypedA H ∧ UtZeroA ∧ KsOffA Cs ∧ FrameOK H` (the deletion
  bundle; `KsOffA` after by `KsOffA.of_ub`, the `ks` base kept by `JV`).
* **Tops** (`DelZF` before ⇒ after, at `T Ω Sg Scs Z := H.tcbs H.omega H.frame H.scs H.scBits`, `HeapOK H`, `hUb`;
  no `hFw`): **`cdt.delete.zqIGTmdbSTVF`**, **`cdt.delete_deferred.zqGmdbSTVF`**, **`cdt.delete.zqETMVF`**,
  **`threadQETMVF`**, **`zqETRMVF`**, **`threadQETRMVF`** (gen 63's `…VZ` tops' loops with `LoopMZ.frM` over
  `LoopMZ.nhQ`, `hFw` by MdbNHO's `HW.off`).

No named premise; new definitions and theorems only. The old `…VZ` tops (with `hFw`) are unchanged.
(gen 100) `threadQETMVF` / `threadQETRMVF`: `p ∉ BufS H.tcbs` from `HeapOK` (**`thread_notBufS`**), the deleted
slot's `hxB : x ∉ BufS H.tcbs` a hypothesis (MdbBufH's `BufHold` is downstream).
-/
import Fl4ProofsA64.P1.MdbCapI
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## The `Ub` binding -/

/-- The aligned words of the live non-device frames of `OS` at `s`. -/
def FrameWords (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Set U64 :=
  {b | Aligned b ∧ ∃ y ∈ OS, ∃ ptr size rights x1 x2 x3 x4 bits,
    capA st s y = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
    ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val}

theorem FrameWords.ubFr (s : S) : UbFr st OS (FrameWords st OS s) s := fun _ hb => hb.2

/-- **`hUb` from `FrameOK` and a `Ub` covered by live frames at one state** (MdbNHO's `UbFr.omega`). -/
theorem UbOm.of_fr (hH : HeapOK H) {s : S} (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s)
    (hal : ∀ b ∈ Ub, Aligned b) : ∀ b ∈ Ub, b ∈ H.omega :=
  fun b hb => (UbFr.omega hH hF hU hal b hb).1

/-- **`Ub := FrameWords s0`**: `FrameOK s0` alone gives `hUb`. -/
theorem FrameWords.om (hH : HeapOK H) {s : S} (hF : FrameOK st H OS s) :
    ∀ b ∈ FrameWords st OS s, b ∈ H.omega :=
  UbOm.of_fr hH hF (FrameWords.ubFr s) fun _ hb => hb.1

/-! ## `FrameOK` along the loop's steps -/

/-- **`FrameOK` along a cap map that keeps, nulls, writes a `Zombie` or copies an `OS` slot's cap.** -/
theorem FrameOK.cm {Hf : Heap} {s s' : S} (h : FrameOK st Hf OS s)
    (hc : ∀ y ∈ OS, capA st s' y = .Null ∨ (∃ p t n, capA st s' y = .Zombie p t n) ∨
      ∃ y0 ∈ OS, capA st s' y = capA st s y0) : FrameOK st Hf OS s' :=
  CapInv.cm (P := FrP Hf) h (FrP.null Hf) (FrP.zombie Hf) hc

theorem FrameOK.oka {Hf : Heap} {kb : U64} {s s' : S} (h : FrameOK st Hf OS s) (k : OKA st OS kb s s') :
    FrameOK st Hf OS s' := CapInv.oka (P := FrP Hf) h (FrP.null Hf) (FrP.zombie Hf) k

theorem FrameOK.keepO {Hf : Heap} {s s' : S} (h : FrameOK st Hf OS s) (k : OSKeep st OS s s') :
    FrameOK st Hf OS s' := CapInv.keepO (P := FrP Hf) h k

theorem FrameOK.emptied {Hf : Heap} {s s' : S} {x : U64} (h : FrameOK st Hf OS s)
    (hcr : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) (hx0 : capA st s' x = .Null) : FrameOK st Hf OS s' :=
  CapInv.emptied (P := FrP Hf) h (FrP.null Hf) hcr hx0

/-- **A `Zombie` write keeps `FrameOK`.** -/
theorem obj.Slot.set_cap.frZ {Hf : Heap} (hO : OSOK T Ω Sg OS) {s : S} {x p t n : U64} (hx : x ∈ OS)
    (hp : Canon p) (h : FrameOK st Hf OS s) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => FrameOK st Hf OS s' ⦄ :=
  obj.Slot.set_cap.ciZ (P := FrP Hf) hO hx hp h (FrP.null Hf) (FrP.zombie Hf)

/-- **`cap_swap_for_delete` keeps `FrameOK`** (the two caps exchanged). -/
theorem cdt.cap_swap_for_delete.fr {Hf : Heap} (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s) {x1 x2 : U64}
    (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (h : FrameOK st Hf OS s) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => FrameOK st Hf OS s' ⦄ :=
  cdt.cap_swap_for_delete.ci (P := FrP Hf) hO hS hx1 hx2 hs1 hs2 h

section steps
variable {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`FrameOK Hf` added to a `LoopMZ` field whose invariant gives `MdbS`** (module docstring). -/
theorem LoopMZ.frM {M : S → Prop} {Hf : Heap} (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS)
    (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0))
      (fun s x p t => ZrA st OS s x p t ∧ ZrT st s x p t) M) (hMS : ∀ s, M s → MdbS st OS s) :
    LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0))
      (fun s x p t => ZrA st OS s x p t ∧ ZrT st s x p t) (fun s => M s ∧ FrameOK st Hf OS s) :=
  LoopMZ.ciM (P := FrP Hf) (FrP.null Hf) (FrP.zombie Hf) hP hO hA hV hDO hDC hR hK hTy hW hIO hap hM hMS

end steps

/-! ## The tops -/

/-- **The deletion bundle** (module docstring). -/
def DelZF (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s : S) : Prop :=
  (MdbST st OS s ∧ UtRev st OS s) ∧ ValidUntypedA st H OS s ∧ UtZeroA st OS s ∧ KsOffA st Cs OS s ∧
    FrameOK st H OS s

/-- The loop invariant the tops run, at its start. -/
theorem DelZF.start {s : S} (h : DelZF st H Cs OS s) :
    ((((MdbST st OS s ∧ UtRev st OS s) ∧ UBm st OS s s) ∧
      NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s) ∧ FrameOK st H OS s) :=
  ⟨⟨⟨h.1, UBm.refl s⟩, WritesIn.refl _ _⟩, h.2.2.2.2⟩

/-- **The bundle at the loop's end**: `hFw` discharged by `HW.off` at the start `s` (module docstring). -/
theorem DelZF.fin (hH : HeapOK H) {s0 s s' : S}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s)
    (h' : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s')
    (hUb : ∀ b ∈ Ub, b ∈ H.omega) (hd : DelZF st H Cs OS s)
    (m : (((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
      NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') :
    DelZF st H Cs OS s' := by
  obtain ⟨⟨⟨m1, u⟩, w⟩, f⟩ := m
  obtain ⟨-, hv, hz, hK, -⟩ := hd
  obtain ⟨Ac', hb⟩ := h.1.parts
  have hFw := HW.off hH hv hK hb.1.choose_spec.choose_spec (fun b hv => (VcTy.w h.2 hv).2.1) hUb
  exact ⟨m1, hv.of_ub (fun _ _ e => e) u, UtZeroA.ofNH hz w hFw u, hK.of_ub (h'.ksb.trans h.ksb.symm) u, f⟩

section zq
variable {D : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **gen 41's exposed deletion keeps `DelZF`, no `hFw`** (module docstring). -/
theorem cdt.delete.zqIGTmdbSTVF (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hX : XQ st K Vc D H.scs H.tcbs I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        DelZF st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTMZ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY
    (LoopMZ.frM hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.nhQ (Q := UBm st OS s) hP hO hA hV hDO hDC hR hK hTy hW hIO hap (fun _ _ h1 h2 => h1.trans h2) s)
      fun _ m => m.1.1.1.mdbS) hd.start)
    fun _ ⟨j, y, m⟩ => ⟨j, y, DelZF.fin hH h j hUb hd m⟩

set_option maxHeartbeats 1000000 in
/-- **gen 39's deferred deletion keeps `DelZF`, no `hFw`** (module docstring). -/
theorem cdt.delete_deferred.zqGmdbSTVF (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hy : y ∈ D)
    (hD : DomQ st K Vc D H.scs H.tcbs I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hd : DelZF st H Cs OS s) :
    cdt.delete_deferred st ar s a y ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ DelZF st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGMZ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY
    (LoopMZ.frM hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.nhQ (Q := UBm st OS s) hP hO hA hV hDO hDC hR hK hTy hW hIO hap (fun _ _ h1 h2 => h1.trans h2) s)
      fun _ m => m.1.1.1.mdbS) hd.start)
    fun _ ⟨j, d, o, i, is, y, m⟩ => ⟨j, d, o, i, is, y, DelZF.fin hH h j hUb hd m⟩

end zq

section del
variable {D : Set U64} {Pp Tb Pt Hr Te : Set U64} {Lv Re bits : U64 → Nat}
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 100) **A thread cap's object is no IPC-buffer slot** (`DelCapOK`: `p ∈ H.tcbs`; QueueZombieB's
`tcb_notBufS`). -/
theorem thread_notBufS (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) {x p : U64} (hx : x ∈ OS)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) : p ∉ BufS H.tcbs :=
  tcb_notBufS hH (((h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)).1.2.2.2.2.2 p rfl)

/-- The `S2Q` loop field the four MdbFinR tops run (`FinKT` / `TyK` given). -/
theorem LoopMZ.frS2 {Ty : S → Prop} {K : capability.Cap → Prop} (hP : P0.ArchTotal ar)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (s : S) :
    LoopMZ st ar OS D (JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) (fun s x p t => ZrA st OS s x p t ∧ ZrT st s x p t)
      (fun s' => ((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s')) :=
  LoopMZ.frM hP hO hA hV hDO hDC hR hK hTy hW hIO hap
    (LoopMZ.nhQ (Q := UBm st OS s) hP hO hA hV hDO hDC hR hK hTy hW hIO hap (fun _ _ h1 h2 => h1.trans h2) s)
    fun _ m => m.1.1.1.mdbS

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETM` keeping `DelZF`, no `hFw`** (module docstring). -/
theorem cdt.delete.zqETMVF (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s) (hd : DelZF st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ DelZF st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETG hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2 hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) hd.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETM` keeping `DelZF`, no `hFw`.** -/
theorem cdt.delete.threadQETMVF (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hxB : x ∉ BufS H.tcbs)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (hd : DelZF st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ DelZF st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETG hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid (thread_notBufS hH h hx hc) hxB hcov
    (LoopMZ.frS2 hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) hd.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETRM` keeping `DelZF`, no `hFw`.** -/
theorem cdt.delete.zqETRMVF (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (hd : DelZF st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        DelZF st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETRG hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2 hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) hd.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETRM` keeping `DelZF`, no `hFw`.** -/
theorem cdt.delete.threadQETRMVF (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hxB : x ∉ BufS H.tcbs)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (hd : DelZF st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        DelZF st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETRG hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid (thread_notBufS hH h hx hc) hxB hcov
    (LoopMZ.frS2 hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) hd.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, DelZF.fin hH h j hUb hd m⟩

end del

end ST
end R
end W7

end

end Fl4ProofsA64.P1
