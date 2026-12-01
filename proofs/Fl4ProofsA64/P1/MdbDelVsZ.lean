/-
P1 (aarch64, A64-S1A gen 29, Architect 21:41Z, D1): **the `VsZ` carry through the deletion loop**, at a family of
placements, and the deletion family's zero record (MdbArmVsG's `ArmVsZ`) at every placement of MdbArmVs's clause.

With MdbPoolDelR's widened class fact `FinKZ st ar kb Pt Ty K` (a `K` finaliser is a `VsZ kb Pt` step), every step
of the Zombie loop keeps or zeroes the `VsR` words of a placement `Pt'` for which, at the step's start, some user-frame
set `Ub''` has `VcOK`, `VrOK … Ub'' … Pt'` and the loop's `JV` at `Ub''` (**`PlW`**, the placement witness):

* **`VsZG st G kb s0 s`**: for every placement `Pt'` of the family `G`, `VsZ kb Pt' s0 s`; **`VsZG.step`**.
* steps: a `K` finaliser (`FinKT`'s `WritesIn (VsR kb Pt)` with `FinKZ`, **`vsz_finK`**: a `Pt'` word off `VsR Pt`
  is kept), a `ZS` finaliser (QueueVsKeep's `finVK` at `Ub''`), the `Zombie` writes and the swap (`OS`-slot words,
  **`vsk_cw0`**), the preemption point (`sched.preemption_point.vk` at `Ub''`), `empty_slot` (`cdt.empty_slot.vk` at
  `Ub''`); the per-placement posts are joined by MdbSigL's `spec_all` (**`spec_vsZG`**).
* **`LoopME.vzM`** (the field, beside MdbPoolDelR's `LoopME.poolM`).
* **The decode's own placement** (`G := (· = Pt)`, witness `Ub`): **`cdt.delete.vsZ`**, **`cdt.revoke.vsZ`**
  (`VsZ (ksb s0) Pt s0` carried, D1's carry; no further hypothesis).
* **Every placement of the clause** (`G := PlG`: `VrOK` at some `Ub'`, `FrUb Ub'` at `s0`): the `ZS` finalisers'
  footprint (QueueVsWs's `FW` / `VW`) holds the deletion's own `Ub` words (`vcpu.complete_run` writes the exit message
  into the RUN caller's IPC buffer, `VcTy.buf` / `RunBuf`), so the witness is **`Ub ∩ Ub'`**: **`RunBuf.frUb`** (the run
  frame is a non-device frame of the buffer slot, an `OS` slot: MdbNHO's `FrameOK` places it in a heap object,
  MdbFpuL's `frame_off_words` makes its 128 words aligned and inside, `FrUb Ub'` puts them in `Ub'`), **`JV.inter`**,
  **`VcOK.inter`**, **`VrOK.ofUb`**. `FrUb Ub'` is needed at every loop state: the loop carries
  **`CapInv (FrUbA 𝒰)`** (`FrUbP Ub'` for every `Ub' ∈ 𝒰 = {Ub' | FrUb Ub' OS s0}`; MdbCapI's `LoopME.ciM`, as
  MdbDelIn's `cdt.delete.frUb`), and the deletion takes it at its start as **`FrC st OS s0 s`** (`∀ Ub', FrUb Ub' OS
  s0 → FrUb Ub' OS s`, the carry MdbArmVsG's `ArmVsZ.trans` reads) and gives it back. Tops: **`cdt.delete.armVsZ`**,
  **`cdt.revoke.armVsZ`** (`ArmVsZ s0 ∧ FrC s0` from `DelR ∧ ArmVsZ s0 ∧ FrC s0`). **`ArmVsZ.toG`**, **`ArmVsZ.ofG`**.

Named premises: none. Case facts: `FinKZ` (MdbPoolDelR's class fact, as `cdt.delete.poolR`).
-/
import Fl4ProofsA64.P1.MdbRvPool
import Fl4ProofsA64.P1.MdbArmVsG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64} {Scs : Set U64} {Z : U64 → Nat}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt D : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The carry -/

variable (st) in
/-- **Every placement of `G` kept or zeroed from `s0`** (module docstring). -/
def VsZG (G : Set U64 → Prop) (kb : U64) (s0 s : S) : Prop := ∀ Pt', G Pt' → VsZ st kb Pt' s0 s

theorem VsZG.step {G : Set U64 → Prop} {kb : U64} {s0 s s' : S} (h : VsZG st G kb s0 s)
    (k : ∀ Pt', G Pt' → VsZ st kb Pt' s s') : VsZG st G kb s0 s' :=
  fun P g => (h P g).trans (k P g)

/-- Per-placement posts of one program, joined (MdbSigL's `spec_all`). -/
theorem spec_vsZG {α : Type _} {m : Result α} {G : Set U64 → Prop} {kb : U64} {s : S} {f : α → S}
    (h0 : m ⦃ fun _ => True ⦄) (h : ∀ Pt', G Pt' → m ⦃ fun r => VsZ st kb Pt' s (f r) ⦄) :
    m ⦃ fun r => ∀ Pt', G Pt' → VsZ st kb Pt' s (f r) ⦄ :=
  WP.spec_mono (spec_all (ι := {P : Set U64 // G P}) (P := fun i r => VsZ st kb i.1 s (f r)) h0
    fun i => h i.1 i.2) fun _ v P g => v ⟨P, g⟩

/-- An `OS`-slot write set keeps every placed `VsR` word (any `VrOK`). -/
theorem vsk_cw0 {Ω' Sg' Ub' : Set U64} {kb : U64} (hR : VrOK Ω' Sg' Scs Z OS Vc Ub' kb Pt) {s s' : S}
    (w : WritesIn st s s' (W7.CapW ∅ {b | InOS OS b} ∅)) : VsKeep st kb Pt s s' :=
  VsKeep.of_w hR.al w fun b hb hc => by
    rcases hc with ⟨t, ht, -⟩ | ⟨hin, -⟩
    · exact absurd ht (Set.notMem_empty t)
    · exact hR.os b hb hin

/-- **A `K` finaliser at any placement**: its `VsR kb Pt0` words kept or zeroed (`FinKZ`), every other word kept. -/
theorem vsz_finK {kb : U64} {Pt0 : Set U64} {s s' : S} (hal : ∀ b, VsR kb Pt b → Aligned b)
    (w : WritesIn st s s' (VsR kb Pt0)) (z : VsZ st kb Pt0 s s') : VsZ st kb Pt s s' := fun b hb => by
  by_cases h0 : VsR kb Pt0 b
  · exact z b h0
  · exact Or.inl (w.mem_eq (hal b hb) h0)

/-! ## The placement witness -/

variable (st) in
/-- **A placement witness at `s`** (module docstring): a user-frame set with `VcOK`, `VrOK` at `Pt'` and the loop's
`JV`. -/
def PlW (H : Heap) (Cs Ac OS Vc : Set U64) (s0 s : S) (Pt' : Set U64) : Prop :=
  ∃ Ub'', VcOK H.tcbs H.scs H.scBits OS Vc Ub'' ∧ VrOK H.omega H.frame H.scs H.scBits OS Vc Ub'' (L.ksb s0) Pt' ∧
    JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub'' s0 s

/-- `VrOK` at another user-frame set off the placement. -/
theorem VrOK.ofUb {Ω Sg Ub' : Set U64} {kb : U64} (hvr : VrOK Ω Sg Scs Z OS Vc Ub' kb Pt)
    (hU : ∀ b ∈ Ub, ¬ VsR kb Pt b) : VrOK Ω Sg Scs Z OS Vc Ub kb Pt :=
  ⟨hvr.al, hvr.om, hvr.sg, hvr.sc, hvr.os, hvr.vc, fun b hb hu => hU b hu hb, hvr.ks⟩

theorem VcOK.inter {T : Set U64} {Ub' : Set U64} (hV : VcOK T Scs Z OS Vc Ub) : VcOK T Scs Z OS Vc (Ub ∩ Ub') :=
  ⟨hV.os, hV.sc, fun b hb => hV.ubos b hb.1, fun b hb => hV.ubv b hb.1, hV.bcov, hV.fit, hV.disj⟩

/-- **The run frame of a buffer slot (an `OS` slot) is in every `Ub'` with `FrUb Ub'`** (module docstring). -/
theorem RunBuf.frUb {Ub' : Set U64} {s : S} {y : U64} (hH : HeapOK H) (hF : FrameOK st H OS s)
    (hf : FrUb st Ub' OS s) (hx : sbWordA y ∈ OS) (h : RunBuf st Ub s y) : RunBuf st (Ub ∩ Ub') s y := by
  intro ptr size rights dev x1 x2 x3 x4 bits sz hcap hdev hrw hbits hsz h63 hlt hge
  have hU := h ptr size rights dev x1 x2 x3 x4 bits sz hcap hdev hrw hbits hsz h63 hlt hge
  subst hdev
  have hcap0 : capA st s (sbWordA y) = .Frame ptr size rights false x1 x2 x3 x4 :=
    okinj ((capA_eq s _).symm.trans hcap)
  have hp : H ptr = some (.other bits.val) := hF _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits
  intro i hi
  obtain ⟨hal, hin⟩ := frame_off_words hH hp hbits hsz h63 hlt hge hi
  exact ⟨hU i hi, hf _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits _ hal hin.1 hin.2⟩

/-- **The loop's `JV` at `Ub ∩ Ub'`** (module docstring). -/
theorem JV.inter {Ub' : Set U64} {s0 s : S} (hH : HeapOK H) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub)
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hF : FrameOK st H OS s) (hf : FrUb st Ub' OS s) :
    JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc (Ub ∩ Ub') s0 s :=
  ⟨h.1, ⟨h.2.obj, h.2.bnd, h.2.run, fun b hb => h.2.usr b hb.1,
    fun t ht hr => RunBuf.frUb hH hF hf (hV.bcov t ht) (h.2.buf t ht hr), h.2.ks⟩⟩

/-! ## The loop's steps -/

section steps
variable {s0 : S} {G : Set U64 → Prop}

/-- **The `Zombie` write keeps `VsZG`.** -/
theorem obj.Slot.set_cap.vsZG {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    (hW : ∀ Pt', G Pt' → PlW st H Cs Ac OS Vc s0 s Pt') {x p t n : U64} (hx : x ∈ OS)
    (hZ : VsZG st G (L.ksb s0) s0 s) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => VsZG st G (L.ksb s0) s0 s' ⦄ := by
  have w := W7.obj.Slot.set_cap.capw (st := st) (s := s) (c := .Zombie p t n) (hO.inOS.slot x hx)
  rw [set_cap_zombie, WP.spec_ok] at w ⊢
  exact hZ.step fun P g => (vsk_cw0 (hW P g).choose_spec.2.1 w).vsz

/-- **The swap keeps `VsZG`.** -/
theorem cdt.cap_swap_for_delete.vsZG {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    (hW : ∀ Pt', G Pt' → PlW st H Cs Ac OS Vc s0 s Pt') (hS : MdbS st OS s)
    {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (hZ : VsZG st G (L.ksb s0) s0 s) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => VsZG st G (L.ksb s0) s0 s' ⦄ :=
  WP.spec_mono (cdt.cap_swap_for_delete.capxW hO hS hx1 hx2 hs1 hs2) fun _ ⟨w, _⟩ =>
    hZ.step fun P g => (vsk_cw0 (hW P g).choose_spec.2.1 w).vsz

/-- **The preemption point keeps `VsZG`.** -/
theorem sched.preemption_point.vsZG (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) {s : S} {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hW : ∀ Pt', G Pt' → PlW st H Cs Ac OS Vc s0 s Pt') (hZ : VsZG st G (L.ksb s0) s0 s) :
    sched.preemption_point st ar s a ⦃ r => VsZG st G (L.ksb s0) s0 r.2.1 ⦄ :=
  WP.spec_mono (spec_vsZG (st := st) (f := fun r => r.2.1)
    (WP.spec_mono (sched.preemption_point.jv E.arch E.os E.vc h (by rw [h.ksb]; exact E.wu)) fun _ _ => trivial)
    fun P g => by
      obtain ⟨U2, -, hvr, h2⟩ := hW P g
      exact WP.spec_mono (sched.preemption_point.vk E.arch hvr h2 h2.ksb) fun _ v => v.vsz)
    fun _ v => hZ.step v

set_option maxHeartbeats 1000000 in
/-- **`VsZG` added to a `LoopME` field giving `MdbS`** (module docstring). -/
theorem LoopME.vzM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hW : ∀ s, JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s → M s →
      ∀ Pt', G Pt' → PlW st H Cs Ac OS Vc s0 s Pt')
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M)
    (hMS : ∀ s, M s → MdbS st OS s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em (fun s => M s ∧ VsZG st G (L.ksb s0) s0 s) where
  fin s a x c f hC m hx hc hX hf := by
    have h0 := WP.spec_mono (hM.fin s a x c f hC m.1 hx hc hX hf) fun _ _ => trivial
    have step : objects.finalise_cap st ar s a c f false ⦃ r =>
        ∀ Pt', G Pt' → VsZ st (L.ksb s0) Pt' s r.2.1 ⦄ := by
      rcases hX.1 with ⟨hz, -⟩ | hKc
      · refine spec_vsZG (st := st) (f := fun r => r.2.1) h0 fun P g => ?_
        obtain ⟨U2, hV2, hvr, h2⟩ := hW s hC m.1 P g
        exact WP.spec_mono (finVK E.arch E.os E.sca hV2 hvr h2 E.irq hX.2.2 hx hc hz a f) fun _ v => v.vsz
      · exact WP.spec_mono (WP.spec_and (hK s a c f hX.2.1 hC.ksb hKc) (hKZ s a c f hX.2.1 hC.ksb hKc))
          fun _ ⟨⟨_, w, _⟩, z⟩ P g => vsz_finK (hW s hC m.1 P g).choose_spec.2.1.al w z
    exact WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf) step)
      fun _ ⟨⟨m1, z1, e1⟩, v⟩ => ⟨⟨m1, m.2.step v⟩, z1, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz :=
    WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz) (obj.Slot.set_cap.vsZG E.os (hW s hC m.1) hx m.2)
  setd s x p t n hC m hx hp hz he hn :=
    WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn) (obj.Slot.set_cap.vsZG E.os (hW s hC m.1) hx m.2)
  swap s p y hC m hp hy hne hz := WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.vsZG E.os (hW s hC m.1) (hMS s m.1) (E.dom hp) (E.dom hy) (E.dcan p hp)
      (E.dcan y hy) m.2)
  pre s a hC m := WP.spec_and (hM.pre s a hC m.1) (sched.preemption_point.vsZG E hC (hW s hC m.1) m.2)
  emp s a x cl hC m hx hcl he := by
    have h0 := WP.spec_mono (hM.emp s a x cl hC m.1 hx hcl he) fun _ _ => trivial
    exact WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he) (spec_vsZG (st := st) (f := fun r => r.1) h0
      fun P g => by
        obtain ⟨U2, -, hvr, h2⟩ := hW s hC m.1 P g
        exact WP.spec_mono (cdt.empty_slot.vk E.arch E.os hvr h2 hx hcl h2.ksb) fun _ v => v.vsz))
      fun _ ⟨m1, v⟩ => ⟨m1, m.2.step v⟩

end steps

/-! ## The decode's own placement -/

theorem vsZG_self {kb : U64} {s0 s : S} (h : VsZ st kb Pt s0 s) : VsZG st (· = Pt) kb s0 s :=
  fun _ e => e ▸ h

set_option maxHeartbeats 1000000 in
/-- **One deletion off the IRQ node carries `VsZ` at the decode's own placement** (MdbPoolDelR's
`cdt.delete.poolG` text over `LoopME.vzM`, witness `Ub`). -/
theorem cdt.delete.vsZG0 {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hX : XQ st K Vc D H.scs H.tcbs I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hZ : VsZ st (L.ksb s0) Pt s0 s) :
    cdt.delete st ar s a x true ⦃ r => VsZ st (L.ksb s0) Pt s0 r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTMEQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
    E.irqSt h hx hxI hD hX hI hIs hN hY
    (LoopME.vzM (G := (· = Pt)) E hK hKZ (fun _ h1 _ _ e => e ▸ ⟨Ub, E.vc, E.vr, h1⟩)
      (E.fieldI hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Y, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt hI hIs).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, vsZG_self hZ⟩)
    fun _ h => h.2.2.1.2 Pt rfl

set_option maxHeartbeats 1000000 in
/-- The IRQ-node form of `cdt.delete.vsZG0` on a `DelQ` state (MdbRvPool's `cdt.delete.poolI` text). -/
theorem cdt.delete.vsZI0 {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x I Is : U64}
    (Qd : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hxI : IslN (L.ksb s0) x)
    (hZ : VsZ st (L.ksb s0) Pt s0 s) :
    cdt.delete st ar s a x true ⦃ r => VsZ st (L.ksb s0) Pt s0 r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.irqME (a := a) E hK hTy Qd.jv hxI Qd.dom Qd.idle Qd.isc Qd.irq Qd.ty
    (LoopME.vzM (G := (· = Pt)) E hK hKZ (fun _ h1 _ _ e => e ▸ ⟨Ub, E.vc, E.vr, h1⟩)
      (E.fieldI hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨Qd.sys.sys.start, ⟨Qd.sym, Qd.sys.vr, Qd.sys.ly⟩⟩, Qd.sys.ln⟩, BufInv.of Qd.sys.cn Qd.sys.bh⟩,
      (Qd.sys.ci.idleAt Qd.idle Qd.isc).idSc Qd.sys.sc⟩, CtOff.ks Qd.jv.ksb.symm Qd.sys.ct⟩,
      FrOff.ks Qd.jv.ksb.symm Qd.sys.fo⟩, Qd.sys.ep⟩, Qd.sys.ipc⟩, vsZG_self hZ⟩)
    fun _ h => h.2.2.1.2 Pt rfl

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion carries `VsZ` at `DelIn`'s own placement** (D1's carry; `DelIn` / `DelR` form). -/
theorem cdt.delete.vsZ {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (hZ : VsZ st (L.ksb s0) Pt s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => VsZ st (L.ksb s0) Pt s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  exact cdt.delete.vsZG0 I.del I.fin I.tyk I.kl hKZ R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl
    R.irq R.ty R.sys R.sym hZ

set_option maxHeartbeats 1000000 in
/-- **`cdt.revoke` carries `VsZ` at `DelIn`'s own placement** (MdbLiveY's `cdt.revoke.gen` at `Pr := VsZ`). -/
theorem cdt.revoke.vsZ {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (hZ : VsZ st (L.ksb s0) Pt s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => VsZ st (L.ksb s0) Pt s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have hall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ OSN OS (L.ksb s0) := fun y hy hI => ⟨hy, hI⟩
  have E := I.del
  refine WP.spec_mono (cdt.revoke.gen (Pr := VsZ st (L.ksb s0) Pt s0) E I.fin I.tyk I.kl hall
    (fun s1 a1 y Q1 p1 hy => by
      by_cases hnI : IslN (L.ksb s0) y
      · exact cdt.delete.vsZI0 E I.fin I.tyk I.kl hKZ Q1 hnI p1
      · exact cdt.delete.vsZG0 E I.fin I.tyk I.kl hKZ Q1.jv hy hnI Q1.dom
          (fun c hc => Q1.dom y (hall _ hy hnI) c hc) Q1.idle Q1.isc Q1.irq Q1.ty Q1.sys Q1.sym p1)
    (fun s1 a1 Q1 p1 => WP.spec_mono (sched.preemption_point.vsZG (G := (· = Pt)) E Q1.jv
      (fun _ e => e ▸ ⟨Ub, E.vc, E.vr, Q1.jv⟩) (vsZG_self p1)) fun _ z => z Pt rfl)
    ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ hZ hx) fun _ h => h.2

/-! ## Every placement: `ArmVsZ` -/

variable (st) in
/-- **The placements MdbArmVs's clause quantifies over** (`VrOK` at some `Ub'`, `FrUb Ub'` at `s0`). -/
def PlG (H : Heap) (OS Vc : Set U64) (s0 : S) (Pt : Set U64) : Prop :=
  ∃ Ub', VrOK H.omega H.frame H.scs H.scBits OS Vc Ub' (L.ksb s0) Pt ∧ FrUb st Ub' OS s0

/-- `FrUbP` for every user-frame set of a family. -/
def FrUbA (𝒰 : Set (Set U64)) (c : capability.Cap) : Prop := ∀ Ub' ∈ 𝒰, FrUbP Ub' c

theorem FrUbA.null (𝒰 : Set (Set U64)) : FrUbA 𝒰 .Null := fun Ub' _ => FrUbP.null Ub'

theorem FrUbA.zombie (𝒰 : Set (Set U64)) (p t n : U64) : FrUbA 𝒰 (.Zombie p t n) :=
  fun Ub' _ => FrUbP.zombie Ub' p t n

variable (st) in
/-- **`FrUb` carried from `s0`** (the hypothesis MdbArmVsG's `ArmVsZ.trans` reads). -/
def FrC (OS : Set U64) (s0 s : S) : Prop := ∀ Ub', FrUb st Ub' OS s0 → FrUb st Ub' OS s

/-- (A64-S1A gen 31) **The deletion family's carry through a keeping step** (`ArmVsK` with `OSKeep`). -/
theorem ArmVsZ.thenK {s0 s s' : S} (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) (h : ArmVsK st H OS Vc s s')
    (k : OSKeep st OS s s') : ArmVsZ st H OS Vc s0 s' ∧ FrC st OS s0 s' :=
  ⟨Z.1.trans Z.2 h.toZ, fun Ub hf => FrUb.keepO (Z.2 Ub hf) k⟩

theorem FrC.ci {s0 s : S} (h : FrC st OS s0 s) : CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS s :=
  fun y hy Ub' hU => h Ub' hU y hy

theorem FrC.of_ci {s0 s : S} (h : CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS s) : FrC st OS s0 s :=
  fun Ub' hU y hy => h y hy Ub' hU

theorem ArmVsZ.toG {s0 s : S} (h : ArmVsZ st H OS Vc s0 s) : VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 s :=
  fun P ⟨Ub', hvr, hf⟩ b hb => h.2 Ub' P hvr hf b hb

theorem ArmVsZ.ofG {s0 s : S} (hk : L.ksb s = L.ksb s0) (h : VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 s) :
    ArmVsZ st H OS Vc s0 s :=
  ⟨hk, fun Ub' P hvr hf => h P ⟨Ub', hvr, hf⟩⟩

/-- **The `Ub ∩ Ub'` witness** at a loop state with `FrameOK` and the `FrUbA` carry (module docstring). -/
theorem PlG.plW {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hF : FrameOK st H OS s) (hC : CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS s) :
    ∀ Pt', PlG st H OS Vc s0 Pt' → PlW st H Cs Ac OS Vc s0 s Pt' := fun _ ⟨Ub', hvr, hf⟩ =>
  ⟨Ub ∩ Ub', VcOK.inter E.vc, VrOK.ofUb hvr fun b hb hv => hvr.ub b hv hb.2,
    JV.inter E.heap E.vc h hF (FrC.of_ci hC Ub' hf)⟩

set_option maxHeartbeats 1000000 in
/-- **One deletion off the IRQ node is a zero step at every placement, carrying `FrUbA`** (module docstring). -/
theorem cdt.delete.armVsZG {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hX : XQ st K Vc D H.scs H.tcbs I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hC : CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS s) (hZ : VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 s) :
    cdt.delete st ar s a x true ⦃ r => CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS r.2.1 ∧
      VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTMEQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
    E.irqSt h hx hxI hD hX hI hIs hN hY
    (LoopME.vzM E hK hKZ (fun _ h1 m1 => PlG.plW E h1 m1.1.1.1.1.1.1.1.1.1.1.1.1.2 m1.2)
      (LoopME.ciM (FrUbA.null _) (FrUbA.zombie _) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
        E.irqSt (E.fieldI hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
      fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Y, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt hI hIs).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, hC⟩, hZ⟩)
    fun _ h => ⟨h.2.2.1.1.2, h.2.2.1.2⟩

set_option maxHeartbeats 1000000 in
/-- The IRQ-node form of `cdt.delete.armVsZG` on a `DelQ` state. -/
theorem cdt.delete.armVsZI {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x I Is : U64}
    (Qd : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hxI : IslN (L.ksb s0) x)
    (hC : CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS s) (hZ : VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 s) :
    cdt.delete st ar s a x true ⦃ r => CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS r.2.1 ∧
      VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.irqME (a := a) E hK hTy Qd.jv hxI Qd.dom Qd.idle Qd.isc Qd.irq Qd.ty
    (LoopME.vzM E hK hKZ (fun _ h1 m1 => PlG.plW E h1 m1.1.1.1.1.1.1.1.1.1.1.1.1.2 m1.2)
      (LoopME.ciM (FrUbA.null _) (FrUbA.zombie _) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
        E.irqSt (E.fieldI hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
      fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Qd.sys.sys.start, ⟨Qd.sym, Qd.sys.vr, Qd.sys.ly⟩⟩, Qd.sys.ln⟩, BufInv.of Qd.sys.cn Qd.sys.bh⟩,
      (Qd.sys.ci.idleAt Qd.idle Qd.isc).idSc Qd.sys.sc⟩, CtOff.ks Qd.jv.ksb.symm Qd.sys.ct⟩,
      FrOff.ks Qd.jv.ksb.symm Qd.sys.fo⟩, Qd.sys.ep⟩, Qd.sys.ipc⟩, hC⟩, hZ⟩)
    fun _ h => ⟨h.2.2.1.1.2, h.2.2.1.2⟩

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion is a zero step at every placement** (`DelIn` / `DelR` form; module docstring). -/
theorem cdt.delete.armVsZ {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (hF : FrC st OS s0 s) (hZ : ArmVsZ st H OS Vc s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => ArmVsZ st H OS Vc s0 r.2.1 ∧ FrC st OS s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  exact WP.spec_mono (WP.spec_and (cdt.delete.delR I R hx)
    (cdt.delete.armVsZG I.del I.fin I.tyk I.kl hKZ R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl
      R.irq R.ty R.sys R.sym hF.ci hZ.toG))
    fun _ ⟨R', c, z⟩ => ⟨ArmVsZ.ofG R'.jv.ksb z, FrC.of_ci c⟩

set_option maxHeartbeats 1000000 in
/-- **`cdt.revoke` is a zero step at every placement** (MdbLiveY's `cdt.revoke.gen`; module docstring). -/
theorem cdt.revoke.armVsZ {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (hF : FrC st OS s0 s) (hZ : ArmVsZ st H OS Vc s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => ArmVsZ st H OS Vc s0 r.2.1 ∧ FrC st OS s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have hall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ OSN OS (L.ksb s0) := fun y hy hI => ⟨hy, hI⟩
  have E := I.del
  refine WP.spec_mono (cdt.revoke.gen (Pr := fun s1 => CapInv st (FrUbA {Ub' | FrUb st Ub' OS s0}) OS s1 ∧
      VsZG st (PlG st H OS Vc s0) (L.ksb s0) s0 s1) E I.fin I.tyk I.kl hall
    (fun s1 a1 y Q1 p1 hy => by
      by_cases hnI : IslN (L.ksb s0) y
      · exact cdt.delete.armVsZI E I.fin I.tyk I.kl hKZ Q1 hnI p1.1 p1.2
      · exact cdt.delete.armVsZG E I.fin I.tyk I.kl hKZ Q1.jv hy hnI Q1.dom
          (fun c hc => Q1.dom y (hall _ hy hnI) c hc) Q1.idle Q1.isc Q1.irq Q1.ty Q1.sys Q1.sym p1.1 p1.2)
    (fun s1 a1 Q1 p1 => WP.spec_mono (WP.spec_and
      (sched.preemption_point.jv E.arch E.os E.vc Q1.jv (by rw [Q1.jv.ksb]; exact E.wu))
      (sched.preemption_point.vsZG E Q1.jv (PlG.plW E Q1.jv Q1.sys.sys.fr p1.1) p1.2))
      fun _ ⟨⟨_, k, _⟩, z⟩ => ⟨p1.1.keepO k, z⟩)
    ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ ⟨hF.ci, hZ.toG⟩ hx)
    fun _ ⟨⟨q, _⟩, c, z⟩ => ⟨ArmVsZ.ofG q.jv.ksb z, FrC.of_ci c⟩

/-- (gen 147, ruling (a); A64-S1A gen 31: moved here from MdbPoolDelR, with `hF` / `hZ` for `ArmQIAt`'s `ArmVs`
clause, read off `cdt.delete.armVsZ`) **`cdt.delete.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`). -/
theorem cdt.delete.armQIAt {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) (hF : FrC st OS s0 s) (hZ : ArmVsZ st H OS Vc s0 s) :
    cdt.delete st ar s a x true ⦃ r => ArmQIAt st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ :=
  WP.spec_mono (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx) (cdt.delete.armVsZ I hKZ R hF hZ hx))
    fun _ h => ArmQIAt.ofDelR h.1.1 h.1.2 h.2.1.toVs

end ST
end R
end W7

end

end Fl4ProofsA64.P1
