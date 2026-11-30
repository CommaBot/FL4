/-
# P2 (AArch64 integration, P2-A64X gen 22): **the VM-timer `vq` path reads no PTE word** (`vt_avoidP`)

The Architect's ruling of 05:59Z, step 2, the `vq` slots, and the pre-ruling of 06:27Z (the VM-timer entry over
`GateEpPA`). The VM-timer path is stated for `ownV` with the maximal read set `VxRS` (which holds the gate's PTE
words), so it gets `AvoidP` (`P2/E2EPCutA.lean`) and is lifted by `cutLiftP`. No new walk:

* **`KUV K U'`**: the VCPU-aware layout `K` with the words of `U'` added to its user words (its `KLayout` part is
  `AvoidWA.KU`, gen 19), `kuv_user`, `vxRS_kU` (`KUV K Ex`'s read set is `K`'s cut by `Ex`: `rsE Ex VxRS`),
  **`Alt.kU`** (an alternative for `K`'s read set is one for `KUV K Ex`'s). Transports to `KUV K Ex`:
  `RegionOKV.kU`, `VxLay.kU`, `VBase.kU`, `VrePre.kU`, `IrqLayC.kU` (as gen 21's `IrqLay.kU`) and **`VtEntA.kU`**
  (an `Ex` word is region `.none` and off the kernel-state block, `ExOKA`; in no VCPU; no global the path reads is one,
  `KsNoEAt`; no ASID word is one, `TabNoEA`). `VtEntA.kE` is the PTE instance (`RegionOKP`, `KsNoEA` at `K.ksb`,
  which is the entry's base by `VBase.kb`: no entry-carried `KsNoEAt` is needed here).
* The 06:27Z restatement of the entry: **`VtEntB.epochP`** (`aff` / `tbP` from `GateEpPA`: `VtEntB.epochG`, the
  agreement read at non-PTE words only: words of a region other than `.none`, by `RegionOKP.none`, and the ASID
  table's, by the entry's `TabNoEA`), `VtEntB.toAP`, `gateEpPA_userWr`; **`vt_localPathP Q hQ`**: `vt_localPathG`
  narrowed to `VtEntB ∧ GateEpPA Q ∧ TabNoEA` (the epoch predicate `Q` at `KLayoutP` with `hQ : Q K e → EpochA
  K.toKLayoutV e`; `vt_localPathX`'s construction, which stays for the `ownV` top).
* **`vt_avoidP`**: `acc`: `vt_acc` at `K` met with `vt_acc` at `KUV K ptes` (`interp_guard_meet`: the reads in the
  cut set, the writes in `K`'s `VxWS`); `dec`: `vt_alt` at `KUV K ptes` from `Alt.kU`; `prog`: `IsProg.on`.

Premises: `vt_localPathX`'s (`VtPremVB`), `RegionOKP` [J], `KsNoEA` [J] (contract conjuncts), and at the entry
`TabNoEA` [J] (contract conjunct, carried to the entry in step 3) and `GateEpPA Q` (the execution's). No [W]. No
existing statement changes (`VtEntB.epoch`'s body is now `epochG`'s instance; `VBase` / `VtEntB` untouched).
-/
import Fl4ProofsA64.P2.CutVqP
import Fl4ProofsA64.P2.CutTmP
import Fl4ProofsA64.P2.SlOnceN
import Fl4ProofsA64.P2.E2EPA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (KLayout region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV InVcpu vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP ownP ownP_off)
open Fl4ProofsA64.P2.AvoidWA (KU ku_user ku_nu ExOKA exOKA_hu exOKA_pte KsNoEA KsNoEAt TabNoEA tabNoEA_wrS
  state_off_valT)
open Fl4ProofsA64.P2.E2EPA (GateEpPA)
open Fl4ProofsA64.P2.S1b (kd_of_kernelReads_Ub)

noncomputable section

/-! ## `KUV`: extra user words at a VCPU-aware layout -/

/-- `K` with the words of `U'` added to its user words (its `KLayout` part is gen 19's `KU`). -/
def KUV (K : KLayoutV) (U' : U64 → Prop) : KLayoutV := { K with toKLayout := KU K.toKLayout U' }

section kuv
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {U' : U64 → Prop} {s : S}

theorem kuv_user {b : U64} : b ∈ (KUV K U').user ↔ b ∈ K.user ∨ U' b := Iff.rfl

theorem _root_.Fl4ProofsA64.P2.OwnMapV.RegionOKV.kU (hK : RegionOKV K) : RegionOKV (KUV K U') :=
  ⟨hK.base.kU, hK.none, hK.disj, hK.greg⟩

/-- `KUV K U'`'s maximal read set is `K`'s cut by `U'`. -/
theorem vxRS_kU {x : U64} : VxRS (st := st) (KUV K U') Locks s x ↔ VxRS (st := st) K Locks s x ∧ ¬ U' x :=
  ⟨fun ⟨h1, h2, h3⟩ =>
      ⟨⟨h1, fun h => h2 (kuv_user.2 (Or.inl h)), h3⟩, fun h => h2 (kuv_user.2 (Or.inr h))⟩,
    fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, fun h => (kuv_user.1 h).elim h2 h4, h3⟩⟩

/-- **An alternative for `K`'s read set is one for `KUV K U'`'s.** -/
theorem _root_.Fl4ProofsA64.P2.PathObl.Alt.kU {cls : U64 → U64 → U64}
    {ko : U64 → Fl4Proofs.P2.Serial.ClsOwner U64} {s' : S}
    (Al : Alt st (VxRS (st := st) K Locks s) cls ko (· ∈ K.user) s s') :
    Alt st (VxRS (st := st) (KUV K U') Locks s) cls ko (· ∈ (KUV K U').user) s s' where
  cpu := Al.cpu
  ksb := Al.ksb
  masks := Al.masks
  read x hx := Al.read x (vxRS_kU.1 hx).1
  clsEq x hx hu hk := Al.clsEq x (fun h => hx (vxRS_kU.2 ⟨h, fun h' => hu (kuv_user.2 (Or.inr h'))⟩))
    (fun h => hu (kuv_user.2 (Or.inl h))) hk

variable (hu : ∀ b, U' b → region K.toKLayout b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488))
  (hv : ∀ v b, InVcpu K v b → ¬ U' b)
include hu hv

theorem _root_.Fl4ProofsA64.P2.PathObl.VxLay.kU (h : VxLay K) : VxLay (KUV K U') where
  base := { h.base with user := fun b hb => (ku_user.1 hb).elim (h.base.user b) (hu b) }
  vks := h.vks
  scmax := h.scmax
  vA := h.vA
  vuser v b hb := ku_nu (h.vuser v b hb) (hv v b hb)

theorem _root_.Fl4ProofsA64.P2.PathObl.VBase.kU (B : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    VBase st (KUV K U') T Cs Ω H Sg Rp Scs Nt Z Ac s :=
  { B with lay := B.lay.kU hu hv }

theorem _root_.Fl4ProofsA64.P2.PathObl.VrePre.kU (P : VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    VrePre st (KUV K U') T Cs Ω H Sg Rp Scs Nt Z Ac s :=
  ⟨P.toVBase.kU hu hv, P.ntw⟩

end kuv

section ku
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {Nt : Set U64} {Ex : U64 → Prop} {s : S}

theorem _root_.Fl4ProofsA64.P2.IrqLayC.kU {irq : U64} (hY : IrqLayC K st Nt irq s) (hk : KsNoEAt Ex (L.ksb s))
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) : IrqLayC (KU K Ex) st Nt irq s :=
  { hY with
    iqU := fun hb i hi => ku_nu (hY.iqU hb i hi) (hk i (by have := state_off_valT hb hi; omega))
    krU := ku_nu hY.krU (by unfold krA; exact hk layout.ks.KERNEL_ROOT (by simp))
    tabU := fun hi hhi => ⟨ku_nu (hY.tabU hi hhi).1 (hT hi hhi).1,
      fun lo hlo hne => ku_nu ((hY.tabU hi hhi).2 lo hlo hne) ((hT hi hhi).2 lo hlo hne)⟩ }

end ku

section vt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Ex : U64 → Prop}
  {irq : U64} {s : S}

/-- **`VtEntA` at `KUV K Ex`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntA.kU (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (hX : ExOKA Ex K.toKLayout) (hv : ∀ v b, InVcpu K v b → ¬ Ex b) (hk : KsNoEAt Ex (L.ksb s))
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) : VtEntA st (KUV K Ex) T Cs Ω H Sg Rp Scs Nt Z Ac irq s where
  toVrePre := E.toVrePre.kU (exOKA_hu hX E.lay.base.ksf) hv
  hub := E.hub
  sl := E.sl.kU hX hk
  ly := E.ly.kU hk hT
  aff := E.aff
  iqV := E.iqV
  nfar := E.nfar

/-- **`VtEntA` at `KUV K ptes`** (`RegionOKP`, `KsNoEA` at `K.ksb = L.ksb s`, `TabNoEA` at the entry). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntA.kE {Kp : KLayoutP} (hKp : RegionOKP Kp)
    (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout) (E : VtEntA st Kp.toKLayoutV T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (hT : TabNoEA (· ∈ Kp.ptes) (L.ksb s) (L.mem s)) :
    VtEntA st (KUV Kp.toKLayoutV (· ∈ Kp.ptes)) T Cs Ω H Sg Rp Scs Nt Z Ac irq s :=
  E.kU (exOKA_pte hKp hks) (fun v b hb hp => hKp.novcpu b hp ⟨v, hb⟩)
    (by rw [← E.kb]; exact hks) hT

end vt

/-! ## The VM-timer entry over `GateEpPA` (Architect 06:27Z) -/

section ent
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {i : VxArgA S}

/-- `GateEpPA` survives a write of an aligned user word. -/
theorem gateEpPA_userWr {Q : KLayoutP → (U64 → U64) → Prop} {K : KLayoutP} {s : S} (h : GateEpPA st Q K s)
    {b v : U64} (hb : b ∈ K.user) (ha : Aligned b) : GateEpPA st Q K (L.wr s b v) := by
  obtain ⟨e, hq, hg⟩ := h
  refine ⟨e, hq, fun x hx hxa hxu => ?_⟩
  have hne : ¬ b = x := fun e => hxu (by rw [← e]; exact hb)
  rw [L.mem_wr s b v x ha hxa, if_neg hne]
  exact hg x hx hxa hxu

/-- **`aff` and `tbP` at a VM-timer entry from `GateEpPA`** (06:27Z; module docstring): `VtEntB.epochG`, whose
words are no PTE words (`RegionOKP.none`; the ASID table's by the entry's `TabNoEA`), where `ownP` is `ownV`. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.epochP {Q : KLayoutP → (U64 → U64) → Prop}
    (hQ : ∀ K e, Q K e → EpochA st K.toKLayoutV e) {Kp : KLayoutP} (hKp : RegionOKP Kp)
    (h : LayVb st i Kp.toKLayoutV) {irq : U64} {s : S}
    (E : VtEntB st Kp.toKLayoutV i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) (G : GateEpPA st Q Kp s)
    (hT : TabNoEA (· ∈ Kp.ptes) (L.ksb s) (L.mem s)) : ScAff st i.T s ∧ TbPA st Kp.toKLayoutV s := by
  obtain ⟨e, hq, hg⟩ := G
  refine E.epochG hKp.base h ⟨e, hQ _ _ hq, fun x hx ha hu hw => hg x ?_ ha hu⟩
  have hp : x ∉ Kp.ptes := by
    rcases hw with hr | ⟨hi, hhi, rfl⟩
    · exact fun hp => hr (hKp.none x hp)
    · exact (hT hi hhi).1
  show ownP Kp e x = .gate
  rw [ownP_off hp]; exact hx

/-- **`VtEntB` with `GateEpPA` and `TabNoEA` gives `VtEntA` at `LayVb`** (`VtEntB.toA'` with `epochP`). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.toAP {Q : KLayoutP → (U64 → U64) → Prop}
    (hQ : ∀ K e, Q K e → EpochA st K.toKLayoutV e) {Kp : KLayoutP} (hKp : RegionOKP Kp)
    (h : LayVb st i Kp.toKLayoutV) {irq : U64} {s : S}
    (E : VtEntB st Kp.toKLayoutV i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) (G : GateEpPA st Q Kp s)
    (hT : TabNoEA (· ∈ Kp.ptes) (L.ksb s) (L.mem s)) :
    VtEntA st Kp.toKLayoutV i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s :=
  let ⟨a, t⟩ := E.epochP hQ hKp h G hT
  E.toA' h a t

end ent

/-! ## The VM-timer path at a PTE layout, and its `AvoidP` -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar)
variable (Q : KLayoutP → (U64 → U64) → Prop) (hQ : ∀ K e, Q K e → EpochA st K.toKLayoutV e)

/-- **The VM-timer run at a PTE layout** (module docstring): `vt_localPathG` with `vt_localPathX`'s premises, entry
states narrowed to `VtEntB ∧ GateEpPA Q ∧ TabNoEA` (kept by user writes: `LayVb.wrT`, `gateEpPA_userWr`,
`tabNoEA_wrS`). -/
def vt_localPathP {j : VtArgA S} {Kp : KLayoutP} {m : U64 → U64} (hKp : RegionOKP Kp) (hU : UserOKV Kp.toKLayoutV)
    (h : VtPremVB st j Kp.toKLayoutV m) :
    E2E.LocalPath (ownV Kp.toKLayoutV) (OwnMap.cls Kp.toKLayout) (OwnMap.ko Kp.toKLayout m) (· ∈ Kp.user) :=
  have F := h.lv.facts
  (vt_localPathG (st := st) (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
      (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
      ar hm hA hKp.base hU F.1 F.2.2.1 m j.irq j.pl j.n h.hmA
      (fun _ _ v E hb hba => h.lv.wrA E hb hba v)
      (fun s _ v hb hba => (kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v)).restrict
    (fun s => VtEntB (L := L) st Kp.toKLayoutV j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac
      j.irq s ∧ GateEpPA st Q Kp s ∧ TabNoEA (· ∈ Kp.ptes) (L.ksb s) (L.mem s))
    (fun _ E => E.1.toAP hQ hKp h.lv E.2.1 E.2.2)
    (fun _ _ v E hb hba =>
      have Y := (E.1.toAP hQ hKp h.lv E.2.1 E.2.2).ly
      ⟨h.lv.wrT E.1 hb v, gateEpPA_userWr E.2.1 hb hba,
        tabNoEA_wrS (K := Kp.toKLayout) (fun hi hhi => ⟨(Y.tab hi hhi).1.1, (Y.tabU hi hhi).1⟩) E.2.2 hb hba⟩)

/-- **`AvoidP` for the VM-timer run** (module docstring). Premises: `VtPremVB`'s, `RegionOKP` [J], `KsNoEA` [J];
`TabNoEA` [J] at the entry (in `Pre`). No [W]. -/
theorem vt_avoidP {j : VtArgA S} {Kp : KLayoutP} {m : U64 → U64} (hKp : RegionOKP Kp)
    (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout) (hU : UserOKV Kp.toKLayoutV) (h : VtPremVB st j Kp.toKLayoutV m) :
    E2EPA.AvoidP Kp (vt_localPathP ar hm hA Q hQ hKp hU h) where
  acc := fun s a r Pr _ hr hb => by
    have E := Pr.1.toAP hQ hKp h.lv Pr.2.1 Pr.2.2
    have E' := E.kE hKp hks Pr.2.2
    have hNt := h.lv.facts.2.2.1
    obtain ⟨b, s', a'⟩ := r
    obtain rfl : b = true := hb
    change localvm.handle_vm_timer_irq_local st ar s a j.irq j.pl j.n = ok (true, s', a') at hr
    change localvm.handle_vm_timer_irq_local (guard st (rsE (· ∈ Kp.ptes)
      (VxRS (st := st) Kp.toKLayoutV j.x.Locks) s) (VxWS (st := st) Kp.toKLayoutV j.x.Locks s)) ar s a
      j.irq j.pl j.n = ok (true, s', a')
    have g1 := vt_acc (Locks := j.x.Locks) ar hA hKp.base hNt E hr
    have g2 := vt_acc (Locks := j.x.Locks) ar hA hKp.base.kU hNt E' hr
    have g := interp_guard_meet _ (vti_noZero j.irq j.pl j.n) s a _ ((vti_eq ar _ s a).symm.trans g1)
      ((vti_eq ar _ s a).symm.trans g2)
    exact (vti_eq ar _ s a).trans (interp_guard_of (st := st) _ (vti_noZero j.irq j.pl j.n) s a _
      (Within.mono (fun x hx => ⟨hx.1, (vxRS_kU.1 hx.2).2⟩) (fun x hx => hx.1) _ s a
        (interp_guard (st := st) _ s a _ g).2) ((vti_eq ar _ s a).symm.trans hr))
  dec := fun s a r Pr _ _ _ s' r' Al h' => by
    have E' := (Pr.1.toAP hQ hKp h.lv Pr.2.1 Pr.2.2).kE hKp hks Pr.2.2
    change localvm.handle_vm_timer_irq_local st ar s' a j.irq j.pl j.n = ok r' at h'
    change localvm.handle_vm_timer_irq_local (guard st (fun b => ¬ b ∈ Kp.ptes) (fun _ => True)) ar s' a
      j.irq j.pl j.n = ok r'
    have h1 := (vti_eq ar _ s' a).symm.trans h'
    refine (vti_eq ar _ s' a).trans ?_
    rcases vt_alt (Locks := j.x.Locks) ar hm hA hKp.base.kU h.lv.facts.2.2.1 m E' (Alt.kU Al) h' with
      ⟨-, hW⟩ | ⟨-, hW⟩ <;>
      exact interp_guard_of (st := st) _ (vti_noZero j.irq j.pl j.n) s' a r'
        (Within.mono (fun x hx => (vxRS_kU.1 hx).2) (fun _ _ => trivial) _ s' a hW) h1
  prog := IsProg.on (vti_isProg S j.irq j.pl j.n) _ _ _

end path

end

end Fl4ProofsA64.P2.E2EVA
