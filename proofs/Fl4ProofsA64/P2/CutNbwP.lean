/-
# P2 (AArch64 integration, P2-A64X gen 18): **the NBWait local path at the joint cut** (`nbw_cutOKE`)

The Architect's ruling of 05:59Z, step 2, first slot: `CutOKE Ex` (`P2/E2EPCutVA.lean`) for `nbw_localPathG`, i.e.
`P2/CutNbwA.lean`'s `nbw_avoidW7` / `nbw_avDecA` with the read cut `NvA` replaced by `NvP Ex` (`NvA ∧ ¬ Ex`,
`P2/AvoidPA.lean`), from the same set-generic walks (`nbw_accN`, `nbw_dec_on`), no new walk:

* `nbw_ioNarP`, `nbw_nbwNarP`: P2-NBW's narrowing bundles `IoNar` / `NbwNar` at `NvP Ex` (read) / `NcW` (written);
* `nbw_midCutP`: `nbw_midCut` at `NvP Ex`; (gen 19) these three and the decline are instances of `P2/CutNbwA.lean`'s
  read-cut forms (`nbw_ioNarR`, `nbw_nbwNarR`, `nbw_midCutR`, `nbw_decR`) at `exOKA_rdCut`, no copied walk;
* **`nbw_cutOKE`**: `CutOKE Ex` for the path (`ds` from `nbw_avoidW7`, `acc` by `nbw_accN`, `dec` by `nbw_dec_on` at
  `R := NvP Ex`, `prog` by `IsProg.on`, `vqU` from `NbwPremVA`); **`nbw_cutOKP`**: its PTE instance at a rule-9
  layout (`exOKA_pte`: `RegionOKP`, `KsNoEA`).

The words the walks read and are checked off `Ex`: the caller's TCB words (region `.tcb` / slot 6), this core's node,
the capability slots (region `.slot`), the current / release-head SC words (region `.sc`), the timer and release-head
threads' words (region `.tcb`), the notification `n` (region `.ntfn`) and the kernel globals below 256 (`ExOKA.ks`).

Premises: `nbw_cutOK`'s (`VcNone` [J], `VcEnt.ctub` [P] / `VcOut` [J] at the entry, `VcUF` [J]), plus `ExOKA Ex`
[J] (PTE instance: `RegionOKP` [J] and `KsNoEA` [J], an obligation of the epoch contract at `KLayoutP`, step 3). No
[W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.AvoidPA
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx CutOKE)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64} {n : U64} {Ex : U64 → Prop}

/-- **`IoNar` at the joint cut** (`NvP Ex` read, `NcW` written): `nbw_ioNar`'s words, each also off `Ex`. -/
theorem nbw_ioNarP (hVn : VcNone K Vc) (hXe : ExOKA Ex K) (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) :
    IoNar (L := L) K Z (NvP K Vc vcpuOf Ex) (NcW K Vc vcpuOf) s :=
  nbw_ioNarR hVn (exOKA_rdCut hXe) P hE hO

/-- **`NbwNar` at the joint cut**: the notification's words. -/
theorem nbw_nbwNarP (hVn : VcNone K Vc) (hXe : ExOKA Ex K) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwNar (L := L) (NvP K Vc vcpuOf Ex) (NcW K Vc vcpuOf) n s :=
  nbw_nbwNarR hVn (exOKA_rdCut hXe) P

variable {A : Type} {ar : machine.Arch A} {m0 : U64 → U64} {s' : S}

/-- **`NbwMidD` outside the joint cut at an alternative's post-prefix state** (`nbw_midCut` at `NvP`). -/
theorem nbw_midCutP (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hXe : ExOKA Ex K) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {nx : U64} {s1' s2' : S} {a1 : A}
    (hs1 : obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1')
    (hu : sched.update_timestamp st ar s1' a = ok (s2', a1)) :
    ∃ C sl, NbwMidD (L := L) (NvP K Vc vcpuOf Ex) s2' (L.curW s) n C sl :=
  nbw_midCutR hA hVn (exOKA_rdCut hXe) P hE hO Al hs1 hu

end

/-! ## The path at the joint cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **`CutOKE Ex` for the NBWait local path** (module docstring). Premises: `nbw_cutOK`'s and `ExOKA Ex` [J]. No
[W]. -/
theorem nbw_cutOKE (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64)
    (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (Pm : NbwPremVA (st := st) K Vc vcpuOf P) (hXe : ExOKA Ex K) :
    CutOKE Ex K Vc vcpuOf (nbw_localPathG ar hA hK hU hLA number n hm hPE hmA huf) where
  ds := (nbw_avoidW7 ar hA hK hU hLA number n hm hPE hmA huf Pm.vn).ds
  acc := fun s a r hE hQ hO h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_nbwait_local st ar s a number n = ok (true, s', a') at h
    change syscall.handle_nbwait_local (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (IoRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (IoWS (st := st) K Locks s))) ar s a number n = ok (true, s', a')
    have e : E2EVA.rsE (VEx K Vc vcpuOf Ex) (IoRS (st := st) K Locks) s =
        fun b => IoRS (st := st) K Locks s b ∧ NvP K Vc vcpuOf Ex b := rsE_nvP _ s
    refine (congrArg (fun R => syscall.handle_nbwait_local (guard st R (wsW K Vc vcpuOf (IoWS (st := st) K Locks s)))
      ar s a number n) e).trans ?_
    exact nbw_accN hA (hPE s hE) (nbw_ioNarP Pm.vn hXe (hPE s hE).io hQ hO) (nbw_nbwNarP Pm.vn hXe (hPE s hE)) h
  dec := by
    intro s a r hE hQ hO h hr s' r' hAlt h'
    change syscall.handle_nbwait_local st ar s a number n = ok r at h
    change syscall.handle_nbwait_local st ar s' a number n = ok r' at h'
    change syscall.handle_nbwait_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a
      number n = ok r'
    rw [nvP_eq]
    exact nbw_decR hA Pm.vn (exOKA_rdCut hXe) (hPE s hE) hQ hO hAlt h hr h'
  prog := IsProg.on (nbw_isProg S number n) _ _ _
  vqU := fun s b v hp hq hb ha => Pm.vqU s b v hp hq.1 hq.2 hb ha

/-- **`nbw_cutOKE` at the PTE words** of a rule-9 layout (`exOKA_pte`). Premises: `nbw_cutOK`'s, `RegionOKP` [J],
`KsNoEA` [J]. -/
theorem nbw_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp)
    (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout) (hA : P0.ArchTotal ar) (hK : RegionOK Kp.toKLayout)
    (hU : E2E.UserOK Kp.toKLayout) (hLA : IoLayA Kp.toKLayout) (number : I64) (n : U64) (hm : E2E.MasksWr st)
    {m0 : U64 → U64} {P : S → Prop}
    (hPE : ∀ s, P s → NbwPre st Kp.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, Kp.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ Kp.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) Kp.toKLayout Locks (L.wr s b v) = IoRS (st := st) Kp.toKLayout Locks s ∧
        IoWS (st := st) Kp.toKLayout Locks (L.wr s b v) = IoWS (st := st) Kp.toKLayout Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (Pm : NbwPremVA (st := st) Kp.toKLayout Kp.vcpus Kp.vcpuOf P) :
    CutOKE (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (nbw_localPathG (m0 := m0) ar hA hK hU hLA number n hm hPE hmA huf) :=
  nbw_cutOKE ar hA hK hU hLA number n hm hPE hmA huf Pm (exOKA_pte hKp hks)

end path

end
end Fl4ProofsA64.P2.AvoidWA
