/-
# P2 (AArch64 integration, P2-A64X gen 20): **the syscall_local path at the joint cut** (`sl_cutOKG`, `sl_cutOKP`)

The Architect's ruling of 05:59Z, step 2, the syscall_local slot: `CutOKG Ex` (`P2/E2EPCutVA.lean`) for
`sl_localPathG2`, with no new walk. `P2/CutSlA.lean` states its walks once over a read predicate (`SlRdA` / `SlTabA`
for the accepted runs, `RdCutA` + `SlTabA` for the declines); the joint cut is their instance here.

* **`NcE`** (`NcW ∧ ¬ Ex`), the accepted runs' read predicate: `slRdA_ncE` (`ExOKA Ex`), `slTabA_ncE` (`TabNoEA`);
  the user words (the IPC buffers the ReplyRecv arm reads) are no `Ex` words (`hUE`; for the PTE words a projection
  of `UserOKP.kern`, inside `ROKP`: no new premise, the Architect's ruling of 06:52Z);
* the declines at `NvP Ex` (`exOKA_rdCut`, `slTabA_nvP`);
* **`sl_accE`** (the accepted run on `rsE (VEx …) SlRS` / `wsW SlWS`: `sl_acc` met with `sl_acc_cutR` at `NcE`);
* `tabNoEA_wrU` (`TabNoEA` kept by an aligned user write, the ASID-table words being no user words: `SlNUK.tab`);
* **`sl_cutOKG`** (`CutOKG Ex` at `VQT`); **`sl_cutOKP`** (its PTE instance: `RegionOKP` [J], `KsNoEA` [J],
  `UserOKP.kern`).

Premises: `sl_localPathG2`'s, `SlPremVA` (`VcNone` [J], `VcU` [J], `VcUF` [J]), `ExOKA Ex` [J] (PTE instance:
`RegionOKP` [J], `KsNoEA` [J]), `hUE` (PTE instance: `UserOKP.kern`, in `ROKP`) and, at the entry, `TabNoEA` [J] (in
`VQT`; the epoch contract's, step 3). No [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.CutSlA
import Fl4ProofsA64.P2.CutVmP
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx CutOKG)

noncomputable section
open Classical

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop} {m : U64 → U64}

/-- The accepted runs' read predicate at the joint cut: rule-7/8 free and no `Ex` word. -/
abbrev NcE (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Ex : U64 → Prop) (b : U64) : Prop :=
  NcW K Vc vcpuOf b ∧ ¬ Ex b

theorem slRdA_ncE (hX : ExOKA Ex K) : SlRdA K Vc vcpuOf (NcE K Vc vcpuOf Ex) :=
  ⟨fun b h hr => ⟨h, hX.reg b hr⟩, fun o ho h => ⟨h, hX.ks o ho⟩⟩

theorem slTabA_ncE (hT : TabNoEA Ex K.ksb m) : SlTabA K Vc vcpuOf (NcE K Vc vcpuOf Ex) m :=
  fun hi hhi => ⟨fun h => ⟨h, (hT hi hhi).1⟩, fun lo hlo hne h => ⟨h, (hT hi hhi).2 lo hlo hne⟩⟩

theorem slTabA_nvP (hT : TabNoEA Ex K.ksb m) : SlTabA K Vc vcpuOf (NvP K Vc vcpuOf Ex) m :=
  fun hi hhi => ⟨fun h => ⟨nvA_of_ncW h, (hT hi hhi).1⟩,
    fun lo hlo hne h => ⟨nvA_of_ncW h, (hT hi hhi).2 lo hlo hne⟩⟩

end words

/-- `TabNoEA` at a state is kept by an aligned user write when the ASID-table words are aligned and no user words. -/
theorem tabNoEA_wrU {S : Type} {st : machine.Store S} [L : LawfulStore st] {K : KLayout} {Ex : U64 → Prop} {s : S}
    (hk : L.ksb s = K.ksb) (htab : ∀ hi : U64, hi.val < 128 → Aligned (atAF K.ksb hi) ∧ atAF K.ksb hi ∉ K.user)
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) {b v : U64} (hb : b ∈ K.user) (ha : Aligned b) :
    TabNoEA Ex (L.ksb (L.wr s b v)) (L.mem (L.wr s b v)) := by
  intro hi hhi
  have e : L.mem (L.wr s b v) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
    rw [hk, L.mem_wr _ _ _ _ ha (htab hi hhi).1,
      if_neg (fun (h : b = atAF K.ksb hi) => (htab hi hhi).2 (h ▸ hb))]
  rw [L.ksb_wr, e]
  exact hT hi hhi

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Vc : Set U64} {vcpuOf : U64 → U64}
  {Ex : U64 → Prop}

/-- **An accepted run on the joint cut sets** (`sl_acc` met with `sl_acc_cutR` at `NcE`). -/
theorem sl_accE (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hVU : VcU K Vc) (hXe : ExOKA Ex K)
    (hUE : ∀ b ∈ K.user, ¬ Ex b) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) {a : A} {s1 : S} {a1 : A}
    (h : syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1)) :
    syscall.handle_syscall_local (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (SlRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (SlWS (st := st) K Locks s))) ar s a n found = ok (true, s1, a1) := by
  have hT' : TabNoEA Ex K.ksb (L.mem s) := by rw [← F.B.ksb]; exact hT
  have g1 := sl_acc ar hA F.P h
  have g2 := sl_acc_cutR ar (slRdA_ncE hXe) hA hVn hVU F hE hO (slTabA_ncE hT') (fun b hb h => ⟨h, hUE b hb⟩) h
  rw [rsE_nvP]
  rw [sl_hp] at g1 g2 ⊢
  exact interp_guard_meet _ (sl_noZero n found) s a _ g1
    (interp_mono (R' := NvP K Vc vcpuOf Ex) (fun q hq => ⟨nvA_of_ncW hq.1, hq.2⟩) (fun _ hq => hq) _
      (sl_noZero n found) s a _ g2)

/-- **`CutOKG Ex` for the syscall_local path at `VQT`** (module docstring). Premises: `sl_localPathG2`'s,
`SlPremVA` [J], `ExOKA Ex` [J], `hUE`; `TabNoEA` [J] at the entry (in `VQT`). No [W]. -/
theorem sl_cutOKG (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hX : RegionOKX K) (hU : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) (Pm : SlPremVA (st := st) K Vc vcpuOf P) (hXe : ExOKA Ex K)
    (hUE : ∀ b ∈ K.user, ¬ Ex b) :
    CutOKG Ex K Vc vcpuOf (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk)
      (VQT K Vc vcpuOf Ex (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk)) where
  ds := fun s x hp hq hx =>
    (sl_avoidW7 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm.vn Pm.vu).ds s x hp hq.1.1 hx
  acc := fun s a r hP hQ h hr => by
    obtain ⟨b, s1, a1⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1) at h
    change syscall.handle_syscall_local (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (SlRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (SlWS (st := st) K Locks s))) ar s a n found = ok (true, s1, a1)
    exact sl_accE ar hA Pm.vn Pm.vu hXe hUE (sl_ofP ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk hP)
      hQ.1.1 hQ.1.2 hQ.2 h
  dec := by
    intro s a r hP hQ h hr s' r' hAlt h'
    have F := sl_ofP ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk hP
    change syscall.handle_syscall_local st ar s a n found = ok r at h
    change syscall.handle_syscall_local st ar s' a n found = ok r' at h'
    change syscall.handle_syscall_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a n
      found = ok r'
    rw [nvP_eq]
    have hAlt' : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
    have hr' : r.1 ≠ true := hr
    have hT' : TabNoEA Ex K.ksb (L.mem s) := by rw [← F.B.ksb]; exact hQ.2
    exact sl_decR ar (exOKA_rdCut hXe) hA hm Pm.vn F hQ.1.1 hQ.1.2 (slTabA_nvP hT') h hr' hAlt' h'
  prog := IsProg.on (sl_isProg S n found) _ _ _
  vqU := fun s b v hp hq hb ha => by
    have F := sl_ofP ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk hp
    exact ⟨Pm.vqU s b v hp hq.1.1 hq.1.2 hb ha,
      tabNoEA_wrU F.B.ksb (fun hi hhi => ⟨(hX.asidT hi hhi).2, F.B.nk.tab hi hhi⟩) hq.2 hb ha⟩

/-- **`sl_cutOKG` at the PTE words** of a rule-9 layout (`exOKA_pte`; the user words are no PTE words by
`UserOKP.kern`). Premises: `sl_cutOKG`'s, `RegionOKP` [J], `UserOKP` [J], `KsNoEA` [J]. -/
theorem sl_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp) (hUp : OwnMapP.UserOKP Kp)
    (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout) (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK Kp.toKLayout) (hX : RegionOKX Kp.toKLayout) (hU : E2E.UserOK Kp.toKLayout)
    (hm : E2E.MasksWr st)
    (hSe : SlSets Kp.toKLayout T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ Kp.user) (a0 : A)
    {P : S → Prop}
    (hPE : ∀ s, P s → SlPreB (st := st) ar Kp.toKLayout Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) Kp.toKLayout Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) Kp.toKLayout Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar Kp.toKLayout Locks found s)
    (huf : ∀ s b v, P s → b ∈ Kp.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) Kp.toKLayout Locks (L.wr s b v) = SlRS (st := st) Kp.toKLayout Locks s ∧
        SlWS (st := st) Kp.toKLayout Locks (L.wr s b v) = SlWS (st := st) Kp.toKLayout Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) Kp.toKLayout s)
    (Pm : SlPremVA (st := st) Kp.toKLayout Kp.vcpus Kp.vcpuOf P) :
    CutOKG (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk)
      (VQT Kp.toKLayout Kp.vcpus Kp.vcpuOf (· ∈ Kp.ptes)
        (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk)) :=
  sl_cutOKG ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk Pm (exOKA_pte hKp hks)
    (fun b hb he => (hUp.kern b he).2 hb)

end path

end
end Fl4ProofsA64.P2.AvoidWA
