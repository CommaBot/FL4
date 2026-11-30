/-
# P2 (AArch64 top, stage-2 prep): **`vm_avoidW7`, the VM-fault local path at the rule-7 read cut**

`AvoidW7` (`P2/AvoidW7A.lean`) for `vm_localPath`, from `vm_acc_cut` (`P2/AvoidWAVm.lean`) without a new walk:
the rule-7 lock words are made **user words** of a layout `K7 K Vc` (`K` with `user := K.user ∪ V7A Vc`). The
regions, `own`, `GRegA`, `GuestWA` and `VmWS` of `K7 K Vc` are `K`'s (they do not read `user`), and `VmRS` of
`K7 K Vc` is `VmRS` of `K` without rule-7 lock words, so `vm_acc_cut` at `K7 K Vc` is the accepted run on
`guard st (rs7 Vc (rsW K vcpuOf VmRS)) (wsW K Vc vcpuOf VmWS)` (`vm_acc_cut7`). The entry facts move to `K7 K Vc`
(`VmPre.k7`): `VmLayA.user` for a rule-7 lock word is `VcNone` (region `.none`) and `VcOut.ks` (outside the
kernel-state block), `VmPre.tab` (the ASID words `set_vm_root` reads are in `VmRS`) is `VcOut.ks` / `VcOut.pool`.

Premises: `vm_avoidW`'s (`VcNone` [J], `hTT` [J], `VcEnt.vof` [J], `VcEnt.ctub` [P], `vm_localPath`'s own) and
`VcOut` [J] at each entry. No [W].
-/
import Fl4ProofsA64.P2.AvoidW7A
import Fl4ProofsA64.P2.AvoidWAVm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-- `K` with the rule-7 lock words added to its user words (a proof device: every other field is `K`'s). -/
def K7 (K : KLayout) (Vc : Set U64) : KLayout := { K with user := {b | b ∈ K.user ∨ V7A Vc b} }

theorem k7_user {K : KLayout} {Vc : Set U64} {b : U64} : b ∈ (K7 K Vc).user ↔ b ∈ K.user ∨ V7A Vc b := Iff.rfl

theorem k7_nu {K : KLayout} {Vc : Set U64} {b : U64} (h1 : b ∉ K.user) (h2 : ¬ V7A Vc b) : b ∉ (K7 K Vc).user :=
  fun h => (k7_user.1 h).elim h1 h2

section vm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} {ar : machine.Arch A} {s : S}

/-- **`VmPre` at `K7 K Vc`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VmPre.k7 (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (hVn : VcNone K Vc)
    (hO : VcOut Vc (L.ksb s) (L.mem s)) : VmPre st ar (K7 K Vc) T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s := by
  have hf := P.lay.ksf
  have hu : ∀ b ∈ (K7 K Vc).user, region K b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488) := by
    intro b hb
    rcases k7_user.1 hb with hb | ⟨v, hv, hin, -⟩
    · exact P.lay.user b hb
    refine ⟨hVn v hv b hin, fun ⟨h1, h2⟩ => hO.ks (core.num.U64.wrapping_sub b K.ksb) ?_ ⟨v, hv, ?_⟩⟩
    · simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
    · have e : core.num.U64.wrapping_add (L.ksb s) (core.num.U64.wrapping_sub b K.ksb) = b := by
        rw [← P.kb]
        apply UScalar.eq_of_val_eq
        simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
        omega
      rw [e]; exact hin
  exact { P with
    lay := { P.lay with user := hu }
    tab := fun hi hhi =>
      ⟨⟨(P.tab hi hhi).1.1, k7_nu (P.tab hi hhi).1.2.1 (hO.n7at hhi), (P.tab hi hhi).1.2.2⟩,
        fun lo hlo hne => ⟨((P.tab hi hhi).2 lo hlo hne).1,
          k7_nu ((P.tab hi hhi).2 lo hlo hne).2.1 (hO.n7pool hhi hne hlo), ((P.tab hi hhi).2 lo hlo hne).2.2⟩⟩ }

/-- `K7 K Vc`'s cut read set is `K`'s with the rule-7 read cut. -/
theorem vRS_k7 : vRS st (K7 K Vc) vcpuOf Locks s = rs7 Vc (rsW K vcpuOf (VmRS (st := st) K Locks s)) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨⟨h1, fun h => h2 (k7_user.2 (Or.inl h)), h3⟩, h4⟩, fun h => h2 (k7_user.2 (Or.inr h))⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨⟨h1, k7_nu h2 h5, h3⟩, h4⟩

theorem vWS_k7 : vWS st (K7 K Vc) Vc vcpuOf Locks s = wsW K Vc vcpuOf (VmWS (st := st) K Locks s) := rfl

/-- **The accepted VM-fault local path at the rule-7 read cut** (`vm_acc_cut` at `K7 K Vc`). -/
theorem vm_acc_cut7 (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) (hVn : VcNone K Vc)
    (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) {a : A} {addr code : U64} {r : Bool × S × A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local (guard st (rs7 Vc (rsW K vcpuOf (VmRS (st := st) K Locks s)))
      (wsW K Vc vcpuOf (VmWS (st := st) K Locks s))) ar s a addr code = ok r := by
  have k := vm_acc_cut (K := K7 K Vc) (Vc := Vc) (vcpuOf := vcpuOf) hA (P.k7 hVn hO) ⟨hQ.vof, hQ.ctub⟩ hVn hTT h hr
  rw [vRS_k7, vWS_k7] at k
  exact k

end vm

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} (ar : machine.Arch A)

/-- **`AvoidW7` for the VM-fault local path** (module docstring): `vm_avoidW` at the rule-7 read cut. Premises:
`vm_avoidW`'s; at each entry `VcOut` [J] too. No [W]. -/
theorem vm_avoidW7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLay : VmLayA K)
    {addr code : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) :
    AvoidW7 K Vc vcpuOf (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
      ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf) where
  acc := fun s a r hE hQ hO h hr =>
    vm_acc_cut7 hA (hE : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
      (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) hVn hTT h hr
  ds := (vm_avoidW (Vc := Vc) (vcpuOf := vcpuOf) ar hA hK hU hLay hm hmA huf hVn hTT).ds

end path

end
end Fl4ProofsA64.P2.AvoidWA
