/-
P3 (aarch64, A64-P3 Lift 1c): **front-end facts the groups' `InvSpecA` share**: the spec's generic label of an FL4
label (`genLabel_specA`), and the spec message info and words against FL4's (`ArgsLabA`,
`JSyscallA.argsLabA`). Moved from `P3/Stage3InvSpecL1A` (statements unchanged), so that the groups upstream of the
`InvSpecA` assembly can use them. No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DispTopA
import Fl4ProofsA64.P3.Stage3InvSpecIpcA
import Fl4ProofsA64.P3.DomainSetDispatchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The spec's generic invocation label of an FL4 label whose spec label is `.genInvocationLabel g`. -/
theorem genLabel_specA {lbl : U64} {g : GenInvocationLabels}
    (e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel g)) :
    genInvocationType (specLabelWord (fl4LabelOf lbl.bv)) = g := by
  rw [e]
  have e' : invocationType (specLabelWord (.spec (.genInvocationLabel g))) = .genInvocationLabel g :=
    invocationType_fromEnumA _
  unfold genInvocationType
  rw [e']

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The spec message info's label and words against FL4's** (module docstring). -/
def ArgsLabA (st : machine.Store S) [L : LawfulStore st] (s : S) (info : msginfo.MessageInfo) (buf : U64)
    (mi : MessageInfo) (args : List Data) : Prop :=
  mi.miLabel = info.label.bv ∧ ∃ argsU : List U64, args = argsU.map UScalar.bv ∧
    (msgLenA info buf).val = argsU.length ∧
    ∀ (i : U64) x, argsU[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x

set_option maxHeartbeats 4000000 in
theorem JSyscallA.argsLabA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : _} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {info : msginfo.MessageInfo} {buf : U64} (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {buffer : Option ObjRef} (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    {mi : MessageInfo} (hmi : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False))
    {args : List Data} (hmrs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)) :
    ArgsLabA st s info buf mi args := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hT : L.curW s ∈ Z.T := J.sr.curT
  have hRV : RegViewA (L.mem s) σ (L.curW s) := fun xs h => (J.ep.at_tcb hT h).regView
  have hmi' : getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False) := ct ▸ hmi
  have e : (args.map fun w => (⟨w⟩ : U64)).map UScalar.bv = args := by
    rw [List.map_map]; exact List.map_id _
  have hmrs' : getMrs (Z := Unit) (specPtr (L.curW s)) buffer mi σ =
      ({((args.map fun w => (⟨w⟩ : U64)).map UScalar.bv, σ)}, False) := by
    rw [e, ← ct]; exact hmrs
  obtain ⟨hlen, hargs, -⟩ := J.j.1.argsJ hRV hinfo hmi' hBV hmrs'
  obtain ⟨xs, hks, -, hmw, -⟩ := J.j.1.curViewA hRV
  have hlab : mi.miLabel = info.label.bv := by
    have e := single_fstA (hmi'.symm.trans (getMessageInfo_eqA hks))
    have hm := msg_info_specA (L := L) s (L.curW s)
    rw [hinfo, WP.spec_ok] at hm
    rw [e, hm.1, hmw]
    exact label_maskA _
  exact ⟨hlab, args.map fun w => (⟨w⟩ : U64), e.symm, by simpa using hlen, hargs⟩

end

end

end Fl4ProofsA64.P3
