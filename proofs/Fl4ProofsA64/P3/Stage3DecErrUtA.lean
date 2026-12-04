/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`DecErrSpecPA` for Untyped caps**, from `untyped_decode_refinesA`.

`untyped_decode_refinesA` with `Q := (res.1 is `Preempted` if it is an `Err`)`: its error disjunct is the spec's error
with nothing changed, and the retype after a successful spec decode fails only by preemption (`untyped.retype.preA`).
The premises are the record's (`JSyscallA.decPreA`, `sysPlace`, `utBlk`, `UtDecP.of_live`) exactly as `utDecode_noResetA`.

Named premises: [P] `hv` (the platform's virtualization word), `hfan` (`retypeFanOutLimit = 256`), `A64FrameMasks`; P0's `ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.UtRtDecSiteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 8000000 in
/-- **`DecErrSpecPA` for Untyped caps** (module docstring). -/
theorem DecErrSpecPA.untyped (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hfm : A64FrameMasks st s) (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (hv : ∃ vi, ar.virtualization a = ok vi ∧ (vi = 0#u64 ↔ fl4A64Virt = false))
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr UtCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hP hlab hsl hcr hok hab hbv
    gmi ggc glb gex gmrs
  obtain ⟨p, sb, fi, dev, hc⟩ : ∃ p sb fi dev, capA st s r1.slot = .Untyped p sb fi dev := by
    revert hP
    generalize capA st s r1.slot = c0
    intro h
    cases c0 <;> first | exact ⟨_, _, _, _, rfl⟩ | exact h.elim
  obtain ⟨vi, hvi, hvirt⟩ := hv
  have hcr' := hcr
  rw [hc] at hcr'
  have hc2 : c = absCapA (.Untyped p sb fi dev) := hcr'.2.symm
  obtain ⟨-, argsU, hargsE, hlen, hargsU⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have J3 := J.toJStage3A
  have Je := J3.toJEntA
  have hV : SlotsValidA Z.th (L.mem s) := Je.j.1.cv
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J3.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J3.j5.2.2
  have hR := Je.j.1.st
  have hC := Je.j.1.cdt
  have hPl := Je.j.1.place
  have hO := Je.sys.ent.os
  have hTr : TreeA st OS Z.G.chains Z.G.par s := hC.tree.grow hsub fun x hx hn => hnul x hx hn
  have hsO : cslotAddrA sl ∈ OS := hsub _ (hab.isSlot hPl)
  have hslot : r1.slot = cslotAddrA sl := hsl
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi dev := by rw [← hslot]; exact hc
  have hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi dev) := by
    rw [capA_eq]; exact congrArg ok hcap
  have D := J.decPreA Q.hOS Q.hext
  have P := J3.sysPlace Q.hext Q.hOS Q.cov
  rw [hslot, hcap] at D
  rw [hslot] at P
  have R := UtDecP.of_live D Je.sys.sysl.sys P hcapF Je.sys.sysl.ln Je.sys.sysl.vr Je.sys.sysl.ly
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s = ok true :=
    Je.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hcap]; rfl)
  have hsb : sb.val ≤ 39 := J3.utBlk _ hsO p sb fi dev hcap
  have hdc : untyped.decode st ar s a info.label (msgLenA info buf) r1.slot (.Untyped p sb fi dev) buf e =
      ok (.Err x, s', a') := by
    have hd2 := hd
    rw [hc] at hd2
    simpa only [syscall.decode_invocation, cur_thread_ok, bind_ok] using hd2
  rw [hslot] at hdc
  have hl : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .untypedRetype ↔
      info.label = fl4_abi.label.UntypedRetype := by
    rw [hlab]; exact ut_labelA info.label
  have K := untyped_decode_refinesA ar Z.th s a σ Z.G hR hV hPl hO hTr hC hsub hfm vi hvi hvirt
    hfan info.label (specLabelWord (fl4LabelOf mi.miLabel)) hl (msgLenA info buf) buf argsU hlen
    hargsU sl hab hsO p sb fi dev hcap hrv hsb R.utv.2.2 e excaps hok (fun _ res => PreOnlyA res.1) ?_
  · rw [hdc, WP.spec_ok] at K
    rcases K with ⟨e0, e', hres, hrun, hrel⟩ | ⟨inv, -, hq⟩
    · obtain ⟨h1, -, -⟩ := Prod.mk.inj hres
      have hx : x = e0 := by injection h1
      have hrel' : VsErrRelA x e' := by rw [hx]; exact Or.inl hrel
      obtain ⟨e2, hxe⟩ := sys_of_vsErrRelA hrel'
      refine ⟨e2, e', hxe, hrel', ?_⟩
      rw [hc2]
      have hd' : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
          (Fl4SpecA64.toBl cptr.bv) sl (absCapA (.Untyped p sb fi dev)) excaps buffer =
          Fl4Spec.NonDetE.liftME Fl4Invocation.invokeUntyped
            (fl4DecodeUntypedInvocationVirt (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel))
              (argsU.map UScalar.bv) sl (absCapA (.Untyped p sb fi dev)) (excaps.map Prod.fst)) := rfl
      rw [hd', run_liftME_errA hrun]
      exact Set.mem_singleton _
    · exact absurd (hq x rfl) hne
  · intro nt us dest off win t rd reset fiv _ _ _
    have hS : P0.StoreTotal st := L.total
    step
    exact untyped.retype.preA hA _ a _ _ _ _ _ _ _ _ _

end

end

end Fl4ProofsA64.P3.ReplyErr
