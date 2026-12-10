/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, `performIoportControlInvocation`** (l4v `invoke_ioport_control_reads_respects`).

`setIoportMask f l true` writes `x64AllocatedIoPorts` to `fun p => if f ≤ p ≤ l then true else old p`: both runs write the same range with the same
value, so the equivalence on the readable I/O ports (`EquivForX T`) is kept pointwise. The cap insertion is `capInsert_rr` (the write does not
touch the CDT). Hypotheses: the two slots are readable and have one label, the CDT is label-consistent (`CdtLab`). No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIrqX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The write of `setIoportMask f l v`. -/
def ioU (s : State DetExt) (f l : IoPort) (v : Bool) : State DetExt :=
  { s with archState := { s.archState with
      x64AllocatedIoPorts := fun p => if p ≥ f ∧ p ≤ l then v else s.archState.x64AllocatedIoPorts p } }

omit [HasIoAbs L] in
theorem sef_ioU {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (f l : IoPort) (v : Bool) :
    StatesEquivForX P Q R S T (ioU s f l v) (ioU t f l v) :=
  have hp : EquivForX T (fun σ : State DetExt => σ.archState.x64AllocatedIoPorts) (ioU s f l v) (ioU t f l v) := by
    intro x hx
    show (if x ≥ f ∧ x ≤ l then v else s.archState.x64AllocatedIoPorts x) = (if x ≥ f ∧ x ≤ l then v else t.archState.x64AllocatedIoPorts x)
    by_cases c : x ≥ f ∧ x ≤ l
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
      exact h.ioPorts x hx
  { h with ioPorts := hp }

theorem ioU_rr {aag : PASX L} {l' : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l' s t)
    (f l : IoPort) (v : Bool) :
    ReadsEquivX aag (ioU s f l v) (ioU t f l v) ∧ AffectsEquivX aag l' (ioU s f l v) (ioU t f l v) :=
  ⟨{ hI with states := fun d hd => sef_ioU (hI.states d hd) f l v }, fun hc => sef_ioU (hA hc) f l v⟩

theorem setIoportMask_mem {f l : IoPort} {v : Bool} {s : State DetExt} {x : Unit × State DetExt}
    (hx : x ∈ ((setIoportMask f l v : SMonad DetExt Unit) s).1) : x.2 = ioU s f l v := by
  unfold setIoportMask at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (s.archState.x64AllocatedIoPorts, s) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  exact (Prod.mk.inj h2).2

theorem setIoportMask_rr {aag : PASX L} {l' : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l' s t)
    (f l : IoPort) (v : Bool) : ERun aag l' (setIoportMask f l v : SMonad DetExt Unit) s t := fun x hx y hy => by
  rw [setIoportMask_mem hx, setIoportMask_mem hy]
  exact ⟨Subsingleton.elim _ _, ioU_rr hI hA f l v⟩

/-- **`invoke_ioport_control_reads_respects`**. -/
theorem ioportControl_rr {aag : PASX L} {l' : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l' s t)
    (f l : IoPort) {dest ctrl : CslotPtr} (hs : aag.canRead ctrl.1) (hd : aag.canRead dest.1)
    (hlab : aag.objAbs ctrl.1 = aag.objAbs dest.1) (hLs : CdtLab aag s) (hLt : CdtLab aag t) :
    ERun aag l' (performIoportControlInvocation (.ioPortControlInvocation f l dest ctrl) : SMonad DetExt Unit) s t := by
  unfold performIoportControlInvocation
  refine rr_bind (setIoportMask_rr hI hA f l true) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain rfl : s1 = ioU s f l true := setIoportMask_mem h1
  obtain rfl : t1 = ioU t f l true := setIoportMask_mem g1
  exact pureBind_rr (capIns_rr hI1 hA1 _ hs hd hlab (cdtLab_of hLs rfl) (cdtLab_of hLt rfl))

end

end Fl4Proofs.P4
