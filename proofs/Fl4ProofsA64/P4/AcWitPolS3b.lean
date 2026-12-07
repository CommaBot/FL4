/-
P4 (DESIGN.md §9), S3b, AArch64: **a two-label policy refining any state, with the current thread's class as the subject.**

For any state `σ` and thread `c`, `wsAag σ c` is a `PasRefined` policy whose subject owns `c` and everything connected to it
(`WitC`: the undirected closure of the state's authority edges, plus the attachments the policy-shape clauses need: IRQ
nodes, holders of IRQ-controlling and ASID-bearing caps, ASID pools and roots, reply-cap holders and the Reply objects they
name, receive-blocked threads and their Reply). The bystander label `true` owns the rest. The policy is S1's `witPol`
(self-authority at each label, bystander `control` over the subject, subject `notify` over the bystander), so the subject
has no `control` over the bystander (`wsAag_nontrivial`). Flags `mayActivate`, `mayEditReadyQueues`, `maySendIrqs`,
`mayFireTimers`, `mayChangeDomains` hold, `domainAbs` is total, `replyGrantLabels` is everything.

No premise. New module.
-/
import Fl4ProofsA64.P4.AcWitness

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64
open Classical

noncomputable section

variable {Z : Type}

/-- The generating relation of the subject's class (module docstring). -/
inductive WitG (σ : State Z) (c : ObjRef) : ObjRef → ObjRef → Prop
  | edge {x y : ObjRef} {a : Auth} : StateObjsToPolicy σ x a y → WitG σ c x y
  | irqNode (i : Irq) : WitG σ c (σ.interruptIrqNode i) c
  | irqHolder (ptr : CslotPtr) (cap : Cap) (irq : Irq) :
      capsOfState σ ptr = some cap → irq ∈ capIrqsControlled cap → WitG σ c ptr.1 c
  | asidHolder (ptr : CslotPtr) (a : ArchCap) (asid : Asid) :
      capsOfState σ ptr = some (.archObjectCap a) → asid ∈ acapAsid a → WitG σ c ptr.1 c
  | asidPool (asid : Asid) (pp : ObjRef) :
      σ.archState.armAsidTable (asidHighBitsOf asid) = some pp → asid ≠ 0 → WitG σ c pp c
  | asidRoot (asid : Asid) (pp root : ObjRef) :
      σ.archState.armAsidTable (asidHighBitsOf asid) = some pp →
      (∃ f, σ.kheap pp = some (.archObj (.asidPool f)) ∧ f (asidLowBitsOf asid) = some (.asidPoolVSpace root)) →
      WitG σ c root c
  | replyCap (sl : CslotPtr) (r : ObjRef) (rr : CapRights) :
      capsOfState σ sl = some (.replyCap r rr) → WitG σ c sl.1 r
  | recvReply (t : ObjRef) (x : Tcb) (ep : ObjRef) (r : ObjRef) (pl : ReceiverPayload) :
      σ.kheap t = some (.tcb x) → x.tcbState = .blockedOnReceive ep (some r) pl → WitG σ c t r

/-- The subject's class. -/
def WitC (σ : State Z) (c x : ObjRef) : Prop := Relation.EqvGen (WitG σ c) c x

theorem WitC.refl (σ : State Z) (c : ObjRef) : WitC σ c c := Relation.EqvGen.refl _

theorem WitC.iff {σ : State Z} {c x y : ObjRef} (h : WitG σ c x y) : WitC σ c x ↔ WitC σ c y :=
  ⟨fun hx => Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ h),
   fun hy => Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))⟩

/-- The policy of the witness (module docstring). -/
def wsAag (σ : State Z) (c : ObjRef) : PASA Bool :=
  { objAbs := fun x => decide (¬ WitC σ c x), asidAbs := fun _ => false, irqAbs := fun _ => false, policy := witPol,
    subject := false, mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True,
    mayChangeDomains := True, domainAbs := fun _ => Set.univ, replyGrantLabels := Set.univ }

theorem wsAag_obj {σ : State Z} {c x : ObjRef} : (wsAag σ c).objAbs x = false ↔ WitC σ c x := by
  show decide (¬ WitC σ c x) = false ↔ _
  simp

theorem wsAag_adj {σ : State Z} {c x y : ObjRef} (h : WitG σ c x y) :
    (wsAag σ c).objAbs x = (wsAag σ c).objAbs y := by
  show decide (¬ WitC σ c x) = decide (¬ WitC σ c y)
  simp [WitC.iff h]

theorem wsAag_att {σ : State Z} {c x : ObjRef} (h : WitG σ c x c) : (wsAag σ c).objAbs x = false :=
  wsAag_obj.2 ((WitC.iff h).2 (WitC.refl σ c))

theorem wsAag_own (σ : State Z) (c : ObjRef) : (wsAag σ c).objAbs c = (wsAag σ c).subject :=
  wsAag_obj.2 (WitC.refl σ c)

theorem wsAag_nontrivial (σ : State Z) (c : ObjRef) :
    ((wsAag σ c).subject, Auth.control, true) ∉ (wsAag σ c).policy := witAag_nontrivial

theorem wsAag_wf (σ : State Z) (c : ObjRef) : (wsAag σ c).PolicyWf := by
  have same : ∀ {l l' : Bool} {a : Auth}, (l, a, l') ∈ (wsAag σ c).policy → a ≠ .control → a ≠ .notify → l = l' :=
    fun h => witPol_same h
  refine ⟨fun a' h => ?_, fun a => witPol_refl _, fun s r ep hg hr => ?_, fun _ _ n h => h,
    fun s ep h => ?_, fun s r ep hc hr => ?_, fun s r h => ?_, fun l1 l2 l3 h1 h2 => ?_, fun s r ep hc hr _ => ?_,
    fun t n sc hr hs => ?_, fun _ l n _ => witPol_notify n, fun _ _ => Set.mem_univ _,
    fun s t ep sc h1 h2 h3 => ?_, fun t c sc h1 h2 => ?_, fun s n h => ?_,
    fun s t ep h1 h2 _ => ?_⟩
  · rcases h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩
    · cases h1
    · exact h2.symm
    · cases h2
  · obtain rfl := same hg (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact ⟨witPol_refl _, witPol_refl _⟩
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same hc (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same hc (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact ⟨witPol_refl _, witPol_refl _⟩
  · obtain rfl := same hr (by decide) (by decide)
    obtain rfl := same hs (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    obtain rfl := same h3 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact ⟨witPol_refl _, fun _ => witPol_refl _⟩

/-- **The policy refines the state.** -/
theorem wsAag_refined (σ : State Z) (c : ObjRef) : PasRefined (wsAag σ c) σ where
  wf := wsAag_wf σ c
  irqMap := fun i => wsAag_att (WitG.irqNode i)
  domMap := fun _ _ _ => Set.mem_univ _
  objs := fun x a y h => by
    rw [wsAag_adj (WitG.edge h)]
    exact witPol_refl _
  asids := fun l a l' h => by
    cases h with
    | asid ptr ac asid hc ha =>
      rw [wsAag_att (WitG.asidHolder ptr ac asid hc ha)]
      exact witPol_refl _
    | pool asid pp ht hne =>
      rw [wsAag_att (WitG.asidPool asid pp ht hne)]
      exact witPol_refl _
    | lookup asid pp root ht hf =>
      rw [wsAag_att (WitG.asidRoot asid pp root ht hf)]
      exact witPol_refl _
  irqs := fun l a l' h => by
    cases h with
    | controlled ptr cap irq hc hi =>
      rw [wsAag_att (WitG.irqHolder ptr cap irq hc hi)]
      exact witPol_refl _
  replyCapLabel := fun sl r rr h => wsAag_adj (WitG.replyCap sl r rr h)
  recvReplyLabel := fun t x ep r pl hk hs => wsAag_adj (WitG.recvReply t x ep r pl hk hs)
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _

end

end Fl4ProofsA64.P4
