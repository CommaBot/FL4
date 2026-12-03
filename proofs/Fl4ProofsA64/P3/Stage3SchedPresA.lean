/-
P3 (aarch64, A64-P3 Stage-3 integration; Architect 23:50Z `stage3-schedpres-contract.md` §5): **`JStage3A` across the
scheduler steps**.

* **G1, narrowed write set.** `SWrA` (hence `MWrA` and `MFrA`; `P3/ScSWrA`) now covers the kernel-state *global*
  words `[0, 224)` and the 128 *node blocks* `[223488, 772352)`, not the whole kernel-state block. It is strictly off
  the IRQ-node slots `[43232, 215264)`, `OS`, VSpace and frames. `SchedWrA := MWrA` below is the contract's name for
  that set; the ratified MCS-19 statements keep their text and now export the narrower footprint.
* **`IrqSlotsKeepA.of_swr`**: a step writing only in `SWrA` keeps the IRQ-node slot region. This discharges the
  temporary [J] `IrqSlotsKeepA` (`hirqR` / `hirqU`) at every scheduler-word step.

No named premise.
-/
import Fl4ProofsA64.P3.ReplyXferFactsA
import Fl4ProofsA64.P3.ReplyPopFootA
import Fl4ProofsA64.P3.Stage3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The contract's `SchedWrA`**: the narrowed scheduler write set (`MWrA`, module docstring). -/
abbrev SchedWrA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  MWrA (st := st) Z m σ s b

/-- A scheduler word of a TCB of `Z.T` lies inside the TCB object. -/
theorem SchedSRN.swr_tcb_in {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {u b : U64} (hu : u ∈ Z.T)
    (h : b = scA u ∨ b = nextA .Sched u ∨ b = prevA .Sched u ∨ b = inqA u) :
    u.val ≤ b.val ∧ b.val < u.val + 4096 := by
  have hfit := (H.core.tcbs u hu).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := by
    intro K hK; rw [wa_valm]; omega
  rcases h with e | e | e | e
  · change b = wa u 3464#u64 at e
    rw [e, hv _ (by simp)]; simp
  · change b = wa u 3480#u64 at e
    rw [e, hv _ (by simp)]; simp
  · change b = wa u 3488#u64 at e
    rw [e, hv _ (by simp)]; simp
  · change b = wa u 3592#u64 at e
    rw [e, hv _ (by simp)]; simp

/-- **The scheduler words are off the IRQ-node slot region.** -/
theorem SchedSRN.swr_off_irq {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {b : U64} (h : SWrA (st := st) Z s b) :
    b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
  rcases h with h | ⟨u, hu, e⟩
  · unfold SKsA at h; omega
  · have hin := H.swr_tcb_in hu e
    rcases H.tcb_ks hu with h | h
    · omega
    · unfold ksSizeA at h; omega

/-- **`IrqSlotsKeepA` from the scheduler write set** (module docstring). -/
theorem IrqSlotsKeepA.of_swr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (w : WritesIn st s s' (SWrA (st := st) Z s)) :
    IrqSlotsKeepA (st := st) s s' := by
  intro b hb hlo hhi
  refine w.mem_eq hb fun h => ?_
  have := H.swr_off_irq h
  omega

/-- The same from the bundle `MFrA`, through the scheduler-word part (the SC footprint is off the kernel-state
block). -/
theorem IrqSlotsKeepA.of_mwr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (F : MFrA (st := st) Z m s s' σ σ') :
    IrqSlotsKeepA (st := st) s s' := by
  intro b hb hlo hhi
  refine F.wr.mem_eq hb fun h => ?_
  rcases h with hs | hs
  · have := H.scp.ks_out hs
    have hk : ksSizeA = 788736 := rfl
    omega
  · have := H.swr_off_irq hs
    omega

section ipcfoot
variable {N E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- **The IPC objects' words are off the IRQ-node slot region**: endpoint, reply, TCB and buffer words
(`EWrite`) and the reply link words (`RLinkW`). -/
theorem SchedSRN.ewrite_off_irq {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf) {b : U64} (h : EWrite Z.T E R Bf b ∨ RLinkW R b) :
    b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
  have typed : ∀ p z, Z.th p = some (.other z) → p.val ≤ b.val → b.val < p.val + z →
      b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
    intro p z hp hlo hhi
    have hk := H.place.ks p (.other z) hp (fun irq => by have := H.place.irqK hp irq; cases this)
    change p.val + z ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ p.val at hk
    have hks : ksSizeA = 788736 := rfl
    omega
  have tcbOff : ∀ t ∈ Z.T, t.val ≤ b.val → b.val < t.val + 4096 →
      b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
    intro t ht hlo hhi
    rcases H.tcb_ks ht with h | h
    · omega
    · unfold ksSizeA at h; omega
  rcases h with (⟨e, he, h | h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h) | ⟨r, hr, h | h⟩
  · exact typed e 16 (P.endpoint e he) (by omega) (by omega)
  · exact typed e 16 (P.endpoint e he) (by omega) (by omega)
  · exact typed r 32 (P.reply r hr) (by omega) (by omega)
  · obtain ⟨h1, h2⟩ := h
    exact tcbOff t ht h1 (by unfold TWOffN at h2; omega)
  · exact tcbOff t ht (by unfold TL at h; omega) (by unfold TL at h; omega)
  · obtain ⟨p, len, hp, h1, h2⟩ := P.buffer b h
    exact typed p len hp h1 h2
  · obtain ⟨-, v⟩ := replyNextPlaceA (Z := Z) PE hr
    have ev := congrArg UScalar.val h
    rw [v] at ev
    exact typed r 32 (P.reply r hr) (by omega) (by omega)
  · obtain ⟨-, v⟩ := replyPrevPlaceA (Z := Z) PE hr
    have ev := congrArg UScalar.val h
    rw [v] at ev
    exact typed r 32 (P.reply r hr) (by omega) (by omega)

/-- **`IrqSlotsKeepA` from the reply-removal footprint `ReplyFootW`** (discharges `hirqR` / `hirqU`). -/
theorem IrqSlotsKeepA.of_replyFoot {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s1 : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf) (w : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf)) :
    IrqSlotsKeepA (st := st) s s1 := by
  intro b hb hlo hhi
  refine w.mem_eq hb fun h => ?_
  rcases h with h | h | h
  · have := H.ewrite_off_irq PE P (Or.inl h); omega
  · rcases h with hs | hs
    · have := H.scp.ks_out hs
      have hk : ksSizeA = 788736 := rfl
      omega
    · have := H.swr_off_irq hs; omega
  · have := H.ewrite_off_irq PE P (Or.inr h); omega

end ipcfoot

/-! ## `JAtZAX` across a scheduler step -/

/-- The TCB fields the CSpace and VCPU parts of `JAtZAX` read: the seven cap slots and the two VCPU links. -/
def TcbSlotKeepA (x x' : Fl4SpecA64.Tcb) : Prop :=
  Fl4SpecA64.tcbCnodeMap x' = Fl4SpecA64.tcbCnodeMap x ∧ x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧
    x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu

/-- **What a scheduler or IPC step may do to one non-TCB object** (Architect 01:27Z widening): replace an SC, or a
notification, an endpoint or a reply by one of the same kind. -/
def FrameStepA (o o' : Fl4SpecA64.KernelObject) : Prop :=
  (∃ y n y' n', o = .schedContext y n ∧ o' = .schedContext y' n') ∨
  (∃ a b, o = .notification a ∧ o' = .notification b) ∨ (∃ a b, o = .endpoint a ∧ o' = .endpoint b) ∨
  ∃ a b, o = .reply a ∧ o' = .reply b

/-- The kinds `FrameStepA` may change: SC, notification, endpoint, reply. -/
def FrameKindA (o : Fl4SpecA64.KernelObject) : Prop :=
  (∃ y n, o = .schedContext y n) ∨ (∃ a, o = .notification a) ∨ (∃ a, o = .endpoint a) ∨ ∃ a, o = .reply a

theorem FrameStepA.kind {o o' : Fl4SpecA64.KernelObject} (h : FrameStepA o o') : FrameKindA o := by
  rcases h with ⟨y, n, _, _, rfl, _⟩ | ⟨a, _, rfl, _⟩ | ⟨a, _, rfl, _⟩ | ⟨a, _, rfl, _⟩
  · exact Or.inl ⟨y, n, rfl⟩
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

theorem FrameStepA.kind' {o o' : Fl4SpecA64.KernelObject} (h : FrameStepA o o') : FrameKindA o' := by
  rcases h with ⟨_, _, y, n, _, rfl⟩ | ⟨_, a, _, rfl⟩ | ⟨_, a, _, rfl⟩ | ⟨_, a, _, rfl⟩
  · exact Or.inl ⟨y, n, rfl⟩
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

theorem FrameKindA.tcb_not {x : Fl4SpecA64.Tcb} : ¬ FrameKindA (.tcb x) := by
  rintro (⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩) <;> cases e

theorem FrameStepA.trans {o1 o2 o3 : Fl4SpecA64.KernelObject} (h1 : FrameStepA o1 o2) (h2 : FrameStepA o2 o3) :
    FrameStepA o1 o3 := by
  rcases h1 with ⟨y, n, y', n', rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
  rcases h2 with ⟨y2, n2, y3, n3, e2, rfl⟩ | ⟨a2, b2, e2, rfl⟩ | ⟨a2, b2, e2, rfl⟩ | ⟨a2, b2, e2, rfl⟩ <;>
  cases e2 <;>
  first
  | exact Or.inl ⟨_, _, _, _, rfl, rfl⟩
  | exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))

/-- **A scheduler spec step**: objects are kept, or are TCBs with the same cap slots and VCPU links, or are SCs,
notifications, endpoints or replies replaced by one of their kind; the IRQ state, ASID table, CDT and original-cap map
are kept. -/
structure SpecSchedA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    (∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ TcbSlotKeepA x x') ∨
    ∃ o o', σ.kheap p = some o ∧ σ'.kheap p = some o' ∧ FrameStepA o o'
  irqS : σ'.interruptStates = σ.interruptStates
  irqN : σ'.interruptIrqNode = σ.interruptIrqNode
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap

namespace SpecSchedA
variable {σ σ' : Fl4SpecA64.State Unit} (H : SpecSchedA σ σ')
include H

theorem keep {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : σ.kheap p = some ko)
    (ht : ∀ x, ko ≠ .tcb x) (hs : ¬ FrameKindA ko) : σ'.kheap p = some ko := by
  rcases H.kh p with e | ⟨x, x', e1, -⟩ | ⟨o, o', e1, -, f⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (ht x)
  · rw [h] at e1; cases e1; exact absurd f.kind hs

theorem back {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : σ'.kheap p = some ko)
    (ht : ∀ x, ko ≠ .tcb x) (hs : ¬ FrameKindA ko) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨x, x', -, e2, -⟩ | ⟨o, o', -, e2, f⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (ht x')
  · rw [h] at e2; cases e2; exact absurd f.kind' hs

theorem tcb {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ x', σ'.kheap p = some (.tcb x') ∧ TcbSlotKeepA x x' := by
  rcases H.kh p with e | ⟨y, y', e1, e2, hy⟩ | ⟨o, o', e1, -, f⟩
  · exact ⟨x, by rw [e]; exact h, rfl, rfl, rfl⟩
  · rw [h] at e1
    obtain rfl : x = y := by injection e1 with e1; injection e1
    exact ⟨y', e2, hy⟩
  · rw [h] at e1; cases e1; exact absurd f.kind FrameKindA.tcb_not

/-- An object that is neither a TCB nor of a changeable kind is untouched. -/
theorem other {p : Fl4SpecA64.ObjRef} (ht : ∀ x, σ.kheap p ≠ some (.tcb x))
    (hs : ∀ o, FrameKindA o → σ.kheap p ≠ some o) : σ'.kheap p = σ.kheap p := by
  rcases H.kh p with e | ⟨x, x', e1, -⟩ | ⟨o, o', e1, -, f⟩
  · exact e
  · exact absurd e1 (ht x)
  · exact absurd e1 (hs o f.kind)

end SpecSchedA

/-- **The memory a scheduler step keeps** among the words `JAtZAX` reads: the CSpace / TCB slots, the TCB VCPU
links, the VCPUs, the IRQ states and the VSpace and Stage-2 words. -/
structure SchedKeepMemA (Z : XSetsA) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  slot : ∀ y, SlotWA Z.th y → ∀ w, (w = y ∨ w = wa y 8#u64 ∨ w = wa y 16#u64 ∨ w = wa y 24#u64) →
    L.mem s' w = L.mem s w
  tcbW : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧ L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)
  vcW : ∀ v ∈ Z.V, L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)
  irqW : ∀ i : U64, i.val < 5376 → L.mem s' (irqWordA (L.ksb s) i) = L.mem s (irqWordA (L.ksb s) i)
  vs : ∀ w, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) w → L.mem s' w = L.mem s w
  ext : ∀ w, ExtFootE Z.X Z.Y Z.T2 w → L.mem s' w = L.mem s w

variable {A : Type} in
/-- **`JAtZAX` across a scheduler step**: the scheduler relations and the nodes' cursor typing come from the step's
post, the rest from `SchedKeepMemA` and `SpecSchedA`. The sibling of `JAtZAX.of_slot` (which needs agreement on all of
`FootNA`, including the words a scheduler step writes). -/
theorem JAtZAX.of_sched {AR : A → HwRootA → Prop} {Z : XSetsA} {s s' : S} {a a' : A}
    {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (J : JAtZAX (L := L) AR Z s a σ m)
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (H : SchedKeepMemA (st := st) Z s s') (HS : SpecSchedA σ σ') (har : AR a' Z.hw)
    (hsch : SchedRelA (L := L) Z.T Z.C Z.Cs curOf curScOf s' σ' m)
    (hrest : SchedRestA (L := L) { Z with Q := Q, R := R, curOf := curOf, curScOf := curScOf } s' σ' m)
    (hidleT : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
    (hidleC : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) ∈ Z.C)
    (hcurT : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) ∈ Z.T)
    (hcscC : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.CUR_SC) ∈ Z.C) :
    JAtZAX (L := L) AR { Z with Q := Q, R := R, curOf := curOf, curScOf := curScOf } s' a' σ' m := by
  obtain ⟨J, V, X, Y⟩ := J
  have hcap : ∀ y, SlotWA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    unfold capAtA
    rw [H.slot y hy _ (Or.inl rfl), H.slot y hy _ (Or.inr (Or.inl rfl))]
  have hst : StateRelA Z.th (L.mem s') σ' := by
    constructor
    · intro p r hp
      obtain ⟨cs, h1, h2, h3⟩ := J.st.cnode p r hp
      refine ⟨cs, HS.keep h1 (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2, fun idx hl => ?_⟩
      obtain ⟨ac, e, hr⟩ := h3 idx hl
      exact ⟨ac, e, by rw [hcap _ (Or.inr ⟨p, r, hp, idx, hl, rfl⟩)]; exact hr⟩
    · intro t ht
      obtain ⟨x, h1, h2⟩ := J.st.tcb t ht
      obtain ⟨x', e', hx⟩ := HS.tcb h1
      refine ⟨x', e', fun i hi => ?_⟩
      obtain ⟨ac, e, hr⟩ := h2 i hi
      refine ⟨ac, by rw [hx.1]; exact e, ?_⟩
      rw [hcap _ (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hr
  have hcdt : CdtRelA st Z.th s' σ' Z.G :=
    CdtRelA.mkA (treeA_of_mem J.cdt.tree fun y hy =>
        ⟨H.slot y (Or.inl hy) _ (Or.inl rfl), H.slot y (Or.inl hy) _ (Or.inr (Or.inl rfl)),
          H.slot y (Or.inl hy) _ (Or.inr (Or.inr (Or.inl rfl))), H.slot y (Or.inl hy) _ (Or.inr (Or.inr (Or.inr rfl)))⟩)
      (by rw [HS.cdt]; exact J.cdt.cdt) (by rw [HS.cdt]; exact J.cdt.cdt_slot)
      (fun sl hs => by
        have e : revA (L.mem s') (cslotAddrA sl) = revA (L.mem s) (cslotAddrA sl) := by
          unfold revA
          rw [H.slot _ (absSlot_w hs) _ (Or.inr (Or.inr (Or.inr rfl)))]
        rw [HS.orig, e]; exact J.cdt.orig sl hs)
      J.cdt.par_slot (by unfold SpecPOA; rw [HS.cdt, HS.orig]; exact J.cdt.po)
  have J' : JAtZA (L := L) AR { Z with Q := Q, R := R, curOf := curOf, curScOf := curScOf } s' a' σ' m :=
    { st := hst
      cdt := hcdt
      sch := hsch
      ar := har
      place := by rw [H.ksb]; exact J.place
      irq :=
        { st := fun i hi => by rw [H.ksb, H.irqW i hi, HS.irqS]; exact J.irq.st i hi
          node := fun i hi => by rw [H.ksb, HS.irqN]; exact J.irq.node i hi }
      rest := hrest
      thT := J.thT
      csN := J.csN
      idleT := hidleT
      idleC := hidleC
      curT := hcurT
      cscC := hcscC
      ksFit := by rw [H.ksb]; exact J.ksFit
      scOffD := J.scOffD
      cv := fun y hy => by rw [hcap y (Or.inl hy)]; exact J.cv y hy
      pml := fun y hy => by rw [hcap y (Or.inl hy)]; exact J.pml y hy
      vs := by
        refine (show VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ from ?_).of_spec HS.asid fun p hp =>
          HS.other (fun x h => J.vs.not_tcb hp h) (fun o ho h => ?_)
        · rw [H.ksb]; exact J.vs.of_mem fun b hb => H.vs b hb
        · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · obtain ⟨f, hk, -⟩ := J.vs.pool q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
          · obtain ⟨t, hk, -⟩ := J.vs.pt q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
          · obtain ⟨l1, hk, -⟩ := J.vs.high q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      ext := by
        refine (J.ext.of_mem fun b hb => H.ext b hb).of_spec fun q hq =>
          HS.other (fun x h => J.ext.not_tcb hq x h) (fun o ho h => ?_)
        rcases hq with hq | hq
        · obtain ⟨es, hk, -⟩ := J.ext.s2root q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
        · obtain ⟨pt, hk, -⟩ := J.ext.s2pt q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e }
  have hsl : ∀ y, IsSlotA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => hcap y (Or.inl hy)
  refine ⟨J', ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun p x e => V.back p x (HS.back e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)),
      fun t ht => ?_, fun y hy p e => V.cap y hy p (by rw [← hsl y hy]; exact e)⟩
    · obtain ⟨x, e, h2⟩ := V.obj v hv
      rw [(H.vcW v hv).1, (H.vcW v hv).2]
      exact ⟨x, HS.keep e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2⟩
    · obtain ⟨x, e, h1, h2⟩ := V.tcb t ht
      obtain ⟨x', e', hx⟩ := HS.tcb e
      rw [(H.tcbW t ht).1, (H.tcbW t ht).2]
      exact ⟨x', e', by rw [hx.2.1]; exact h1, by rw [hx.2.2]; exact h2⟩
  · refine ⟨fun r hr => ?_, fun p es e => X.back p es (HS.back e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)),
      fun y hy p l mp asid va e => X.cap y hy p l mp asid va (by rw [← hsl y hy]; exact e)⟩
    obtain ⟨es, e⟩ := X.obj r hr
    exact ⟨es, HS.keep e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)⟩
  · refine ⟨fun r hr => ?_, fun p l1 e => Y.back p l1 (HS.back e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)),
      fun y hy p mp asid e => Y.cap y hy p mp asid (by rw [← hsl y hy]; exact e)⟩
    obtain ⟨l1, e⟩ := Y.obj r hr
    exact ⟨l1, HS.keep e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)⟩

end

end

end Fl4ProofsA64.P3.Sched
