/-
# P2 (sync, gen 3): **the slot edit forms** — what a slot's run does to the capability slots, stated against any
memory carrying P1's MDB field (DESIGN §9 item 4, Half 1 (c))

The slot lemmas of `P2/MdbKeepA.lean` (and `MdbKeepPmA` / `MdbKeepDelA`) keep P1's `MdbS` from a `Pre` state to the
end of a run. The wiring (`P2/MdbWireA.lean`) cannot use them as they stand: at a physical start other cores may be
half-way through their own edits of their own locked slots, so `MdbS` need not hold at the start state. What does
hold is `MdbS` of the **history** `H` (the memory of the serial run of the completed entries, `SerialR.InvR`), on
its slot words. This module restates, per slot, what the run does to the slot words in a form that applies to any
memory carrying `MdbS` and agreeing with the start on the words the run edits:

* **`MdbSH st K H`**: some state of the store `st` has `H`'s slot words (`SlotWd`, aligned) and P1's `MdbS` at the
  layout's slot set.
* **`KeptD K P`**: the decline words `DS` of `P` are no slot words (each slot's no-slot fact for its declined runs,
  exported).
* **`SlotEdX st0 K P G`** (the edit form): for `Pre` states `σ` (the start) and `σ'` (`σ` up to user words), both in
  `G`, and an accepted run `F σ' = ok r`, there is a set `D` of **edited words**, each held by the path at `σ`
  (`HeldBy`), such that every other slot word is kept by the run, and every state `v` of `st0` with `MdbS` that agrees
  with `σ'` on `D` has a successor `v'` with `MdbS`, `r`'s values on `D` and `v`'s elsewhere.
* **`SlotWireP st0 Q K P`**: `SlotEdX` from the entry states with the epoch data (`GateEpPA Q K`), and `KeptD`.

Frame slots (the nine that write no capability slot): **`slotEdX_of_kept`** (`D = ∅`, from `KeptPG`). Per slot of
`fl4LocPB`: `*SlotP_kept` (`KeptP` / `KeptPE`, the term inside the existing `*SlotP_mdb`) and `*SlotP_ds` (`KeptD`:
the declined-run halves of `vm_kept`, `rr_kept`, … exported); `P2/MdbWireA.lean`'s `fl4LocPB_wireFam` assembles
them. Generic: `SlotCPG.keptD`, `SlotVqP.keptD`. `EpochA.slotNU`: slot words are no user words (`vxLay_Ub`).

No premise: no [J], [P] or [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.MdbKeepDelA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.OwnMap (KLayout region fld own InW RegionOK)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP UserOKP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA SlotCPG GateEpPA)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

noncomputable section
open Classical

/-! ## The history's MDB field and the edit form -/

section gen
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64}
  {User : U64 → Prop}

/-- **P1's `MdbS` of a word memory** (module docstring): a state of `st0` with `H`'s aligned slot-region words has
`MdbS` at the layout's slot set. -/
def MdbSH {S0 : Type} (st0 : machine.Store S0) [L0 : LawfulStore st0] (K : KLayout) (H : U64 → U64) : Prop :=
  ∃ v : S0, (∀ b, Aligned b → SlotWd K b → L0.mem v b = H b) ∧ W7.R.ST.MdbS st0 K.slots v

/-- **The decline words of `P` are no slot words.** -/
def KeptD (K : KLayout) (P : E2E.LocalPath own cls ko User) : Prop :=
  ∀ s x, P.Pre s → P.DS s x → ¬ SlotWd K x

/-- **The edit form of a path** (module docstring). -/
def SlotEdX {S0 : Type} (st0 : machine.Store S0) [L0 : LawfulStore st0] (K : KLayout)
    (P : E2E.LocalPath own cls ko User) (G : P.S → Prop) : Prop :=
  ∀ (σ σ' : P.S) (a : P.A) (r : P.X × P.S × P.A), P.Pre σ → G σ → P.Pre σ' → G σ' →
    (∀ x, Aligned x → ¬ User x → P.L.mem σ' x = P.L.mem σ x) → P.F P.ar P.st σ' a = ok r → P.Acc r.1 →
    ∃ D : U64 → Prop, (∀ b, D b → HeldBy (P.L.cpu σ) (P.Locks σ) (own (P.L.mem σ) b)) ∧
      (∀ b, Aligned b → SlotWd K b → ¬ D b → P.L.mem r.2.1 b = P.L.mem σ' b) ∧
      ∀ v : S0, W7.R.ST.MdbS st0 K.slots v →
        (∀ b, Aligned b → SlotWd K b → D b → L0.mem v b = P.L.mem σ' b) →
        ∃ v' : S0, W7.R.ST.MdbS st0 K.slots v' ∧ ∀ b, Aligned b → SlotWd K b →
          (D b → L0.mem v' b = P.L.mem r.2.1 b) ∧ (¬ D b → L0.mem v' b = L0.mem v b)

/-- **What the wiring asks of a path** at a rule-9 layout `K` under the epoch predicate `Q`: its edit form from the
entry states with the epoch data, and its decline words off the slots. -/
structure SlotWireP {S0 : Type} (st0 : machine.Store S0) [L0 : LawfulStore st0]
    (Q : KLayoutP → (U64 → U64) → Prop) (K : KLayoutP) (P : E2E.LocalPath own cls ko User) : Prop where
  ed : SlotEdX st0 K.toKLayout P fun s => @GateEpPA P.S P.st P.L Q K s
  ds : KeptD K.toKLayout P

/-- **A path keeping every slot word is in edit form** with no edited word. -/
theorem slotEdX_of_kept {S0 : Type} (st0 : machine.Store S0) [L0 : LawfulStore st0] {K : KLayout}
    {P : E2E.LocalPath own cls ko User} {G : P.S → Prop} (h : KeptPG K P G) : SlotEdX st0 K P G :=
  fun _ σ' a r _ _ hp' g' _ hr _ =>
    ⟨fun _ => False, fun _ h => h.elim, fun b hb hs _ => h σ' a r hp' g' hr b hb hs,
      fun v hM _ => ⟨v, hM, fun _ _ _ => ⟨fun h => h.elim, fun _ => rfl⟩⟩⟩

theorem KeptP.toG {K : KLayout} {P : E2E.LocalPath own cls ko User} (h : KeptP K P) (G : P.S → Prop) :
    KeptPG K P G :=
  fun s a r hp _ hr => h s a r hp hr

/-- **A frame path for the wiring**: kept slot words from the entry states with the epoch data, declines off the
slots. -/
theorem SlotWireP.ofKept {S0 : Type} (st0 : machine.Store S0) [L0 : LawfulStore st0]
    {Q : KLayoutP → (U64 → U64) → Prop} {K : KLayoutP} {P : E2E.LocalPath own cls ko User}
    (h : KeptPE Q K P) (hd : KeptD K.toKLayout P) : SlotWireP st0 Q K P :=
  ⟨slotEdX_of_kept st0 h, hd⟩

end gen

/-- **A lifted route-C slot's declines are off the slots** where its path's are. -/
theorem SlotCPG.keptD {ι : Type} (D : DfltA) (Y : SlotCPG ι) {i : ι} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K}
    (hX : ∀ h : Y.X.Prem i K.toKLayoutV m, KeptD K.toKLayout (Y.X.path i K.toKLayoutV m hK.v h)) :
    KeptD K.toKLayout (Y.lift D i K m hK) := by
  by_cases h : Y.X.Prem i K.toKLayoutV m
  · rw [SlotCPG.lift_pos D Y h]
    intro s x hp hx
    exact hX h s x hp.1 hx
  · unfold SlotCPG.lift
    rw [dif_neg h]
    intro s x hp
    exact hp.elim

/-- **A lifted `vq` slot's declines are off the slots** where its path's are. -/
theorem SlotVqP.keptD {ν : Type} (D : DfltA) (Y : SlotVqP ν) {j : ν} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K}
    (hX : ∀ h : Y.Prem j K.toKLayoutV m, KeptD K.toKLayout (Y.path j K m hK h)) :
    KeptD K.toKLayout (Y.lift D j K m hK) := by
  unfold SlotVqP.lift
  by_cases h : Y.Prem j K.toKLayoutV m
  · rw [dif_pos h]
    intro s x hp hx
    exact hX h s x hp.1 hx
  · rw [dif_neg h]
    intro s x hp
    exact hp.elim

/-! ## Slot words at an epoch layout -/

section ep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A slot word is no user word** at an epoch layout (the epoch's `VxLay` at its user set, `vxLay_Ub`: user
words have region `.none`). -/
theorem EpochA.slotNU {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) {b : U64} (hb : SlotWd K.toKLayout b) :
    b ∉ K.toKLayout.user := by
  obtain ⟨σ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, rfl, E, P, W, hcs, hn, -, -⟩ := h
  have V := (S1b.vxLay_Ub E P W hcs hn m).base
  obtain ⟨q, hq⟩ := hb
  intro hu
  have e := (V.user b hu).1
  rw [hq] at e
  cases e

theorem EpochAP.slotNU {K : KLayoutP} {e : U64 → U64} (h : EpochAP st K e) {b : U64} (hb : SlotWd K.toKLayout b) :
    b ∉ K.user :=
  EpochA.slotNU h.1 hb

end ep

/-! ## The nine frame slots of `fl4LocPB` -/

section slots
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- The VM-fault slot keeps the slot words (`vm_kept`). -/
theorem vmFSlotP_kept (i : VmFArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inl i) K m hK) :=
  SlotCPG.kept _ _ fun h =>
    have h' := h.toA hA hm
    vm_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) h'.base.lay hm h'.base.mA h'.base.uf

/-- The VM-fault slot's declines (the node's two timestamp words, owned by the core) are off the slots. -/
theorem vmFSlotP_ds (i : VmFArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inl i) K m hK) :=
  SlotCPG.keptD _ _ fun _ s x hp hx => by
    have P : VmPre st ar K.toKLayout i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks s := hp
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact not_slot_of_core (P.own_node _ (by simp [layout.node.CUR_TIME]) (L.mem s))
    · exact not_slot_of_core (P.own_node _ (by simp [layout.node.CONSUMED]) (L.mem s))

/-- The VM ReplyRecv slot keeps the slot words (`rr_kept`). -/
theorem rrSlotP_kept (i : RrArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inr (.inl i)) K m hK) :=
  SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    rr_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.hmA h'.huf

/-- The VM ReplyRecv slot's declines (`FAULT_IP`, the node's timestamps: `VmWd` words) are off the slots. -/
theorem rrSlotP_ds (i : RrArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inl i)) K m hK) :=
  SlotCPG.keptD _ _ fun _ s x hp hx => by
    have hE : VmRRPre st ar K.toKLayout i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep s := hp
    have P := hE.1.base
    rcases (hx : RrDS (st := st) s x) with rfl | rfl | rfl
    · exact not_slot_of_vmWd (P.wdReg P.cT (by simp [layout.reg.FAULT_IP]))
    · exact not_slot_of_vmWd (P.wdNode (by simp [layout.node.CUR_TIME]))
    · exact not_slot_of_vmWd (P.wdNode (by simp [layout.node.CONSUMED]))

/-- The `TCB_SetTimer` slot keeps the slot words (`st_kept`). -/
theorem stSlotP_kept (i : StArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inl i))) K m hK) :=
  SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    st_kept i.n hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.base.eu h'.base.lk h'.base.nu

/-- The `TCB_SetTimer` slot's declines (`StDec`, owned by the core) are off the slots. -/
theorem stSlotP_ds (i : StArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inl i))) K m hK) :=
  SlotCPG.keptD _ _ fun _ s x hp hx => by
    have hE : StEntK K.toKLayout st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target m s := hp
    exact not_slot_of_core (hE.ent.dec hx).2.1

/-- The timer-interrupt slot keeps the slot words (`irq_kept`). -/
theorem irqSlotP_kept (i : IrqArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inl i)))) K m hK) :=
  SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    irq_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.eu h'.lk h'.pl h'.ol h'.ub h'.sl h'.vc.rve hS

/-- The timer-interrupt slot's declines (`IrqDec`, owned by the core) are off the slots. -/
theorem irqSlotP_ds (i : IrqArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inl i)))) K m hK) :=
  SlotCPG.keptD _ _ fun _ s x hp hx => by
    have hE : IrqEntM K.toKLayout st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s := hp
    exact not_slot_of_core (hE.ent.dec hx).2.1

/-- The syscall_local slot keeps the slot words (`sl_kept`). -/
theorem slSlotP_kept (i : SlArgA S A) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inl i))))) K m hK) :=
  SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    sl_kept ar h'.hSt hA (vmapV.base _ hK.v) h'.hX (vmapV.user _ hK.v) hm h'.hSe h'.hUu i.a0 (fun _ e => e.1)
      (fun _ e => e.2.1) (fun _ e => e.2.2.1) (fun _ e => e.2.2.2) h'.huf h'.vc.nuk hS

/-- The syscall_local slot's declines (the prefix words, by region) are off the slots. -/
theorem slSlotP_ds (i : SlArgA S A) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inl i))))) K m hK) :=
  SlotCPG.keptD _ _ fun _ s x hp hx => by
    have hE : SlEntA st ar i K.toKLayout m s := hp
    rcases hE.2.1.dsR x hx with ⟨c, e⟩ | e
    · exact nsl_of_region e (fun _ e => by cases e)
    · exact nsl_of_region e (fun _ e => by cases e)

/-- The NBWait slot keeps the slot words (`nbw_kept`). -/
theorem nbwSlotP_kept (i : NbwArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inl i)))))) K m hK) :=
  SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    nbw_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) h'.hLA i.number hm (fun _ e => e) h'.hmA h'.huf

/-- The NBWait slot's declines (`FAULT_IP`, the node's timestamps, by region) are off the slots. -/
theorem nbwSlotP_ds (i : NbwArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inl i)))))) K m hK) :=
  SlotCPG.keptD _ _ fun _ s x hp hx => by
    have E : NbwPre st K.toKLayout i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n s := hp
    have B := AvoidWA.ioBase E.io
    rcases (hx : IoDS (st := st) s x) with rfl | rfl | rfl
    · have hf : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
      obtain ⟨k, hk, e⟩ := regA_eq (B.tp _ E.io.cT) hf
      rw [e]
      exact nsl_of_region (AvoidWA.rb_reg B (off := k) E.io.cT (by omega) (by omega)) (fun _ e => by cases e)
    · exact nsl_of_region (E.io.lay.node _ _ (B.inNode _ (by simp [layout.node.CUR_TIME]))) (fun _ e => by cases e)
    · exact nsl_of_region (E.io.lay.node _ _ (B.inNode _ (by simp [layout.node.CONSUMED]))) (fun _ e => by cases e)

/-- The `ARMVCPURun` exit slot keeps the slot words from its entry states with the epoch data (`vx_kept`). -/
theorem vxSlotP_kept (j : VxArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    KeptPE (EpochAP st) K (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) K m hK) :=
  SlotVqP.keptE (Y := vqSlotP st ar hA hm) (j := .inl j) _ _ fun h => vx_kept st ar hA hm hK hS h

/-- The `ARMVCPURun` exit slot's declines (the node's timestamps, by region) are off the slots. -/
theorem vxSlotP_ds (j : VxArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) K m hK) :=
  SlotVqP.keptD (Y := vqSlotP st ar hA hm) (j := .inl j) _ fun _ s x hp hx => by
    have P : VxPreR st K.toKLayoutV j.T j.Cs j.Ω j.H j.Sg j.Rp j.Scs j.Nt j.Z j.Ac j.Locks j.vc s := hp.1.toVxPreR
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact nsl_of_region (P.toVBase.nodeReg _ (by simp [layout.node.CUR_TIME])) (fun _ e => by cases e)
    · exact nsl_of_region (P.toVBase.nodeReg _ (by simp [layout.node.CONSUMED])) (fun _ e => by cases e)

/-- The VM-timer slot keeps the slot words (`vtP_kept`). -/
theorem vtSlotP_kept (j : VtArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptP K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) K m hK) :=
  SlotVqP.kept (Y := vqSlotP st ar hA hm) (j := .inr (.inl j)) _ fun h => vtP_kept st ar hA hm hK.1 hK.2.base h

/-- The VM-timer slot's declines (the node's timestamps, by region) are off the slots. -/
theorem vtSlotP_ds (j : VtArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) K m hK) :=
  SlotVqP.keptD (Y := vqSlotP st ar hA hm) (j := .inr (.inl j)) _ fun h s x hp hx => by
    obtain ⟨h1, h2, h3⟩ := hp
    have E := h1.toAP (fun _ _ h => h.1) hK.1 h.lv h2 h3
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact nsl_of_region (E.toVBase.nodeReg _ (by simp [layout.node.CUR_TIME])) (fun _ e => by cases e)
    · exact nsl_of_region (E.toVBase.nodeReg _ (by simp [layout.node.CONSUMED])) (fun _ e => by cases e)

/-- The `arm_vm_entry_ready` slot writes nothing (`vre_kept`). -/
theorem vreSlotP_kept (j : VreArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptP K.toKLayout
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) K m hK) :=
  SlotVqP.kept (Y := vqSlotP st ar hA hm) (j := .inr (.inr j)) _ fun h => vre_kept ar hm hK.1.base hK.2.base h

/-- The `arm_vm_entry_ready` slot declines writing nothing. -/
theorem vreSlotP_ds (j : VreArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    KeptD K.toKLayout
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) K m hK) :=
  SlotVqP.keptD (Y := vqSlotP st ar hA hm) (j := .inr (.inr j)) _ fun _ _ _ _ hx => False.elim hx

end slots

end

end Fl4ProofsA64.P2.E2EVA
