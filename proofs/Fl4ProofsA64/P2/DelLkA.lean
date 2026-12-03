/-
# P2 (sync, gen 5): **the Delete-with-PTE start at the locked slots**, discharged from the replay history (DESIGN §9
item 4, Half 1)

`delSlotP_startAt` (`P2/E2EPStartA.lean`) takes P1's `MdbLk` / `NullLk` at **every** slot of the layout at the start
state σ ([J] start facts), from which the entry's `CdtAt` (`PrePA`'s CDT conjunct) follows. At a physical start
another core may be half-way through `cdt.empty_slot` or a PageMap on its own locked slots, so nothing gives them at
σ. What the path needs is less: `delEntP_of` reads `CdtAt` at the Delete target only, which the plan locks. This
module states the Delete-with-PTE slot at the parallel start fact `PrePAL` (`CdtAtL`: `CdtAt` at the slots the path
holds, `P2/InvDelPteAccPA.lean`; the path `inv_localPathPAL`, `P2/InvDelPteLPA.lean`; both new parallel records,
`PrePA` and `inv_localPathPA` unchanged) and discharges `CdtAtL` from the replay history:

* **`delSlotPL`**: the slot (`DelPremP` unchanged), with `inv_localPathPAL` and `del_hufPAL`.
* **`delSlotPL_startAt`**: a start asserts `InvJA`, `InvQFP`, [P] `CurUnbound`, the [J] `bufU` and **`CdtAtL` at its
  own locks** (in place of `MdbLk` / `NullLk` at every slot).
* **`cdtAtL_of_hist`**: `CdtAtL` at σ from `MdbSH` of a word memory `H` (P1's `MdbS` at some state with `H`'s slot
  words, `cdtAt_of_mdb` there) and σ = `H` on the locked slots' `PREV` / `NEXT` words.
* **`ownP_slotLk`**: a slot's link words (offsets 16..31) are its lock's under `ownP` (rule 2).
* **`WireI.cdtAtL`**: at a step where core `c` starts a body (`.start k`), the wiring invariant (`P2/MdbWireA.lean`)
  gives `CdtAtL` at every state σ agreeing with the memory on the aligned kernel words, at `c`'s locks: the locked
  link words are `c`'s, so the history agrees with the memory there (`InvH.agree`: no other core wrote them; `c`
  has written nothing yet, its glue has no record).
* **`serializable_cdtL_of`**: the same along an execution of any wiring family (`wire_exec`).
* **`fl4LocPBL`**: `fl4LocPB` with `delSlotPL` in the Delete-with-PTE place; **`delSlotPL_wire`** (its edit form,
  `del_editL`), **`fl4LocPBL_wire`**, **`serializable_fl4_localVPL`** (`serializable_e2ePA`),
  **`serializable_fl4_localVPL_mdb`** (`serializable_mdb_of`), and **`delSlotPL_startExec`**: in an execution of
  `fl4LocPBL`, the Delete start's `CdtAtL` is the execution's, so the glue's `StartAtEP` of the slot needs only the
  leaf's own start facts (`InvJA`, `InvQFP`, [P] `CurUnbound`, [J] `bufU`; `bufU` from `BufSH` by `bufU_start`).

Hypothesis `hSer` of the top theorem (as `serializable_fl4_localVP_mdb`); otherwise no premise: no [J], [P] or [W]
beyond `delSlotPL_startAt`'s start facts, which are `delSlotP_startAt`'s with `MdbLk` / `NullLk` replaced by
`CdtAtL`. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.BufWireA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.OwnMap (KLayout region own InW slotOwner)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP ownP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA MapsPA GateEpPA Fl4StepPA ExecPA StartAtEP exec_safeRunPA)
open Fl4ProofsA64.P2.E2EP Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.S1b (KernDetA LkKernelReadsA)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv Perm Held held_disj)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section
open Classical

/-! ## The slot and its start -/

section slots
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The Delete-with-PTE slot at `PrePAL`** (`inv_localPathPAL`; `huf` by `del_hufPAL`), completed by the empty
path where its record fails. -/
def delSlotPL : PathsPA (InvArgP S) := fun i K m hK =>
  if h : DelPremP st i K m then inv_localPathPAL ar hA (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Ac := i.Ac)
    (Locks := i.Locks) i.number i.p hm K m hK.1 hK.2 (del_hufPAL h.ul h.cs (kd_of_kernelReadsU h.ul h.rd))
  else LocalPath.void (fl4DfltA st ar hm) (OwnMap.ko_aligned hK.1.base.base hK.2.base.base m)

variable {st ar hA hm} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} {c : U64} {hs : U64 → Prop} {μ : U64 → U64}

/-- **Starting the Delete-with-PTE slot at `PrePAL`** (module docstring): as `delSlotP_startAt`, with `CdtAt` asked
at the start's own locks (`CdtAtL`) in place of P1's `MdbLk` / `NullLk` at every slot. Start facts: `InvJA`,
`InvQFP`, [P] `CurUnbound`, [J] `bufU`, `CdtAtL`. -/
theorem delSlotPL_startAt {i : InvArgP S} (h : DelPremP st i K m) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout m σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hcd : CdtAtL st K.toKLayout (i.Locks σ) σ)
    (hB : BufU st K.toKLayout.heap.tcbs K.toKLayout.user σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K m hK) c hs μ q := by
  have e : delSlotPL st ar hA hm i K m hK = inv_localPathPAL ar hA (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Ac := i.Ac)
      (Locks := i.Locks) i.number i.p hm K m hK.1 hK.2 (del_hufPAL h.ul h.cs (kd_of_kernelReadsU h.ul h.rd)) :=
    dif_pos h
  rw [e]
  exact ⟨_, σ, a, fun G => prePAL_of_gateEpPA G hJ hQ hub hcd
    (invBufJ8_of_bufU h.ul hQ.1.1.1.kb.symm hQ.1.1.1.cT hB), hc, hl, hμ, rfl⟩

end slots

/-! ## `CdtAtL` from the history -/

section hist
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A slot's link words are its lock's** under `ownP` (rule 2: offsets 16..31). -/
theorem ownP_slotLk {K : KLayoutP} (hK : RegionOKP K) (V : VmLayA K.toKLayout) {q o : U64} (hq : q ∈ K.slots)
    (h16 : 16 ≤ o.val) (ho : o.val < 32) (m : U64 → U64) : ownP K m (wa q o) = .lock q := by
  have hv := slot_word_val (V.slotf q hq) ho
  rw [ownP_of_slot hK (V.slotw q hq _ ⟨by omega, by omega⟩)]
  unfold slotOwner
  rw [if_pos (by omega)]

/-- **`CdtAtL` from the history** (module docstring): `MdbSH` of `H`, and σ = `H` on the link words of the locked
slots. -/
theorem cdtAtL_of_hist {K : KLayout} (V : VmLayA K) {H : U64 → U64} (hM : MdbSH st K H) {Lk : U64 → Prop} {σ : S}
    (hag : ∀ sl ∈ K.slots, Lk sl → L.mem σ (wa sl 16#u64) = H (wa sl 16#u64) ∧
      L.mem σ (wa sl 24#u64) = H (wa sl 24#u64)) :
    CdtAtL st K Lk σ := by
  obtain ⟨v, hv, G, hMl, -, -, hN, -⟩ := hM
  have hC := cdtAt_of_mdb hMl hN
  intro sl hsl hl
  have hf := V.slotf sl hsl
  have h8 := V.slot8 sl hsl
  have wd : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → Aligned (wa sl o) ∧ SlotWd K (wa sl o) := fun o ho h8o => by
    have e := slot_word_val hf ho
    exact ⟨by unfold Aligned; omega, ⟨sl, V.slotw sl hsl _ ⟨by omega, by omega⟩⟩⟩
  obtain ⟨a1, a2⟩ := hag sl hsl hl
  have w16 := wd 16#u64 (by simp) (by simp)
  have w24 := wd 24#u64 (by simp) (by simp)
  have eP : L.mem σ (wa sl layout.cte.PREV) = L.mem v (wa sl layout.cte.PREV) := by
    rw [cte_prev, a1, hv _ w16.1 w16.2]
  have eN : obj.Slot.next st sl σ = obj.Slot.next st sl v := by
    rw [W7.R.ST.next_eq, W7.R.ST.next_eq]
    unfold W7.R.ST.NxA
    rw [a2, hv _ w24.1 w24.2]
  rw [eP, eN]
  exact hC sl hsl

end hist

/-! ## At a start of the wiring -/

section wire
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}

/-- **`CdtAtL` at a start, from the wiring invariant** (module docstring). -/
theorem WireI.cdtAtL {m0 : U64 → U64} {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {H : U64 → U64}
    {R : U64 → Option (Fl4Proofs.P2.Serial.RecD U64 U64 U64 U64)} (hW : WireI st Q LP m0 s K H R)
    (hK : RegionOKP K) (V : VmLayA K.toKLayout) (hM : MapsPA K s) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc : s.ph c = .loc p0 (.start k) W) {σ : S} (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    CdtAtL st K.toKLayout (fun l => s.lk l = some c) σ := by
  have IH := hW.inv.inv
  have hRc : R c = none := by
    cases hR : R c with
    | none => rfl
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hR
      rw [hc] at hph; cases hph
      exact False.elim (hr.once e.ρ hr.adm fun _ _ => rfl)
  have hw0 := (hW.glue c _ _ _ hc hRc).2
  have hag : ∀ x, Perm s c x → s.mem x = H x := fun x hx => IH.agree x fun d q0 q U hd hxU => by
    by_cases hdc : d = c
    · subst hdc; rw [hc] at hd; cases hd; rw [hw0] at hxU; exact hxU
    · exact held_disj hdc ((IH.loc d q0 q U hd).held x hxU) hx
  have one : ∀ sl ∈ K.slots, s.lk sl = some c → ∀ o : U64, 16 ≤ o.val → o.val < 32 → o.val % 8 = 0 →
      L.mem σ (wa sl o) = H (wa sl o) := fun sl hsl hl o h16 ho h8o => by
    have e := slot_word_val (V.slotf sl hsl) ho
    have hr := V.slotw sl hsl (wa sl o) ⟨by omega, by omega⟩
    have hnu : wa sl o ∉ K.user := fun hu => by
      have e' := (V.user _ hu).1
      rw [hr] at e'
      cases e'
    have hal : Aligned (wa sl o) := by have := V.slot8 sl hsl; unfold Aligned; omega
    rw [hμ _ hal hnu]
    refine hag _ (Or.inl ?_)
    rw [hM.own, ownP_slotLk hK V hsl h16 ho]
    exact hl
  exact cdtAtL_of_hist V hW.mdb fun sl hsl hl =>
    ⟨one sl hsl hl 16#u64 (by simp) (by simp) (by simp), one sl hsl hl 24#u64 (by simp) (by simp) (by simp)⟩

end wire

/-! ## `fl4LocPBL`: `fl4LocPB` with the Delete-with-PTE slot at `PrePAL` -/

section gen
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}

/-- **`CdtAtL` at every start of an execution** of a wiring family (`wire_exec`, `WireI.cdtAtL`): where core `c`
starts a body at `s`, every state agreeing with `s`'s memory on the aligned kernel words has `CdtAt` at `c`'s locked
slots. -/
theorem serializable_cdtL_of (hF : WireFam st Q LP) (hV : ∀ K e, Q K e → VmLayA K.toKLayout)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0)
    (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem) (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}, ExecPA Q LP s0 K0 s K → Step s c s' →
      Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA Q LP s0 K0 s K) {c : U64} {p0 k : E2E.SP} {W : Set U64} (hc : s.ph c = .loc p0 (.start k) W)
    {σ : S} (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    CdtAtL st K.toKLayout (fun l => s.lk l = some c) σ := by
  obtain ⟨H, R, hW⟩ := wire_exec hF h0 hA0 hK0 hM0 hQ0 hMd0 hSer h
  obtain ⟨-, hK, hM, e, he, -⟩ := exec_safeRunPA h0 hA0 hK0 hM0 hQ0 h
  exact hW.cdtAtL hK.1 (hV K e he) hM hc hμ

end gen

section fl4
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The Delete-with-PTE slot at `PrePAL` for the wiring** (`del_editL`; declines write the `IoDS` words). -/
theorem delSlotPL_wire (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    SlotWireP st (EpochAP st) K (delSlotPL st ar hA hm i K m hK) := by
  unfold delSlotPL
  by_cases h : DelPremP st i K m
  · rw [dif_pos h]
    refine ⟨fun σ σ' a r hp _ hp' g' hag hr hac => ?_, fun s x hp hx => ?_⟩
    · obtain ⟨e0, he, -⟩ := g'
      obtain ⟨b, s', a'⟩ := r
      change b = true at hac
      subst hac
      change PrePAL st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ at hp
      change PrePAL st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ' at hp'
      change syscall.handle_invocation_local st ar σ' a i.number i.p = ok (true, s', a') at hr
      exact del_editL hA hK he hp hp' hag hr
    · have hp' : PrePAL st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m s := hp
      have N := io_narNS hp'.2.1.1.1.1
      rcases hx with rfl | rfl | rfl
      · exact (N.reg hp'.2.1.1.1.1.tA (by simp [layout.reg.FAULT_IP])).2
      · exact (N.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2
      · exact (N.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2
  · rw [dif_neg h]
    exact ⟨fun _ _ _ _ hp => hp.elim, fun _ _ hp => hp.elim⟩

/-- **`fl4LocPB` with the Delete-with-PTE slot at `PrePAL`** (`delSlotPL`; the other ten slots are `fl4LocPB`'s). -/
def fl4LocPBL : PathsPA (LocIdxP S A) := fun i =>
  match i with
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))))) => delSlotPL st ar hA hm i
  | i => fl4LocPB st ar hA hm i

/-- **`fl4LocPBL` is a wiring family** (the ten other slots by `fl4LocPB_wire`, the Delete slot by `delSlotPL_wire`). -/
theorem fl4LocPBL_wire : WireFam st (EpochAP st) (fl4LocPBL st ar hA hm) := by
  have F := (fl4LocPB_wire st ar hA hm).2
  refine ⟨fun K e he b hb => he.slotNU hb, fun i K m hK hep => ?_⟩
  rcases i with i | i | i | i | i | i | j | j | j | i | i
  · exact F (.inl i) K m hK hep
  · exact F (.inr (.inl i)) K m hK hep
  · exact F (.inr (.inr (.inl i))) K m hK hep
  · exact F (.inr (.inr (.inr (.inl i)))) K m hK hep
  · exact F (.inr (.inr (.inr (.inr (.inl i))))) K m hK hep
  · exact F (.inr (.inr (.inr (.inr (.inr (.inl i)))))) K m hK hep
  · exact F (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) K m hK hep
  · exact F (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) K m hK hep
  · exact F (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) K m hK hep
  · exact F (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) K m hK hep
  · exact delSlotPL_wire st ar hA hm i K m hK

/-- **FL4 (AArch64) end to end with the Delete-with-PTE slot at `PrePAL`** (`serializable_e2ePA`): as
`serializable_fl4_localVP`, for `fl4LocPBL`. -/
theorem serializable_fl4_localVPL {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (h : ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) (hq : Fl4Proofs.P2.Serial.NoLoc s) :
    Fl4Proofs.P2.Serial.RunAll s.log s0.mem s.mem :=
  Fl4ProofsA64.P2.E2EPA.serializable_e2ePA _ h0 hA0 hB0.rok hM0 hB0 h hq

/-- **`MdbS` of the history along an execution of `fl4LocPBL`** (`serializable_mdb_of` at `fl4LocPBL_wire`; `hSer`
as `serializable_fl4_localVP_mdb`). -/
theorem serializable_fl4_localVPL_mdb {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) :
    ∃ H R, Fl4Proofs.P2.Serial.InvR s0.mem s H R ∧ MdbSH st K.toKLayout H ∧
      (Fl4Proofs.P2.Serial.NoLoc s → H = s.mem) :=
  serializable_mdb_of (fl4LocPBL_wire st ar hA hm) h0 hA0 hB0.rok hM0 hB0 hMd0 hSer h

/-- **The Delete-with-PTE start of `fl4LocPBL` inside an execution** (module docstring): where core `c` starts a
body at `s` (layout `K`), a state σ of the leaf with `s`'s memory on the aligned kernel words and `c`'s locks gives the
glue's `StartAtEP` from the leaf's own start facts (`InvJA`, `InvQFP`, [P] `CurUnbound`, [J] `bufU`): its `CdtAtL` is
the execution's (`serializable_cdtL_of`). `hSer` as `serializable_fl4_localVPL_mdb`. -/
theorem delSlotPL_startExec {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc0 : s.ph c = .loc p0 (.start k) W) (hK : ROKP K) {i : InvArgP S} (hD : DelPremP st i K s.mem) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout s.mem σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hB : BufU st K.toKLayout.heap.tcbs K.toKLayout.user σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = fun l => s.lk l = some c)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPBL st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K s.mem hK)
      c (fun l => s.lk l = some c) s.mem q := by
  have hcd := serializable_cdtL_of (fl4LocPBL_wire st ar hA hm) (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0
    hMd0 hSer h hc0 hμ
  show ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K s.mem hK) c (fun l => s.lk l = some c) s.mem q
  exact delSlotPL_startAt hD σ a hJ hQ hub (by rw [hl]; exact hcd) hB hc hl hμ

end fl4

end

end Fl4ProofsA64.P2.E2EVA
