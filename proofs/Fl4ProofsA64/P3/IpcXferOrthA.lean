/-
P3 (aarch64, Stage-3 `hcaps`, option (D), contract §11/§12): **the extra-cap transfer delta is orthogonal to the
IPC relations**.

`transfer_caps` writes two things: the unwrapped badges into the receive buffer (`XcOrthA.store`) and, in
`cap_insert`, cap and MDB words with a slot-only spec step (`XcOrthA.insert`). This file proves that the endpoint
relation and the scheduler relation are kept by both:

* **`SpecSlotA.sstepA`** / **`SpecSlotA.kviewA`**: a slot-only spec step is an `SStepA` step that blocks no thread,
  and (with the machine state kept) a `KView` step;
* **`EpStateRel.storeBufA`**: a paired store into a tracked buffer word keeps the endpoint relation;
* **`XcPostIpcA`** and **`xcOrth_ipcA`**: `EpStateRel`, `IpcSchedRelA` and every TCB's non-cap fields are kept by
  the transfer loop, as an `XcOrthA`.

Case hypotheses (placement facts of the join, no named premise): `hE` / `hRd`, the cap and MDB words of the slots
are outside the endpoint relation's footprint and the scheduler relation's reads; `hb`, the receive buffer is
tracked. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.IpcExtraCapTransferDischA
import Fl4ProofsA64.P3.ReplyLiveJointA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A slot-only spec step is an `SStepA` step that blocks no thread. -/
theorem SpecSlotA.sstepA {σ σ' : State Unit} (h : SpecSlotA σ σ') : SStepA σ σ' ∧ NoBlockESc σ σ' := by
  have tk : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ tcbNcA y = tcbNcA x := by
    intro p x hx
    rcases h.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨z, z', e1, e2, e3⟩
    · exact ⟨x, e.trans hx, rfl⟩
    · rw [hx] at e1; cases e1
    · rw [hx] at e1; cases e1; exact ⟨z', e2, e3⟩
  have back : ∀ p o, σ'.kheap p = some o → (∀ r cs, o ≠ .cnode r cs) → (∀ x, o ≠ .tcb x) → σ.kheap p = some o := by
    intro p o ho hc ht
    rcases h.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨z, z', -, e2, -⟩
    · exact e.symm.trans ho
    · rw [ho] at e2; exact absurd (Option.some.inj e2) (hc _ _)
    · rw [ho] at e2; exact absurd (Option.some.inj e2) (ht _)
  refine ⟨⟨⟨h.cur, h.csc, h.idle, h.time, h.cons, h.repr, h.dom, h.domT⟩, h.act, h.rq, h.rls,
    fun p x n hx => (h.keep hx (fun _ _ e => by cases e) (fun _ e => by cases e)).trans hx.symm,
    fun p x hx => ?_,
    fun p x n hx => (back p _ hx (fun _ _ e => by cases e) (fun _ e => by cases e)).trans hx.symm,
    fun p y hy => ?_,
    fun p y hy => ⟨y, back p _ hy (fun _ _ e => by cases e) (fun _ e => by cases e), rfl⟩⟩, ?_⟩
  · obtain ⟨y, hy, e⟩ := tk p x hx
    obtain ⟨-, h2, h3, h4, -, -⟩ := tcbNcA_eq e
    exact ⟨y, hy, h2, h3, h4⟩
  · rcases h.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨z, z', e1, -, -⟩
    · exact ⟨y, e.symm.trans hy⟩
    · rw [hy] at e2; cases e2
    · exact ⟨z, e1⟩
  · intro p x y hx hy
    obtain ⟨y', hy', e⟩ := tk p x hx
    rw [hy] at hy'
    cases hy'
    have hs := (tcbNcA_eq e).1
    have hf : y.tcbFault = x.tcbFault := by have := congrArg Tcb.tcbFault e; exact this
    exact Or.inl ⟨hs, fun hc => by rwa [hs, hf] at hc⟩

/-- A slot-only spec step that keeps the machine state keeps what the endpoint relation reads. -/
theorem SpecSlotA.kviewA {σ σ' : State Unit} (h : SpecSlotA σ σ') (hm : σ'.machineState = σ.machineState) :
    Endp.KView σ σ' := by
  refine ⟨fun p x hx => h.keep hx (fun _ _ e => by cases e) (fun _ e => by cases e),
    fun p x hx => ⟨x, h.keep hx (fun _ _ e => by cases e) (fun _ e => by cases e), rfl⟩,
    fun p x hx => ?_, by rw [hm]⟩
  rcases h.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨z, z', e1, e2, e3⟩
  · exact ⟨x, e.trans hx, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hx] at e1; cases e1
  · rw [hx] at e1
    cases e1
    obtain ⟨h1, -, -, h4, h5, -⟩ := tcbNcA_eq e3
    have hf : z'.tcbFault = x.tcbFault := by have := congrArg Tcb.tcbFault e3; exact this
    have hn : z'.tcbBoundNotification = x.tcbBoundNotification := by
      have := congrArg Tcb.tcbBoundNotification e3; exact this
    exact ⟨z', e2, h1, by rw [h5], h4, hf, hn⟩

section Store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)}

/-- **A paired store into a tracked buffer word keeps the endpoint relation.** -/
theorem EpStateRel.storeBufA {s : S} {σ : State Unit} (hR : EpStateRel T E R Bf (L.mem s) σ) (hP : EPlaced T E R Bf)
    {buf : U64} {rb : Word} (hb : (buf, rb) ∈ Bf) {k : U64} (hk : k.val < 128) (v : U64) :
    EpStateRel T E R Bf (L.mem (L.wr s (bufW buf k) v))
      (setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr rb k.val) v.bv)) := by
  have hw : BufW Bf (bufW buf k) := ⟨(buf, rb), hb, k, hk, rfl⟩
  have hal : Aligned (bufW buf k) := hP.balign _ hw
  have hag := agree_wr (L := L) (s := s) (v := v) hal
  have hP0 : EPlaced T E R ∅ :=
    { hP with
      balign := fun _ ⟨_, h, _⟩ => h.elim
      bt := fun _ ⟨_, h, _⟩ => h.elim
      be := fun _ ⟨_, h, _⟩ => h.elim
      br := fun _ ⟨_, h, _⟩ => h.elim
      binj := fun _ h => h.elim }
  have hR0 : EpStateRel T E R ∅ (L.mem s) σ := ⟨hR.ep, hR.reply, hR.tcb, fun _ h => h.elim⟩
  have hfoot : FootEq T E R ∅ (L.mem s) (L.mem (L.wr s (bufW buf k) v)) := by
    intro a ha hf
    refine hag a ha fun e => ?_
    have e' : a = bufW buf k := UScalar.eq_of_val_eq e
    rcases hf with ⟨x, hx, h⟩ | ⟨x, hx, h⟩ | ⟨t, ht, h⟩ | ⟨_, h, _⟩
    · have := hP.be _ hw x hx
      unfold Aligned at hal ha
      have := (hP.ep x hx).1
      rw [← e'] at *
      omega
    · have := hP.br _ hw x hx
      rw [← e'] at *
      omega
    · have := hP.bt _ hw t ht
      rw [← e'] at this
      rcases h with h | h
      · have := h.range; omega
      · unfold TL at h; omega
    · exact h.elim
  have hF := hR0.frame hP0 hfoot ⟨fun _ _ h => h, fun _ x h => ⟨x, h, rfl⟩,
    fun _ x h => ⟨x, h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨hF.ep, hF.reply, hF.tcb, fun bp hbp k' hk' => ?_⟩
  have hold := hR.buf bp hbp k' hk'
  have hnew := hR.buf (buf, rb) hb k hk
  refine ⟨?_, hold.2⟩
  show (L.mem (L.wr s (bufW buf k) v) (bufW bp.1 k')).bv =
    loadWordAt (storeMem σ.machineState.underlyingMemory (bufAddr rb k.val) v.bv) (bufAddr bp.2 k'.val)
  by_cases e : bufW bp.1 k' = bufW buf k
  · have ea := (hP.binj bp hbp (buf, rb) hb k' k hk' hk).1 e
    simp only at ea
    rw [e, ea, L.mem_wr_same hal, load_store_same]
  · have ea : bufAddr bp.2 k'.val ≠ bufAddr rb k.val := fun h =>
      e ((hP.binj bp hbp (buf, rb) hb k' k hk' hk).2 h)
    have hal' : Aligned (bufW bp.1 k') := hP.balign _ ⟨bp, hbp, k', hk', rfl⟩
    rw [hag _ hal' (fun h => e (UScalar.eq_of_val_eq h)), load_store_other _ _ hnew.2 hold.2 ea]
    exact hold.1

variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}

/-- What the transfer loop keeps of the IPC side (module docstring). -/
structure XcPostIpcA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (E R : Set U64) (Bf : Set (U64 × Word)) (s0 : S) (σ0 : State Unit) (s : S) (σ : State Unit) : Prop where
  ep : EpStateRel Z.T E R Bf (L.mem s) σ
  sr : IpcSchedRelA st Z m κ s σ
  tcb : ∀ p x, σ0.kheap p = some (.tcb x) → ∃ y, σ.kheap p = some (.tcb y) ∧ tcbNcA y = tcbNcA x
  ksb : L.ksb s = L.ksb s0
  frame : SpecSlotA σ0 σ

/-- **The extra-cap delta is orthogonal to the IPC relations** (module docstring). -/
theorem xcOrth_ipcA {H : Heap} {OS : Set U64} {s0 : S} {σ0 : State Unit}
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) {buf : U64} {rb : ObjRef} (hb : (buf, rb) ∈ Bf)
    (hE : ∀ a, W7.CapW H.tcbs {b | InOS OS b} ∅ a → ¬ EFoot Z.T E R Bf a)
    (hRd : ∀ s σ, L.ksb s = L.ksb s0 → IpcSchedRelA st Z m κ s σ →
      ∀ a, W7.CapW H.tcbs {b | InOS OS b} ∅ a → ¬ SReadA st Z m s σ a) :
    XcOrthA st H OS buf rb (XcPostIpcA st Z m κ E R Bf s0 σ0) := by
  refine ⟨fun s σ j v hj q => ?_, fun s σ s' σ' q hw hS hms => ?_⟩
  · have hjv : (wa 122#u64 j).val = bufferCptrIndex + j.val := by
      unfold bufferCptrIndex msgMaxLength
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have hk : (wa 122#u64 j).val < 128 := by rw [hjv]; unfold bufferCptrIndex msgMaxLength; omega
    have hE' := q.ep.storeBufA PE hb hk v
    rw [hjv] at hE'
    have hbw : BufW Bf (bufW buf (wa 122#u64 j)) := ⟨(buf, rb), hb, _, hk, rfl⟩
    have hW : WritesIn st s (L.wr s (bufW buf (wa 122#u64 j)) v) (EWrite Z.T E R Bf) :=
      (writesIn_wr (st := st) (s := s) (v := v) (PE.balign _ hbw)).mono fun a e => by
        subst e; exact Or.inr (Or.inr (Or.inr hbw))
    have hsr := (schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P).stable _ _ _ _ q.sr hW
      (EpStep.setUmA σ (storeMem σ.machineState.underlyingMemory (bufAddr rb (bufferCptrIndex + j.val)) v.bv)) (fun p x y hx hy => by
        have e : x = y := by
          have := hx.symm.trans (show σ.kheap p = some (.tcb y) from hy)
          cases this; rfl
        subst e; exact Or.inl ⟨rfl, fun h => h⟩)
    exact ⟨hE', hsr, q.tcb, (L.ksb_wr _ _ _).trans q.ksb, { q.frame with kh := q.frame.kh, domk := ⟨q.frame.domk.index, q.frame.domk.start, q.frame.domk.table, q.frame.domk.gvs⟩ }⟩
  · have hfoot : FootEq Z.T E R Bf (L.mem s) (L.mem s') := fun a ha hf =>
      hw.mem_eq ha (fun h => hE a h hf)
    obtain ⟨hSS, hNB⟩ := SpecSlotA.sstepA hS
    refine ⟨q.ep.frame PE hfoot (SpecSlotA.kviewA hS hms), ?_, fun p x hx => ?_, hw.1.trans q.ksb,
      SpecSlotA.trans q.frame hS⟩
    · have hsr := q.sr
      obtain ⟨Q, R', H'⟩ := q.sr
      have hrd : ∀ a, W7.CapW H.tcbs {b | InOS OS b} ∅ a → ¬ SReadA st { Z with Q := Q, R := R' } m s σ a :=
        fun a h => hRd s σ q.ksb hsr a h
      exact ⟨Q, R', SchedSRA.stableR H' hw hrd hSS (H'.run.step hSS hNB) (H'.rd.step hSS hNB)⟩
    · obtain ⟨y, hy, e⟩ := q.tcb p x hx
      rcases hS.kh p with e' | ⟨r, cs, cs', e1, -⟩ | ⟨z, z', e1, e2, e3⟩
      · exact ⟨y, e'.trans hy, e⟩
      · rw [hy] at e1; cases e1
      · rw [hy] at e1; cases e1; exact ⟨z', e2, e3.trans e⟩

end Store

end
end Fl4ProofsA64.P3.Endp
