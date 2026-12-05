/-
P3 (aarch64, Stage-3 ledger): **the extra-cap transfer obligation `IpcExtraCapTransferA` discharged**
(`ipcExtraCapTransferA_of_jEntA`, Architect 02:12Z), at the joint relation `JAtZAX` with the MDB tree and the
conditional-free preservation of `SInvXA`.

* **`transfer_caps_relA`**: FL4's `transfer_caps` against l4v `transfer_caps`: no extra cap (the spec's list is
  empty), or the receive slot (`get_receive_slot_relA`) and the loop (`transfer_caps_loop_relA`).
* **`ipcExtraCapTransferA_of_jEntA`**: `IpcExtraCapTransferA … (fun G' s' σ' => TreeA … ∧ ∀ n, SInvXA σ m n →
  SInvXA σ' m n)` from `JEntA` (through `InsBaseA.of_jEntA`).

Case hypotheses (decode / join-site facts, no named premise): the tree at `OS` with `th`'s slots in it and its
other slots null (as `cap_insert_dA`), the `OS` slots canonical (`hCan`, P1 `DCan OS`), `ExtraCapsRelA` (the lookup of the extra caps), `hep` (FL4 unwraps an extra
cap iff the spec does), the `MessageInfo` fields, the receiver a TCB of `th`, the receive buffer `recvBuf ≠ 0`
with its words the spec's (`EpStateRel.buf`), aligned, in user frames, off the footprint and off the `OS` slots (not `¬ CapW` at the heap's `Ω`: a user frame's
words are `Ω` words, so that would be unsatisfiable; the
join's placement, `IpcSchedPlacementA.buffer`). New module; no existing statement changed.
The reply / endpoint joint theorems' `hcaps` is not dropped here (Architect 02:12Z: follow-up, an `XcLoopPostA`
slot-insert frame).
-/
import Fl4ProofsA64.P3.IpcXferLoopA
import Fl4ProofsA64.P3.IpcExtraCapTransferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}

set_option maxHeartbeats 1000000 in
/-- **FL4's `transfer_caps` refines l4v `transfer_caps`** (module docstring). -/
theorem transfer_caps_relA {s : S} {a : A} {σ : State Unit} {m : McState}
    (B0 : InsBaseA (L := L) AR Z H OS s a σ m) (hT0 : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {caps : List (Cap × CslotPtr)}
    (hX : ExtraCapsRelA Z.th (L.mem s) σ extra caps) {ep : U64} {ep' : Option ObjRef}
    (hep : ∀ j (hj : j < caps.length),
      UnwCA ep (capA st s (cslotAddrA (caps[j]).2)) ↔ SUnwA ep' (caps[j]).1)
    {info : msginfo.MessageInfo} {mi : MessageInfo} (hml : info.length.bv = mi.miLength)
    (hmb : info.label.bv = mi.miLabel) {receiver : U64} (hrt : Z.th receiver = some .tcb)
    {recvBuf : U64} {rb : ObjRef} (hb0 : recvBuf ≠ 0#u64) (hal : (bufAddr rb 0).toNat % 8 = 0)
    (hbw : ∀ k : U64, k.val < 128 →
      (L.mem s (bufW recvBuf k)).bv = loadWordAt σ.machineState.underlyingMemory (bufAddr rb k.val))
    (hbu : ∀ k, k < 128 → inUserFrame (bufAddr rb k) σ)
    (hbF : ∀ k : U64, k.val < 128 → ¬ FootA (L := L) Z s (bufW recvBuf k))
    (hbC : ∀ k : U64, k.val < 128 → ¬ InOS OS (bufW recvBuf k))
    (hbA : ∀ k : U64, k.val < 128 → Aligned (bufW recvBuf k))
    {Q : S → State Unit → Prop} (hQ : XcOrthA st H OS recvBuf rb Q) (hQ0 : Q s σ) :
    ipc.transfer_caps st s info extra ep receiver recvBuf ⦃ r =>
      ∃ mi' σ' G',
        (mi', σ') ∈ (transferCaps (Z := Unit) mi caps ep' (specPtr receiver) (some rb) σ).1 ∧
        r.1.length.bv = mi'.miLength ∧ r.1.extra_caps.bv = mi'.miExtraCaps ∧
        r.1.caps_unwrapped.bv = mi'.miCapsUnwrapped ∧ r.1.label.bv = mi'.miLabel ∧
        JAtZAX (L := L) AR { Z with G := G' } r.2 a σ' m ∧ TreeA st OS G'.chains G'.par r.2 ∧
        (∀ n, SInvXA σ m n → SInvXA σ' m n) ∧ Q r.2 σ' ∧ r.1.extra_caps.val ≤ 3 ∧ mi'.miCapsUnwrapped.toNat < 8 ∧ mi'.miLabel = mi.miLabel ⦄ := by
  have hP := B0.j.1.place
  have hal' : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0 := fun k hk => bufAddr_align hal k hk
  obtain ⟨d0, sl0, hgr, hgs, hd0⟩ := get_receive_slot_relA (st := st) hP s σ B0.j.1.st B0.j.1.cv hrt hb0 hal hbw
  have hl0 : (0#usize : Usize).val < extra.val.length := by rw [extra.property]; simp
  obtain ⟨x0, hx0', e0⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0)
  have hx0v : extra.val[0]? = some x0 := by rw [e0]; simp
  unfold ipc.transfer_caps
  simp only [msginfo.MessageInfo.new, bind_ok, hx0', obj.Slot.is_null]
  by_cases h0 : x0 = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, WP.spec_ok]
    have hcl : caps = [] := by
      cases caps with
      | nil => rfl
      | cons c cs =>
        exfalso
        have e := (hX.2.2 0 (by simp)).1
        have hne := PlaceA.slot_ne0 hP (AbsSlotA.isSlot hP (hX.2.2 0 (by simp)).2.1)
        rw [e, h0] at hx0v
        exact hne (Option.some.inj hx0v)
    subst hcl
    refine ⟨miAtA ⟨mi.miLength, 0, 0, mi.miLabel⟩ 0, σ, Z.G, transferCaps_memA hgs (tcl_nilA _ _ _ _),
      hml, rfl, rfl, hmb, B0.j, hT0, fun _ h => h, hQ0, by simp, by simp [miAtA], rfl⟩
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, hb0]
  rw [hgr, bind_ok]
  refine WP.spec_bind (transfer_caps_loop_relA (ep' := ep') B0 hT0 hsub hnul hX hep hal' hbu hbF hbC hbA hd0
    (out0 := { label := info.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := info.length })
    (mi0 := ⟨mi.miLength, 0, 0, mi.miLabel⟩) ⟨hml, hmb, rfl, by simp⟩ hQ hQ0) ?_
  rintro ⟨s2, o2, i2⟩ ⟨mi', σ', G', hm, hl, hla, hcu, hex, J, T, SI, Qr, h3, h8, hlbl⟩
  try dsimp only
  exact (WP.spec_ok _).2 ⟨mi', σ', G', transferCaps_memA hgs hm, hl, hex, hcu, hla, J, T, SI, Qr, h3, h8, hlbl⟩

/-- **`IpcExtraCapTransferA` discharged** (module docstring). -/
theorem ipcExtraCapTransferA_of_jEntA {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (hT0 : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {caps : List (Cap × CslotPtr)}
    (hX : ExtraCapsRelA Z.th (L.mem s) σ extra caps) {ep : U64} {ep' : Option ObjRef}
    (hep : ∀ j (hj : j < caps.length),
      UnwCA ep (capA st s (cslotAddrA (caps[j]).2)) ↔ SUnwA ep' (caps[j]).1)
    {info : msginfo.MessageInfo} {mi : MessageInfo} (hml : info.length.bv = mi.miLength)
    (hmb : info.label.bv = mi.miLabel) {receiver : U64} (hrt : Z.th receiver = some .tcb)
    {recvBuf : U64} {rb : ObjRef} (hb0 : recvBuf ≠ 0#u64) (hal : (bufAddr rb 0).toNat % 8 = 0)
    (hbw : ∀ k : U64, k.val < 128 →
      (L.mem s (bufW recvBuf k)).bv = loadWordAt σ.machineState.underlyingMemory (bufAddr rb k.val))
    (hbu : ∀ k, k < 128 → inUserFrame (bufAddr rb k) σ)
    (hbF : ∀ k : U64, k.val < 128 → ¬ FootA (L := L) Z s (bufW recvBuf k))
    (hbC : ∀ k : U64, k.val < 128 → ¬ InOS OS (bufW recvBuf k))
    (hbA : ∀ k : U64, k.val < 128 → Aligned (bufW recvBuf k)) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) :
    IpcExtraCapTransferA st AR Z m a s σ info mi extra caps ep receiver recvBuf ep' rb
      (fun G' s' σ' => TreeA st OS G'.chains G'.par s' ∧ ∀ n, SInvXA σ m n → SInvXA σ' m n) :=
  WP.spec_mono (transfer_caps_relA (InsBaseA.of_jEntA E hCan) hT0 hsub hnul hX hep hml hmb hrt hb0 hal hbw hbu hbF
    hbC hbA (Q := fun _ _ => True) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩ trivial) fun _ ⟨mi', σ', G', hm, h1, h2, h3, h4, J, T, SI, _, _, _, _⟩ => ⟨mi', σ', G', hm, h1, h2, h3, h4, J, T, SI⟩

end

end
end Fl4ProofsA64.P3.Endp
