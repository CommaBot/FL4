/-
P3 (aarch64, Stage-3 `IpcExtraCapTransferA`): **FL4's `transfer_caps` loop against l4v `transfer_caps_loop`**.

The loop runs at most three iterations over the extra caps; a cap to the message's endpoint is unwrapped into a
badge (a store into the receive buffer, `unwrap_stepA`), any other cap is derived (`derive_relEqA`) and inserted
into the one receive slot (`cap_insert_dBA`), after which no slot is left. FL4 re-reads each slot's cap, the spec
uses the caps looked up before: they differ only at the receive slot (now the derived cap) and the insert's source
(an untyped cap made full), and neither is then a cap FL4 or the spec unwraps, so both loops stop at the same
index.

* `XcLoopInvA`: the invariant at `(s, out, dest, i)` — the spec loop from `i` reaches outcomes of the whole loop, the
  `MessageInfo` fields related, `JAtZAX` at the current CDT ghost, the MDB tree, `SInvXA` from the start, the
  buffer's user frames, the kernel-state base and core, either no receive slot left or nothing inserted yet (the
  `OS` slots' words and the spec state but its memory as at the start), and each remaining cap as at the start
  or unwrapped by neither side.
* `XcLoopPostA`: an outcome of the whole spec loop, with the related `MessageInfo` (extra-cap count the index),
  `JAtZAX`, the tree and `SInvXA`.
* **`transfer_caps_loop_relA`**.

Case hypotheses (no named premise): `InsBaseA` at the start, the tree, `th`'s slots in `OS` and its other slots
null, `ExtraCapsRelA`, `hep` (FL4 unwraps an extra cap iff the spec does), the receive buffer's words (aligned,
user frames, off the footprint, no cap word), `RecvSlotRelA` for the receive slot. New module; no existing
statement changed.
-/
import Fl4ProofsA64.P3.IpcXferStepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem capEqA_abs_of_notPtA {c : capability.Cap} {a : Cap} (h : CapEqA c a)
    (hc : ∀ p asid va, c ≠ .PageTable p true asid va) : a = absCapA c := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · exact (h : absCapA _ = a).symm
    · exact absurd rfl (hc p asid va)
  | _ => exact (h : absCapA _ = a).symm

theorem not_pt_of_epA {c nc : capability.Cap} (hsh : shapeA nc = shapeA c)
    (h : ∃ r b rs, absCapA c = .endpointCap r b rs ∨ absCapA c = .notificationCap r b rs) :
    (∀ p a v, c ≠ .PageTable p true a v) ∧ ∀ p a v, nc ≠ .PageTable p true a v := by
  obtain ⟨r, b, rs, h⟩ := h
  cases c with
  | Endpoint => exact ⟨fun _ _ _ e => (by cases e), fun p a v e => (by subst e; simp [shapeA] at hsh)⟩
  | Notification => exact ⟨fun _ _ _ e => (by cases e), fun p a v e => (by subst e; simp [shapeA] at hsh)⟩
  | PageTable p m a v =>
    exfalso
    cases m <;> rcases h with h | h <;> simp [absCapA, mapDataA] at h
  | Frame p sz r' d m ept a' va =>
    exfalso
    cases ept <;> rcases h with h | h <;> simp [absCapA, absFrameE] at h
  | _ => exfalso; rcases h with h | h <;> revert h <;> simp [absCapA, mapDataA, absFrameE] <;> (try (split <;> simp))

theorem shapeA_null {c : capability.Cap} (h : shapeA c = .Null) : c = .Null := by
  cases c <;> simp_all [shapeA]

theorem getCap_detA {sl : CslotPtr} {σ : State Unit} {a b : Cap}
    (ha : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) (hb : getCap (Z := Unit) sl σ = ({(b, σ)}, False)) :
    a = b := by
  have h := congrArg Prod.fst (ha.symm.trans hb)
  simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq] at h
  exact h.1

theorem inUserFrame_slotA {σ σ' : State Unit} (H : SpecSlotA σ σ') {p : ObjRef} (h : inUserFrame p σ) :
    inUserFrame p σ' := by
  obtain ⟨sz, hsz⟩ := h
  refine ⟨sz, ?_⟩
  rcases H.kh (p &&& ~~~(mask (pageBitsForSize sz))) with e | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
  · rw [e]; exact hsz
  · rw [hsz] at e1; cases e1
  · rw [hsz] at e1; cases e1

/-! ## The spec's machine state across `cap_insert` (nominal leaves, as `SpecFrA`'s `NdRel`) -/

/-- Every outcome keeps the machine state. -/
def NdMsA {α : Type} (f : Fl4Spec.NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (f σ).1 → r.2.machineState = σ.machineState

theorem NdMsA.bind {α β : Type} {m : Fl4Spec.NonDet (State Unit) α} {f : α → Fl4Spec.NonDet (State Unit) β}
    (hm : NdMsA m) (hf : ∀ a, NdMsA (f a)) : NdMsA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hf x.1 x.2 r hr).trans (hm σ x hx)

theorem NdMsA.ro {α : Type} {f : Fl4Spec.NonDet (State Unit) α} (h : ∀ σ r, r ∈ (f σ).1 → r.2 = σ) : NdMsA f :=
  fun σ r hr => by rw [h σ r hr]

theorem NdMsA.pure {α : Type} (a : α) : NdMsA (Pure.pure a : Fl4Spec.NonDet (State Unit) α) :=
  NdMsA.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem NdMsA.fail {α : Type} : NdMsA (Fl4Spec.NonDet.fail : Fl4Spec.NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem NdMsA.assert (P : Prop) : NdMsA (Fl4Spec.NonDet.assert P : Fl4Spec.NonDet (State Unit) Unit) :=
  NdMsA.ro fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem NdMsA.assertOpt {α : Type} (o : Option α) :
    NdMsA (Fl4Spec.NonDet.assertOpt o : Fl4Spec.NonDet (State Unit) α) := by
  cases o
  · exact NdMsA.fail
  · exact NdMsA.pure _

theorem NdMsA.gets {α : Type} (g : State Unit → α) : NdMsA (Fl4Spec.NonDet.gets g) :=
  NdMsA.ro fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem NdMsA.get : NdMsA (Fl4Spec.NonDet.get : Fl4Spec.NonDet (State Unit) (State Unit)) :=
  NdMsA.ro fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl

theorem NdMsA.selectF {α : Type} (S : Set α × Prop) : NdMsA (Fl4Spec.NonDet.selectF S : Fl4Spec.NonDet (State Unit) α) :=
  NdMsA.ro fun _ _ h => h.2

theorem NdMsA.modify {g : State Unit → State Unit} (h : ∀ σ, (g σ).machineState = σ.machineState) :
    NdMsA (Fl4Spec.NonDet.modify g) := fun σ r hr => by obtain rfl : r = ((), g σ) := hr; exact h σ

theorem NdMsA.getPut {g : State Unit → State Unit} (h : ∀ σ, (g σ).machineState = σ.machineState) :
    NdMsA (Fl4Spec.NonDet.get >>= fun s => Fl4Spec.NonDet.put (g s)) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem getObject_msA (p : ObjRef) : NdMsA (getObject (Z := Unit) p) := NdMsA.ro fun _ _ h => (getObject_mem h).1

theorem setObject_msA (p : ObjRef) (o : KernelObject) : NdMsA (setObject (Z := Unit) p o) := fun σ r hr => by
  obtain ⟨_, -, h⟩ := setObject_mem hr; rw [h]

theorem getCap_msA (sl : CslotPtr) : NdMsA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  refine NdMsA.bind (getObject_msA oref) fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact NdMsA.fail
    | exact NdMsA.bind NdMsA.fail fun _ => NdMsA.assertOpt _
    | exact NdMsA.bind (NdMsA.pure _) fun _ => NdMsA.assertOpt _
    | exact NdMsA.bind (NdMsA.assert _) fun _ => NdMsA.bind (NdMsA.pure _) fun _ => NdMsA.assertOpt _

theorem setCap_msA (cap : Cap) (sl : CslotPtr) : NdMsA (setCap (Z := Unit) cap sl) := by
  obtain ⟨oref, cref⟩ := sl
  refine NdMsA.bind (getObject_msA oref) fun obj => ?_
  cases obj <;> dsimp only <;> (try split_ifs) <;> first
    | exact NdMsA.bind (NdMsA.pure _) fun _ => setObject_msA _ _
    | exact NdMsA.bind NdMsA.fail fun _ => setObject_msA _ _
    | exact NdMsA.fail

/-- **`cap_insert` keeps the machine state.** -/
theorem capInsert_msA (c : Cap) (src dst : CslotPtr) (σ : State Unit) (r : Unit × State Unit)
    (hr : r ∈ (capInsert (Z := Unit) c src dst σ).1) : r.2.machineState = σ.machineState := by
  have h : NdMsA (capInsert (Z := Unit) c src dst) := by
    have hG : ∀ sl, NdMsA (getCap (Z := Unit) sl) := getCap_msA
    unfold capInsert setUntypedCapAsFull updateCdt setCdt setOriginal doExtendedOp
    repeat' first
      | exact NdMsA.pure _ | exact hG _ | exact setCap_msA _ _ | exact NdMsA.gets _ | exact NdMsA.get
      | exact NdMsA.assert _ | exact NdMsA.selectF _ | exact NdMsA.modify (fun _ => rfl)
      | exact NdMsA.getPut (fun _ => rfl)
      | refine NdMsA.bind ?_ (fun _ => ?_)
      | split
  exact h σ r hr

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (Stage-3 `hcaps`) **The orthogonality of the extra-cap delta to a relation `Q`**: `Q` is kept by the transfer
loop's two writes, an unwrapped badge stored into the receive buffer on both sides (`store`) and a `cap_insert`,
which writes cap and MDB words only and keeps the spec's user memory and every non-cap field (`insert`). -/
structure XcOrthA (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (buf : U64) (rb : ObjRef)
    (Q : S → State Unit → Prop) : Prop where
  store : ∀ s σ (j : U64) (v : U64), j.val < 3 → Q s σ →
    Q (L.wr s (bufW buf (core.num.U64.wrapping_add 122#u64 j)) v)
      (setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr rb (bufferCptrIndex + j.val)) v.bv))
  insert : ∀ s σ s' σ', Q s σ → WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) → SpecSlotA σ σ' →
    σ'.machineState = σ.machineState → Q s' σ'

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}

theorem unw_bit_ltA {u : Data} (hu : u.toNat < 8) {j : Nat} (hj : j < 3) : (u ||| ((1 : Data) <<< j)).toNat < 8 := by
  rw [BitVec.toNat_or]
  refine Nat.or_lt_two_pow (n := 3) hu ?_
  interval_cases j <;> decide

/-- The loop's invariant (module docstring). -/
def XcLoopInvA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (s0 : S) (a : A) (σ0 : State Unit)
    (m : McState) (caps : List (Cap × CslotPtr)) (ep : U64) (ep' : Option ObjRef) (rb : ObjRef) (d0 : U64)
    (Q : S → State Unit → Prop) (sl0 : List CslotPtr) (mi0 : MessageInfo) (y : S × msginfo.MessageInfo × obj.Slot × U64) : Prop :=
  y.2.2.2.val ≤ caps.length ∧ ∃ σ1 G1 mi1 slots1,
    Q y.1 σ1 ∧ mi1.miCapsUnwrapped.toNat < 8 ∧ mi1.miLabel = mi0.miLabel ∧
    (∀ r, r ∈ (transferCapsLoop (Z := Unit) ep' rb y.2.2.2.val (caps.drop y.2.2.2.val) slots1 mi1 σ1).1 →
      r ∈ (transferCapsLoop (Z := Unit) ep' rb 0 caps sl0 mi0 σ0).1) ∧
    y.2.1.length.bv = mi1.miLength ∧ y.2.1.label.bv = mi1.miLabel ∧
    y.2.1.caps_unwrapped.bv = mi1.miCapsUnwrapped ∧
    JAtZAX (L := L) AR { Z with G := G1 } y.1 a σ1 m ∧ TreeA st OS G1.chains G1.par y.1 ∧
    (∀ n, SInvXA σ0 m n → SInvXA σ1 m n) ∧ (∀ k, k < 128 → inUserFrame (bufAddr rb k) σ1) ∧
    L.ksb y.1 = L.ksb s0 ∧ L.cpu y.1 = L.cpu s0 ∧
    ((y.2.2.1 = 0#u64 ∧ slots1 = []) ∨
      (G1 = Z.G ∧ OSKeep st OS s0 y.1 ∧ (∃ um, σ1 = setUm σ0 um) ∧ slots1 = sl0 ∧ y.2.2.1 = d0 ∧
        d0 ≠ 0#u64)) ∧
    ∀ k (hk : k < caps.length), y.2.2.2.val ≤ k →
      capA st y.1 (cslotAddrA (caps[k]).2) = capA st s0 (cslotAddrA (caps[k]).2) ∨
      (¬ UnwCA ep (capA st y.1 (cslotAddrA (caps[k]).2)) ∧ ¬ SUnwA ep' (caps[k]).1)

/-- The loop's outcome (module docstring). -/
def XcLoopPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (a : A) (σ0 : State Unit)
    (m : McState) (caps : List (Cap × CslotPtr)) (ep' : Option ObjRef) (rb : ObjRef) (Q : S → State Unit → Prop)
    (sl0 : List CslotPtr) (mi0 : MessageInfo) (r : S × msginfo.MessageInfo × U64) : Prop :=
  ∃ mi' σ' G', (mi', σ') ∈ (transferCapsLoop (Z := Unit) ep' rb 0 caps sl0 mi0 σ0).1 ∧
    r.2.1.length.bv = mi'.miLength ∧ r.2.1.label.bv = mi'.miLabel ∧
    r.2.1.caps_unwrapped.bv = mi'.miCapsUnwrapped ∧ r.2.2.bv = mi'.miExtraCaps ∧
    JAtZAX (L := L) AR { Z with G := G' } r.1 a σ' m ∧ TreeA st OS G'.chains G'.par r.1 ∧
    (∀ n, SInvXA σ0 m n → SInvXA σ' m n) ∧ Q r.1 σ' ∧ r.2.2.val ≤ 3 ∧ mi'.miCapsUnwrapped.toNat < 8 ∧ mi'.miLabel = mi0.miLabel

set_option maxHeartbeats 4000000 in
/-- **FL4's `transfer_caps` loop refines l4v `transfer_caps_loop`** (module docstring). -/
theorem transfer_caps_loop_relA {s0 : S} {a : A} {σ0 : State Unit} {m : McState}
    (B0 : InsBaseA (L := L) AR Z H OS s0 a σ0 m) (hT0 : TreeA st OS Z.G.chains Z.G.par s0)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s0 y = .Null)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {caps : List (Cap × CslotPtr)}
    (hX : ExtraCapsRelA Z.th (L.mem s0) σ0 extra caps) {ep : U64} {ep' : Option ObjRef}
    (hep : ∀ j (hj : j < caps.length),
      UnwCA ep (capA st s0 (cslotAddrA (caps[j]).2)) ↔ SUnwA ep' (caps[j]).1)
    {buf : U64} {rb : ObjRef} (hbal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0)
    (hbu : ∀ k, k < 128 → inUserFrame (bufAddr rb k) σ0)
    (hbF : ∀ k : U64, k.val < 128 → ¬ FootA (L := L) Z s0 (bufW buf k))
    (hbC : ∀ k : U64, k.val < 128 → ¬ InOS OS (bufW buf k))
    (hbA : ∀ k : U64, k.val < 128 → Aligned (bufW buf k))
    {d0 : U64} {sl0 : List CslotPtr} (hd0 : RecvSlotRelA Z.th (L.ksb s0) (L.mem s0) d0 sl0)
    {out0 : msginfo.MessageInfo} {mi0 : MessageInfo}
    (ho : out0.length.bv = mi0.miLength ∧ out0.label.bv = mi0.miLabel ∧
      out0.caps_unwrapped.bv = mi0.miCapsUnwrapped ∧ mi0.miCapsUnwrapped.toNat < 8)
    {Q : S → State Unit → Prop} (hQ : XcOrthA st H OS buf rb Q) (hQ0 : Q s0 σ0) :
    ipc.transfer_caps_loop st s0 extra ep buf out0 d0 0#u64 ⦃ r =>
      XcLoopPostA (L := L) AR Z OS a σ0 m caps ep' rb Q sl0 mi0 r ⦄ := by
  have hP := B0.j.1.place
  obtain ⟨hlen, hnext, hcaps⟩ := hX
  have hsO : ∀ k (hk : k < caps.length), cslotAddrA (caps[k]).2 ∈ OS := fun k hk =>
    hsub _ (AbsSlotA.isSlot hP (hcaps k hk).2.1)
  unfold ipc.transfer_caps_loop
  apply loop.spec_decr_nat (measure := fun y : S × msginfo.MessageInfo × obj.Slot × U64 => 3 - y.2.2.2.val)
    (inv := XcLoopInvA (L := L) AR Z OS s0 a σ0 m caps ep ep' rb d0 Q sl0 mi0)
  · rintro ⟨s1, o1, d1, j⟩ ⟨hj, σ1, G1, mi1, slots1, hq, hu8, hlb, R, hl, hla, hcu, J1, T1, SI1, U1, hk1, hc1, hD, hK⟩
    dsimp only at hj R hl hla hcu J1 T1 hk1 hc1 hD hK
    have stop : (miAtA mi1 j.val, σ1) ∈
        (transferCapsLoop (Z := Unit) ep' rb j.val (caps.drop j.val) slots1 mi1 σ1).1 →
        XcLoopPostA (L := L) AR Z OS a σ0 m caps ep' rb Q sl0 mi0 (s1, o1, j) := fun hm =>
      ⟨_, σ1, G1, R _ hm, hl, hla, hcu, by simp [miAtA], J1, T1, SI1, hq, (by dsimp only; omega), hu8, hlb⟩
    unfold ipc.transfer_caps_loop.body
    dsimp only
    by_cases h3 : j < 3#u64
    swap
    · rw [if_neg h3, WP.spec_ok]
      have hjv : ¬ j.val < 3 := fun h => h3 (by scalar_tac)
      have : j.val = caps.length := by omega
      apply stop
      rw [this, List.drop_length]
      exact tcl_nilA _ _ _ _
    rw [if_pos h3]
    have hj3 : j.val < 3 := by scalar_tac
    obtain ⟨x, hx, hxv⟩ := index_castA extra hj3
    simp only [lift, bind_ok, hx, obj.Slot.is_null]
    by_cases hx0 : x = 0#u64
    · simp only [hx0, decide_true, ↓reduceIte, WP.spec_ok]
      have : j.val = caps.length := by
        by_contra hne
        have hjl : j.val < caps.length := by omega
        have e := (hcaps j.val hjl).1
        rw [hxv, hx0] at e
        exact PlaceA.slot_ne0 hP (AbsSlotA.isSlot hP (hcaps j.val hjl).2.1) (Option.some.inj e).symm
      apply stop
      rw [this, List.drop_length]
      exact tcl_nilA _ _ _ _
    have hjl : j.val < caps.length := by
      by_contra hne
      have e : j.val = caps.length := by omega
      have e2 := hnext (by omega)
      rw [← e, hxv] at e2
      exact hx0 (Option.some.inj e2)
    obtain ⟨hxe, hAs, hcr, hg⟩ := hcaps j.val hjl
    have hxeq : x = cslotAddrA (caps[j.val]).2 := by rw [hxv] at hxe; exact Option.some.inj hxe
    subst hxeq
    have hdrop : caps.drop j.val = (caps[j.val]) :: caps.drop (j.val + 1) := List.drop_eq_getElem_cons hjl
    simp only [hx0, decide_false, Bool.false_eq_true, ↓reduceIte, capA_eq, bind_ok]
    obtain ⟨j', hj', hj'v⟩ := spec_existsA (U64.add_spec (x := j) (y := 1#u64) (by scalar_tac))
    have hj'1 : j'.val = j.val + 1 := by rw [hj'v]; rfl
    have hKj := hK j.val hjl le_rfl
    rcases unwrapped_badgeA (capA st s1 (cslotAddrA (caps[j.val]).2)) ep with ⟨hnu, hub⟩ |
      ⟨badge, bx, by', bz, bw, hce, hub⟩
    · -- not unwrapped
      rw [hub]
      simp only [bind_ok, obj.Slot.is_null]
      have hns : ¬ SUnwA ep' (caps[j.val]).1 := by
        rcases hKj with e | ⟨-, h⟩
        · exact fun hs => hnu (e ▸ (hep j.val hjl).2 hs)
        · exact h
      by_cases hd1 : d1 = 0#u64
      · simp only [hd1, decide_true, ↓reduceIte, WP.spec_ok]
        have hsl : slots1 = [] := by
          rcases hD with ⟨-, h⟩ | ⟨-, -, -, -, e, h⟩
          · exact h
          · exact absurd (e.symm.trans hd1) h
        apply stop
        rw [hsl, hdrop]
        exact tcl_noSlotA hns
      simp only [hd1, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hG1, hOK, ⟨um, hσ1⟩, hsl1, hdd, hd0n⟩ : G1 = Z.G ∧ OSKeep st OS s0 s1 ∧
          (∃ um, σ1 = setUm σ0 um) ∧ slots1 = sl0 ∧ d1 = d0 ∧ d0 ≠ 0#u64 := by
        rcases hD with ⟨e, -⟩ | h
        · exact absurd e hd1
        · exact h
      subst hG1
      subst slots1
      subst d1
      obtain ⟨D, hslD, hdD, hdN, pD, hpD1, hpD, hnI⟩ : ∃ D, sl0 = [D] ∧ d0 = cslotAddrA D ∧
          capAtA (L.mem s0) d0 = .Null ∧ ∃ p, D.1 = specPtr p ∧ Z.th p = some (.cnode D.2.length) ∧
            ¬ IrqNodeA (L.ksb s0) p := by
        rcases hd0 with ⟨-, e⟩ | ⟨D, h1, h2, h3, h4⟩
        · exact absurd e hd0n
        · exact ⟨D, h1, h2, h3, h4⟩
      subst hdD
      have hAd : AbsSlotA Z.th D := ⟨pD, hpD1, Or.inl hpD⟩
      have hdO : cslotAddrA D ∈ OS := hsub _ (AbsSlotA.isSlot hP hAd)
      have hc0 : capA st s1 (cslotAddrA (caps[j.val]).2) = capA st s0 (cslotAddrA (caps[j.val]).2) :=
        hOK.capA (hsO j.val hjl)
      set c := capA st s1 (cslotAddrA (caps[j.val]).2) with hcdef
      have hcr1 : CapRelA c (caps[j.val]).1 := by rw [hc0]; exact hcr
      have J1' : JAtZAX (L := L) AR Z s1 a σ1 m := J1
      have B1 := B0.keep J1' hk1 hc1 hOK
      have hnc : isUtA c = true →
          NoChildrenRelA (st := st) s1 σ1 (cslotAddrA (caps[j.val]).2) (caps[j.val]).2 := by
        intro hu
        obtain ⟨p, b, i, e, hcu⟩ := isUtA_ut hu
        exact noChildren_of_adjA hP B1.os T1 J1'.1.cdt hAs (hsO j.val hjl) hcu
          (B1.utRev _ (hsO j.val hjl) hu)
      obtain ⟨r, hr, r', hr', hrel⟩ := derive_relEqA (st := st) s1 σ1 (cslotAddrA (caps[j.val]).2)
        (caps[j.val]).2 c (caps[j.val]).1 hcr1 (CapRt.decodeF_encWf _ _) hnc
      rw [hr]
      simp only [bind_ok]
      have hdslot : (caps.drop j.val).length ≠ 0 := by simp; omega
      cases r with
      | Err e =>
        cases r' with
        | ok _ => exact hrel.elim
        | error e' =>
          simp only [WP.spec_ok]
          apply stop
          rw [hslD, hdrop]
          exact tcl_deriveErrA hns (by simp) hr'
      | Ok nc =>
        cases r' with
        | error _ => exact hrel.elim
        | ok an =>
        obtain ⟨hwf, hanc, hw, hcv, hkd, hsh⟩ := hrel
        have hrd : RootDerivA nc c := by
          have w := objects.derive_cap.rt (st := st) s1 (cslotAddrA (caps[j.val]).2) c
          rw [hr, WP.spec_ok] at w
          exact RootDerivA.of_p1 (w nc rfl)
        try dsimp only
        by_cases hn : nc = .Null
        · subst hn
          rw [cap_is_null_nullA]
          simp only [bind_ok, ↓reduceIte, WP.spec_ok]
          have han : an = .nullCap := (hanc : absCapA .Null = an).symm
          subst han
          apply stop
          rw [hslD, hdrop]
          exact tcl_deriveNullA hns (by simp) hr'
        rw [cap_is_null_neA hn]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        have hann : an ≠ .nullCap := CapRelA.ne_null ⟨hwf, hanc⟩ hn
        have hok := deriveOk_ofA hr' hann
        have hsh' := hsh hn
        have hcn : c ≠ .Null := fun e => hn (shapeA_null (by rw [hsh', e]; rfl))
        have hcabs : ∀ (hc : ∀ p asid va, c ≠ .PageTable p true asid va), (caps[j.val]).1 = absCapA c :=
          fun hc => capEqA_abs_of_notPtA hcr1.2 hc
        have hnabs : ∀ (hc : ∀ p asid va, nc ≠ .PageTable p true asid va), an = absCapA nc :=
          fun hc => capEqA_abs_of_notPtA hanc hc
        have hut : isUtA c = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA (caps[j.val]).2) := by
          intro hu y hy
          obtain ⟨p, b, i, e, hcu⟩ := isUtA_ut hu
          have ha := hcabs (by rw [hcu]; intro _ _ _ h; cases h)
          rw [hcu] at ha
          exact (hok.2.2 e (specPtr p) b.val i.val ha).2
            ((J1'.1.cdt.hasChildA hP hAs).2 (has_child_desc.2 ⟨y, hy⟩))
        have hal : UA nc c := UA.of_shapeA hsh' fun hu => by
          obtain ⟨p, b, i, e, hcu⟩ := isUtA_ut hu
          have ha := hcabs (by rw [hcu]; intro _ _ _ h; cases h)
          have hnu' : isUtA nc = true := by rw [← isUtA_shapeA nc, hsh', isUtA_shapeA]; exact hu
          obtain ⟨p', b', i', e', hncu⟩ := isUtA_ut hnu'
          have hna := hnabs (by rw [hncu]; intro _ _ _ h; cases h)
          have h2 := (hok.2.2 e (specPtr p) b.val i.val (by rw [ha, hcu]; rfl)).1
          exact ut_of_absA hsh' hu (by rw [← hna, h2, ha])
        have hz : ∀ p t n, c ≠ .Zombie p t n := by
          intro p t n e
          have ha := hcabs (by rw [e]; intro _ _ _ h; cases h)
          rw [e] at ha
          exact hok.1 (specPtr p) (zombieBitsA t) n.val (by rw [ha]; rfl)
        have hbd : ∀ r b rs, (absCapA c = .endpointCap r b rs ∨ absCapA c = .notificationCap r b rs) → b ≠ 0 →
            capEpBadge (absCapA nc) = b := by
          intro r b rs hrb hb
          obtain ⟨hnpt, hnpt'⟩ := not_pt_of_epA hsh' ⟨r, b, rs, hrb⟩
          rw [← hnabs hnpt']
          exact hok.2.1 r b rs (by rw [hcabs hnpt]; exact hrb) hb
        have hdo : ¬ IrqNodeA (L.ksb s1) (fl4Ptr D.1) ∨ IrqCapA (absCapA nc) := by
          left; rw [hk1, hpD1, fl4Ptr_specPtr]; exact hnI
        have hdn1 : capAtA (L.mem s1) (cslotAddrA D) = .Null := by
          rw [capAtA_eq, hOK.capA hdO, ← capAtA_eq]; exact hdN
        have hsn1 : capAtA (L.mem s1) (cslotAddrA (caps[j.val]).2) ≠ .Null := hcn
        have hnul1 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := fun y hy hn' => by
          rw [hOK.capA hy]; exact hnul y hy hn'
        obtain ⟨s2, hs2, σ2, hm, J2, T2, SI2, HS2, ⟨hk2, hc2, hnew, hfull, hoth⟩, hWi⟩ :=
          spec_existsA (cap_insert_dBA B1 T1 hsub hnul1 hAs hAd hsn1 hdn1 (B0.can _ hdO) hwf
            hanc hw hn hal hkd hut hsh' hz hbd hdo (hcv Z.th) hrd)
        rw [hs2, bind_ok, hj', bind_ok, WP.spec_ok]
        refine ⟨⟨by first | omega | (dsimp only; omega) | (simp only []; omega), σ2, _, mi1, [],
          hQ.insert _ _ _ _ hq hWi HS2 (capInsert_msA _ _ _ _ _ hm), hu8, hlb, fun r hr => R r ?_, hl, hla, hcu, J2, T2,
          fun n h => SI2 n (SI1 n h), fun k hk => inUserFrame_slotA HS2 (U1 k hk), hk2.trans hk1,
          hc2.trans hc1, Or.inl ⟨rfl, rfl⟩, fun k hk hjk => ?_⟩, by first | omega | (dsimp only; omega) | (simp only []; omega)⟩
        · rw [hslD, hdrop]
          rw [hj'1] at hr
          exact tcl_insertA hns hr' hann hm hr
        · rw [hj'1] at hjk
          have hkO := hsO k hk
          by_cases hks : cslotAddrA (caps[k]).2 = cslotAddrA (caps[j.val]).2
          · right
            have he : (caps[k]).2 = (caps[j.val]).2 := cslotAddrA_inj hP (hcaps k hk).2.1 hAs hks
            have hcv' : (caps[k]).1 = (caps[j.val]).1 :=
              getCap_detA (he ▸ (hcaps k hk).2.2.2) hg
            rw [hks, hcv']
            exact ⟨fun hu => hnu (UnwCA.of_fullA hfull hu), hns⟩
          by_cases hkd' : cslotAddrA (caps[k]).2 = cslotAddrA D
          · right
            rw [hkd', hnew]
            refine ⟨fun hu => hnu (UnwCA.of_shapeA hsh' hu), ?_⟩
            have h0 := (hcaps k hk).2.2.1
            rw [hkd'] at h0
            have h0' : (caps[k]).1 = .nullCap := by
              have h := h0.2; rw [hdN] at h; exact h.symm
            rw [h0']; exact sunw_nullA _
          rw [hoth _ hkO hks hkd']
          exact hK k hk (by omega)
    · -- unwrapped
      rw [hub]
      have hc0 : capA st s1 (cslotAddrA (caps[j.val]).2) = capA st s0 (cslotAddrA (caps[j.val]).2) := by
        rcases hKj with e | ⟨h, -⟩
        · exact e
        · exact absurd ⟨badge, bx, by', bz, bw, hce⟩ h
      have hunw0 : UnwCA ep (capA st s0 (cslotAddrA (caps[j.val]).2)) := by
        rw [← hc0]; exact ⟨badge, bx, by', bz, bw, hce⟩
      have hsu : SUnwA ep' (caps[j.val]).1 := (hep j.val hjl).1 hunw0
      obtain ⟨b2, b3, b4, b5, b6, hce2, -, hbg⟩ := UnwCA.capRelA hcr hunw0
      have hbb : b2 = badge := by
        have e := hce2.symm.trans ((capAtA_eq s0 _).trans (hc0.symm.trans hce))
        injection e with _ e2
      subst hbb
      have hkk : (wa 122#u64 j).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      have hn : bufferCptrIndex + j.val < 128 := by unfold bufferCptrIndex msgMaxLength; omega
      obtain ⟨σ2, hsw, ⟨um2, hσ2⟩, J2, T2, hO2, hk2, hc2⟩ := unwrap_stepA (L := L) B0 J1 T1 hk1 hc1
        hkk hn (hbal _ hn) (U1 _ hn) (hbF _ hkk) (hbC _ hkk) (hbA _ hkk) b2 (capEpBadge (caps[j.val]).1)
      have hσs : σ2 = setUm σ1 (storeMem σ1.machineState.underlyingMemory (bufAddr rb (bufferCptrIndex + j.val)) b2.bv) := by
        have e := hsw.symm.trans (storeWordOffs_eq σ1 rb _ (capEpBadge (caps[j.val]).1) (hbal _ hn) (U1 _ hn))
        have e' := congrArg Prod.fst e
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e'
        rw [e', hbg]
      obtain ⟨v, hv, hvb⟩ := shl_bvA (j := j) (by omega)
      simp only [buf_caps_eqA, bind_ok, buf_set_eq, hv, hj', WP.spec_ok]
      refine ⟨⟨by first | omega | (dsimp only; omega) | (simp only []; omega), σ2, G1, ⟨mi1.miLength, mi1.miExtraCaps, mi1.miCapsUnwrapped ||| ((1 : Data) <<< j.val),
        mi1.miLabel⟩, slots1, by rw [hσs]; exact hQ.store _ _ j b2 hj3 hq, unw_bit_ltA hu8 hj3, hlb, fun r hr => R r ?_, hl, hla, ?_, J2, T2, fun n h => ?_, fun k hk => ?_, hk2, hc2,
        ?_, fun k hk hjk => ?_⟩, by first | omega | (dsimp only; omega) | (simp only []; omega)⟩
      · rw [hdrop]
        rw [hj'1] at hr
        refine tcl_unwrapA hsu ?_ hr
        unfold setExtraBadge
        simp only [List.get_eq_getElem]
        rw [hsw]; exact Set.mem_singleton _
      · show (o1.caps_unwrapped ||| v).bv = _
        rw [← hcu, ← hvb]; rfl
      · rw [hσ2]; exact SInvXA.setUmA _ (SI1 n h)
      · rw [hσ2]; exact U1 k hk
      · rcases hD with h | ⟨hG, hOK, ⟨um, hσ1⟩, hs, hd, hd0⟩
        · exact Or.inl h
        · exact Or.inr ⟨hG, OSKeep.transA hOK hO2, ⟨um2, by rw [hσ2, hσ1]; rfl⟩, hs, hd, hd0⟩
      · rw [hj'1] at hjk
        rw [hO2.capA (hsO k hk)]
        exact hK k hk (by omega)
  · refine ⟨Nat.zero_le _, σ0, Z.G, mi0, sl0, hQ0, ho.2.2.2, rfl, fun r hr => hr, ho.1, ho.2.1, ho.2.2.1, B0.j, hT0, fun _ h => h,
      hbu, rfl, rfl, ?_, fun k hk _ => Or.inl rfl⟩
    rcases hd0 with ⟨h1, h2⟩ | ⟨D, h1, h2, -, p, hp1, hp, -⟩
    · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr ⟨rfl, OSKeep.reflA s0, ⟨σ0.machineState.underlyingMemory, rfl⟩, rfl, rfl, ?_⟩
      rw [h2]
      exact PlaceA.slot_ne0 hP (AbsSlotA.isSlot hP ⟨p, hp1, Or.inl hp⟩)

end

end
end Fl4ProofsA64.P3.Endp
