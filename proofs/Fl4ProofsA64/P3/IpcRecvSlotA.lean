/-
P3 (aarch64, Stage-3 `IpcExtraCapTransferA` R2 item 1): **FL4's `get_receive_slot` against l4v
`get_receive_slots`** (the concrete twin of `EpXferA.getReceiveSlots_oneA`).

* `RecvSlotRelA`: FL4's receive slot `d` against the spec's list: no slot is `0`, one slot `[x]` is the
  slot `cslotAddrA x` of `th`, which holds the null cap.
* `emptyOnFailure_errA` / `emptyOnFailure_okA`: `empty_on_failure` of a one-outcome computation.
* **`get_receive_slot_relA`**: at a `StateRelA`-related state with `SlotsValidA`, a nonzero receive buffer word
  whose words are the spec's buffer words (`EpStateRel.buf`), `get_receive_slot` returns `d`, the spec's
  `get_receive_slots t (Some rb)` has one outcome `sl` and keeps the state, and `RecvSlotRelA d sl`. The root
  lookup is `lookup_slot_refinesA`, the target `lookup_slot_for_cnode_op_refinesA false`, the cap
  `StateRelA.slot_capA`; a returned slot is nonzero by `PlaceA.slot_ne0`.

Case hypotheses only; no named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P3.CnodeCopyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

/-- FL4's receive slot against the spec's receive-slot list (module docstring). -/
def RecvSlotRelA (th : TypedHeapA) (kb : U64) (mem : U64 → U64) (d : U64) (sl : List CslotPtr) : Prop :=
  (sl = [] ∧ d = 0#u64) ∨ ∃ x, sl = [x] ∧ d = cslotAddrA x ∧ capAtA mem d = .Null ∧
    ∃ p, x.1 = specPtr p ∧ th p = some (.cnode x.2.length) ∧ ¬ IrqNodeA kb p

theorem emptyOnFailure_errA {α F : Type} {m : Fl4Spec.NonDetE (State Unit) F (List α)} {σ : State Unit} {e : F}
    (h : m.run σ = ({(.error e, σ)}, False)) : emptyOnFailure (Z := Unit) m σ = ({([], σ)}, False) := by
  unfold emptyOnFailure Fl4Spec.NonDetE.catch
  rw [nd_bind_one' h]
  rfl

theorem emptyOnFailure_okA {α F : Type} {m : Fl4Spec.NonDetE (State Unit) F (List α)} {σ : State Unit}
    {l : List α} (h : m.run σ = ({(.ok l, σ)}, False)) : emptyOnFailure (Z := Unit) m σ = ({(l, σ)}, False) := by
  unfold emptyOnFailure Fl4Spec.NonDetE.catch
  rw [nd_bind_one' h]
  rfl

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **FL4's `get_receive_slot` is l4v `get_receive_slots`** (module docstring). -/
theorem get_receive_slot_relA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (s : S) (σ : State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) {t : U64} (ht : th t = some .tcb)
    {buf : U64} {rb : Word} (hb0 : buf ≠ 0#u64) (hal : (bufAddr rb 0).toNat % 8 = 0)
    (hw : ∀ k : U64, k.val < 128 →
      (L.mem s (bufW buf k)).bv = loadWordAt σ.machineState.underlyingMemory (bufAddr rb k.val)) :
    ∃ d sl, ipc.get_receive_slot st s t buf = ok d ∧
      getReceiveSlots (Z := Unit) (specPtr t) (some rb) σ = ({(sl, σ)}, False) ∧
      RecvSlotRelA th kb (L.mem s) d sl := by
  have hal' : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0 := fun k hk => bufAddr_align hal k hk
  obtain ⟨c0, hc0, e0⟩ := spec_existsA Fl4ProofsA64.P0.Consts.msg.BUF_RECV_CNODE.spec
  obtain ⟨c1, hc1, e1⟩ := spec_existsA Fl4ProofsA64.P0.Consts.msg.BUF_RECV_INDEX.spec
  obtain ⟨c2, hc2, e2⟩ := spec_existsA Fl4ProofsA64.P0.Consts.msg.BUF_RECV_DEPTH.spec
  subst e0 e1 e2
  have h5 : loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125) = (L.mem s (bufW buf 125#u64)).bv :=
    (hw 125#u64 (by simp)).symm
  have h6 : loadWordAt σ.machineState.underlyingMemory (bufAddr rb 126) = (L.mem s (bufW buf 126#u64)).bv :=
    (hw 126#u64 (by simp)).symm
  have h7 : loadWordAt σ.machineState.underlyingMemory (bufAddr rb 127) = (L.mem s (bufW buf 127#u64)).bv :=
    (hw 127#u64 (by simp)).symm
  unfold ipc.get_receive_slot
  rw [if_neg hb0, hc0, bind_ok, buf_get_eqA, bind_ok, hc1, bind_ok, buf_get_eqA, bind_ok, hc2, bind_ok,
    buf_get_eqA, bind_ok]
  simp only [getReceiveSlots]
  rw [nd_bind_one (loadCapTransfer_eqA hal'), h5, h6, h7]
  simp only [← bufW_eq_bufWA]
  generalize L.mem s (bufW buf 125#u64) = w5
  generalize L.mem s (bufW buf 126#u64) = w6
  generalize L.mem s (bufW buf 127#u64) = w7
  try dsimp only
  obtain ⟨r0, hr0, e0, he0, hrel0⟩ := spec_existsA (lookup_slot_refinesA th s σ hR hV t ht w5)
  have he0' : (lookupSlotForThread (Z := Unit) (specPtr t) (dataToCptr w5.bv)).run σ = ({(e0, σ)}, False) := he0
  unfold cspace.lookup_cap
  rw [hr0, bind_ok]
  cases e0 with
  | error lf =>
    cases r0 with
    | Ok _ => exact hrel0.1.elim
    | Err lf' =>
      have h1 : (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5.bv)).run σ = ({(.error lf, σ)}, False) := by
        unfold lookupCap; exact run_bind_errorA he0' _
      have hu1 : (unifyFailure (Z := Unit) (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5.bv))).run σ =
          ({(.error (), σ)}, False) := by
        unfold unifyFailure; rw [run_handleE_errA h1]; rfl
      exact ⟨0#u64, [], by simp, emptyOnFailure_errA (run_bind_errorA hu1 _), Or.inl ⟨rfl, rfl⟩⟩
  | ok v =>
    obtain ⟨sl, rest⟩ := v
    cases r0 with
    | Err _ => exact hrel0.1.elim
    | Ok r1 =>
    obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel0
    obtain ⟨a, hca, hg⟩ := hR.slot_capA hp1 hp
    have hcv : CapValidA th (capAtA (L.mem s) (cslotAddrA sl)) := hV _ (AbsSlotA.isSlot hPl ⟨p, hp1, Or.inl hp⟩)
    have h1 : (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5.bv)).run σ = ({(.ok a, σ)}, False) := by
      unfold lookupCap; rw [run_bind_okA he0']; exact run_liftEA hg
    have hu1 : (unifyFailure (Z := Unit) (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5.bv))).run σ =
        ({(.ok a, σ)}, False) := run_handleE_okA h1
    simp only [bind_ok]
    rw [hsl, W7.R.ST.capA_eq, bind_ok]
    obtain ⟨r2, hr2, e1, he1, hrel1⟩ := spec_existsA (lookup_slot_for_cnode_op_refinesA th s σ hR hV false _ a hca
      hcv w6 w7)
    have he1' : (lookupTargetSlot (Z := Unit) a (dataToCptr w6.bv) (unat w7.bv)).run σ = ({(e1, σ)}, False) := he1
    unfold cspace.lookup_target_slot
    simp only [bind_ok]
    first | rw [hr2] | rw [← capAtA_eq, hr2] | rw [capAtA_eq] at hr2; rw [hr2]
    simp only [bind_ok]
    cases e1 with
    | error e' =>
      cases r2 with
      | Ok _ => exact hrel1.elim
      | Err _ =>
        have hu2 : (unifyFailure (Z := Unit) (lookupTargetSlot (Z := Unit) a (dataToCptr w6.bv) (unat w7.bv))).run σ =
            ({(.error (), σ)}, False) := by
          unfold unifyFailure; rw [run_handleE_errA he1']; rfl
        exact ⟨0#u64, [], by simp, emptyOnFailure_errA ((run_bind_okA hu1 _).trans (run_bind_errorA hu2 _)),
          Or.inl ⟨rfl, rfl⟩⟩
    | ok sl2 =>
      cases r2 with
      | Err _ => exact hrel1.elim
      | Ok d =>
        obtain ⟨hd, p2, h21, h22, hcr⟩ := hrel1
        subst hd
        obtain ⟨a2, hca2, hg2⟩ := hR.slot_capA h21 h22
        have hu2 : (unifyFailure (Z := Unit) (lookupTargetSlot (Z := Unit) a (dataToCptr w6.bv) (unat w7.bv))).run σ =
            ({(.ok sl2, σ)}, False) := run_handleE_okA he1'
        simp only [bind_ok, W7.R.ST.capA_eq]
        by_cases hn : capAtA (L.mem s) (cslotAddrA sl2) = .Null
        · have ha2 : a2 = .nullCap := by
            have h := hca2.2; rw [hn] at h; exact h.symm
          rw [← capAtA_eq, hn, cap_is_null_nullA, bind_ok, if_pos rfl]
          refine ⟨_, [sl2], rfl, emptyOnFailure_okA (((run_bind_okA hu1 _).trans ((run_bind_okA hu2 _).trans
            (run_bind_okA (run_liftEA hg2) _))).trans ?_), Or.inr ⟨sl2, rfl, rfl, hn, p2, h21, h22,
            noIrq_of_cnRefA hPl hV hcv hcr⟩⟩
          rw [ha2]
          simp only [Fl4Spec.NonDetE.whenE, ne_eq, not_true_eq_false, ↓reduceIte]
          exact (run_bind_okA (show (pure () : Fl4Spec.NonDetE (State Unit) Unit Unit).run σ =
            ({(.ok (), σ)}, False) from rfl) _).trans rfl
        · have ha2 : a2 ≠ .nullCap := hca2.ne_null hn
          rw [← capAtA_eq, cap_is_null_neA hn, bind_ok, if_neg (by simp)]
          refine ⟨0#u64, [], rfl, emptyOnFailure_errA (e := ()) (((run_bind_okA hu1 _).trans ((run_bind_okA hu2 _).trans
            (run_bind_okA (run_liftEA hg2) _))).trans ?_), Or.inl ⟨rfl, rfl⟩⟩
          simp only [Fl4Spec.NonDetE.whenE, ne_eq, ha2, not_false_eq_true, ↓reduceIte]
          exact run_bind_errorA (run_throwErrorA _ σ) _

end
end Fl4ProofsA64.P3.Endp
