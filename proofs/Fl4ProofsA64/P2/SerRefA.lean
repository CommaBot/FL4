/-
# P2 (sync, Track D-c S1+S2): **the serial obligation on one execution** (`ExecPARSer`)

`hSer` / `hSerB` of `MdbWireRA`, `BufWireRA` and `WireRLA` range over every execution from the start. The gate model
runs an arbitrary program as a serial entry (`Serial.Step.take p`), so they may be unsatisfiable (read from the
definitions; not proved either way). Here the obligation sits on the steps of the execution at hand:

* **`SerKeep st K K' m m'`**: store states carry `m`'s and `m'`'s slot and IPC-buffer words, and P1's `MdbS` and S1A's
  `BufU` are kept from the first to the second; **`SerRefP1`**: every sequential run of a program has one;
* **`ExecPARSer`**: an `ExecPAR` whose every serial-entry step is a `SerKeep` (**[J]**, a premise of the step, beside
  `Fl4StepPA.ser`);
* **`serializable_ser`** / **`serializable_fl4_localVPL_ser`**: `BufSH` of the memory and `MdbSH` of the history along
  it, with no `hSer` / `hSerB`;
* **`w1_ser_nonvacuous`**: from `w1`, an execution of `ExecPARSer` whose serial program really writes (one 8-aligned
  word `a` of the user image; Wave 33: the store keeps only aligned words, so `a` is `Aligned`; **`w1_ser_nonvacuous_IM`** is
  the instance at `a = bwv IMb`). It shows only that `SerRefP1` and `ExecPARSer` are inhabited: **the program is not a kernel entry**.

Not proved: `SerKeep` for any kernel entry.
-/
import Fl4ProofsA64.P2.WireRLA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P1.W7.R.ST (MdbS)
open Fl4ProofsA64.P2.OwnMap (KLayout)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP ownP)
open Fl4ProofsA64.P2.E2EPA (ROKP MapsPA Fl4StepPA PathsPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR exec_safeRunPAR)
open Fl4Proofs.P2.Serial (Cfg Step StepR Init ArmInv Prog Run NoLoc hwCfg inv_init)

local notation "wa" => core.num.U64.wrapping_add

section ref
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **A P1 step between two word memories.** -/
structure SerKeep (K K' : KLayout) (m m' : U64 → U64) : Prop where
  step : ∃ v v' : S,
    (∀ b, Aligned b → SlotWd K b → L.mem v b = m b) ∧ (∀ b, BufWd K b → L.mem v b = m b) ∧
    (∀ b, Aligned b → SlotWd K' b → L.mem v' b = m' b) ∧ (∀ b, BufWd K' b → L.mem v' b = m' b) ∧
    (MdbS st K.slots v → MdbS st K'.slots v') ∧
    (BufU st K.heap.tcbs K.user v → BufU st K'.heap.tcbs K'.user v')

/-- **The program `p` refines a P1 step from `m`.** -/
def SerRefP1 (K K' : KLayout) (p : Prog U64 U64 U64) (m : U64 → U64) : Prop :=
  ∀ m', Run p m m' → SerKeep st K K' m m'

/-- **An `ExecPAR` whose serial entries are P1 steps** (`ExecPAR` with `SerKeep` [J] at every serial-entry step). -/
inductive ExecPARSer (Q : KLayoutP → (U64 → U64) → Prop) {J : Type} (LP : PathsPA J) (s0 : Cfg U64 U64 U64 U64)
    (K0 : KLayoutP) : Cfg U64 U64 U64 U64 → KLayoutP → Prop
  | refl : ExecPARSer Q LP s0 K0 s0 K0
  | step {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64} :
      ExecPARSer Q LP s0 K0 s K → StepR (· ∈ K.user) s c s' → Fl4StepPA Q LP s K c s' K' →
      (E2E.SerStep s c → SerKeep st K.toKLayout K'.toKLayout s.mem s'.mem) → ExecPARSer Q LP s0 K0 s' K'
  | hw {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {v a x : U64} :
      ExecPARSer Q LP s0 K0 s K → E2EPA.HwStepPA K s v a x → ExecPARSer Q LP s0 K0 (hwCfg s a x) K

variable {st}

theorem ExecPARSer.toExec {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J}
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} (h : ExecPARSer st Q LP s0 K0 s K) : ExecPAR Q LP s0 K0 s K := by
  induction h with
  | refl => exact .refl
  | step _ hst hS _ ih => exact .step ih hst hS
  | hw _ hh ih => exact .hw ih hh

/-- `MdbS` moves between states with the same slot words. -/
theorem mdbS_of_slotWd {K : KLayout} (V : VmLayA K) {v0 v : S}
    (h : ∀ b, Aligned b → SlotWd K b → L.mem v b = L.mem v0 b) (hM : MdbS st K.slots v0) : MdbS st K.slots v := by
  refine hM.keep fun y hy => ?_
  have hf := V.slotf y hy
  have h8 := V.slot8 y hy
  have wd : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem v (wa y o) = L.mem v0 (wa y o) := fun o ho h8o => by
    have e := slot_word_val hf ho
    exact h _ (by unfold Aligned; omega) ⟨y, V.slotw y hy _ ⟨by omega, by omega⟩⟩
  have e0 : wa y 0#u64 = y := by
    apply UScalar.eq_of_val_eq
    rw [slot_word_val hf (by simp)]; simp
  have w0 := wd 0#u64 (by simp) (by simp)
  rw [e0] at w0
  exact ⟨w0, wd 8#u64 (by simp) (by simp), wd 16#u64 (by simp) (by simp), wd 24#u64 (by simp) (by simp)⟩

theorem SerKeep.mdbSH {K K' : KLayout} {m m' : U64 → U64} (V : VmLayA K) (h : SerKeep st K K' m m')
    (hM : MdbSH st K m) : MdbSH st K' m' := by
  obtain ⟨v, v', hs, -, hs', -, hk, -⟩ := h.step
  obtain ⟨v0, hv0, hM0⟩ := hM
  exact ⟨v', hs', hk (mdbS_of_slotWd V (fun b ha hb => (hs b ha hb).trans (hv0 b ha hb).symm) hM0)⟩

theorem SerKeep.bufSH {K K' : KLayout} {m m' : U64 → U64} (h : SerKeep st K K' m m') (hB : BufSH st K m) :
    BufSH st K' m' := by
  obtain ⟨v, v', -, hb, -, hb', -, hk⟩ := h.step
  exact ⟨v', hb', hk (bufU_of_sh hB hb)⟩

/-- **The wiring invariant `WireIU` and `BufSH` along an `ExecPARSer`** (the induction of `serializable_ser`). -/
theorem wireIU_execSer {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J}
    (hF : WireFam st Q LP) (hV : ∀ K e, Q K e → VmLayA K.toKLayout) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hMd0 : MdbSH st K0.toKLayout s0.mem) (hBu0 : BufSH st K0.toKLayout s0.mem)
    (h : ExecPARSer st Q LP s0 K0 s K) :
    BufSH st K.toKLayout s.mem ∧ ∃ H R, WireIU st Q LP s0.mem s K H R := by
    induction h with
    | refl =>
      exact ⟨hBu0, s0.mem, fun _ => none, ⟨inv_init h0, fun _ _ h => by cases h⟩, hMd0,
        fun d _ _ _ hd _ => absurd (by rw [hd]; trivial) (h0.2 d), (fun _ _ h => by cases h),
        fun _ _ h => by cases h⟩
    | @step s s' K K' c hp hst hS hk ih =>
      obtain ⟨hB, H, R, hW⟩ := ih
      obtain ⟨hr, hSI, hA, hK, hM, hep⟩ := exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 hp.toExec
      obtain ⟨e, hq, -⟩ := id hep
      refine ⟨?_, wire_stepR hF hSI hA hK hM hep hW hst hS fun hs hm => (hk hs).mdbSH (hV _ _ hq) hm⟩
      by_cases hs : E2E.SerStep s c
      · exact (hk hs).bufSH hB
      · cases hst with
        | step hst =>
          have hKK := hS.keep hs
          subst hKK
          exact bufSH_step hK.1 (hV _ _ hq) hM (Fl4Proofs.P2.Serial.allowed_of_sinvW hSI c) hst hs hB
        | rdsW _ _ _ _ _ => rw [hS.keep hs]; exact hB
        | rdsC _ _ _ _ _ => rw [hS.keep hs]; exact hB
    | hw hp hh ih =>
      obtain ⟨hB, H, R, hW⟩ := ih
      obtain ⟨-, -, -, hK, hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 hp.toExec
      exact ⟨bufSH_hw hK (hV _ _ hq) hM hh hB, _, _, wire_hwR hK hM hW hh⟩

/-- **`BufSH` of the memory and `MdbSH` of the history along an `ExecPARSer`.** -/
theorem serializable_ser {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J}
    (hF : WireFam st Q LP) (hV : ∀ K e, Q K e → VmLayA K.toKLayout) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hMd0 : MdbSH st K0.toKLayout s0.mem) (hBu0 : BufSH st K0.toKLayout s0.mem)
    (h : ExecPARSer st Q LP s0 K0 s K) :
    BufSH st K.toKLayout s.mem ∧
      ∃ H R, SerialRU.InvRU (UK K) s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) := by
  obtain ⟨hB, H, R, hW⟩ := wireIU_execSer hF hV h0 hA0 hK0 hM0 hQ0 hMd0 hBu0 h
  exact ⟨hB, H, R, hW.inv, hW.mdb, fun hn => funext fun x =>
    (hW.inv.inv.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn d)).symm⟩

/-- **`serializable_ser` for the top family `fl4LocPBL`.** -/
theorem serializable_fl4_localVPL_ser {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem)
    (hM0 : MapsPA K0 s0) (hMd0 : MdbSH st K0.toKLayout s0.mem) (hBu0 : BufSH st K0.toKLayout s0.mem)
    (h : ExecPARSer st (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) :
    BufSH st K.toKLayout s.mem ∧
      ∃ H R, SerialRU.InvRU (UK K) s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_ser (fl4LocPBL_wire st ar hA hm) (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0 hMd0 hBu0 h

end ref

/-! ## Non-vacuity at `w1` (a program that is no kernel entry) -/

section wit
open Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEpP (w1KP w1_epochAP)
open Fl4ProofsA64.P2.BufBootRA (w1_bufSH)
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- Writing a word of the user image of `w1` is `w1` at the updated image contents. -/
theorem w1M_upd (P : BootLay1 kb ib nc) {a : U64} (h1 : IMb ≤ a.val) (h2 : a.val < IMb + 4096) (v : U64) :
    Function.update (w1M kb ib nc r now mt sl uw) a v = w1M kb ib nc r now mt sl (Function.update uw a v) := by
  funext b
  by_cases e : b = a
  · subst e
    rw [Function.update_self, w1M_im P h1 h2, Function.update_self]
  · rw [Function.update_of_ne e]
    simp only [w1M, rootW, Function.update_of_ne e]

set_option maxRecDepth 20000 in
/-- **`ExecPARSer` from `w1` with a serial entry that writes** (module docstring): core 0 takes the gate, scans itself,
drains and runs `wr a v` on the user image. -/
theorem w1_ser_nonvacuous (P : BootLay1 kb ib nc) {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar}
    {hm : E2E.MasksWr bst} {a : U64} (h1 : IMb ≤ a.val) (h2 : a.val < IMb + 4096) (h8 : Aligned a) :
    ∃ (s0 s : Cfg U64 U64 U64 U64) (K : KLayoutP) (p : Prog U64 U64 U64),
      Init s0 ∧ ArmInv s0 ∧ s0.mem = (w1S kb ib nc r now mt sl uw).m ∧ MapsPA (w1KP kb ib nc r now mt sl uw) s0 ∧
      SerRefP1 bst (w1KP kb ib nc r now mt sl uw).toKLayout K.toKLayout p s0.mem ∧
      ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K ∧
      s.log = [p] ∧ s.mem a ≠ s0.mem a := by
  let v : U64 := if uw a = 0#u64 then 1#u64 else 0#u64
  have hv : v ≠ uw a := by
    by_cases e : uw a = 0#u64
    · simp only [v, if_pos e]; rw [e]; decide
    · simp only [v, if_neg e]; exact Ne.symm e
  let K0 := w1KP kb ib nc r now mt sl uw
  let K1 := w1KP kb ib nc r now mt sl (Function.update uw a v)
  let m0 := (w1S kb ib nc r now mt sl uw).m
  let m1 := (w1S kb ib nc r now mt sl (Function.update uw a v)).m
  let p : Prog U64 U64 U64 := .wr a v .done
  have hup : Function.update m0 a v = m1 := by
    funext b
    by_cases e : b = a
    · subst e
      rw [Function.update_self]
      show v = (w1S kb ib nc r now mt sl (Function.update uw b v)).m b
      rw [w1S_m h8, w1M_im P h1 h2, Function.update_self]
    · rw [Function.update_of_ne e]
      by_cases hb : Aligned b
      · show (w1S kb ib nc r now mt sl uw).m b = (w1S kb ib nc r now mt sl (Function.update uw a v)).m b
        rw [w1S_m hb, w1S_m hb]
        have := congrFun (w1M_upd (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h1 h2 v) b
        rw [Function.update_of_ne e] at this
        exact this
      · exact (BS.m_un _ hb).trans (BS.m_un _ hb).symm
  have keep : SerKeep bst K0.toKLayout K1.toKLayout m0 m1 :=
    ⟨w1S kb ib nc r now mt sl uw, w1S kb ib nc r now mt sl (Function.update uw a v), fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ => (w1_mdbST (r := r) (now := now) (mt := mt) (sl := sl) (uw := Function.update uw a v) P).mdbS,
      fun _ => bufU_of_sh (w1_bufSH P) fun _ _ => rfl⟩
  have href : SerRefP1 bst K0.toKLayout K1.toKLayout p m0 := by
    intro m' hr
    cases (show Run (.wr a v .done) m0 m' from hr) with
    | wr hr => cases hr; rw [hup]; exact keep
  let s0 : Cfg U64 U64 U64 U64 :=
    { mem := m0, gate := .opn, holder := none, seen := ∅, lk := fun _ => none, ph := fun _ => .idle,
      own := ownP K0, cls := OwnMap.cls K0.toKLayout, ko := OwnMap.ko K0.toKLayout m0, log := [] }
  let s1 : Cfg U64 U64 U64 U64 :=
    { s0 with holder := some 0#u64, seen := ∅, ph := Function.update s0.ph 0#u64 (.ser p), gate := .draining }
  let s2 : Cfg U64 U64 U64 U64 := { s1 with seen := insert 0#u64 s1.seen }
  let s3 : Cfg U64 U64 U64 U64 := { s2 with gate := .closed }
  let s4 : Cfg U64 U64 U64 U64 :=
    { s3 with mem := m1, holder := none, ph := Function.update s3.ph 0#u64 .idle, gate := .opn,
              log := s3.log ++ [p], own := ownP K1, cls := OwnMap.cls K1.toKLayout, ko := OwnMap.ko K1.toKLayout m1 }
  have hph : s1.ph 0#u64 = .ser p := by simp [s1]
  have t1 : Step s0 0#u64 s1 := .take p rfl rfl
  have t2 : Step s1 0#u64 s2 := .scan 0#u64 rfl rfl (by rw [hph]; exact id)
  have t3 : Step s2 0#u64 s3 := .drain rfl rfl fun d => by
    by_cases e : d = 0#u64
    · exact Or.inl (e ▸ Set.mem_insert _ _)
    · exact Or.inr (by simp [s2, s1, s0, e])
  have t4 : Step s3 0#u64 s4 :=
    .serial false (ownP K1) (OwnMap.cls K1.toKLayout) (OwnMap.ko K1.toKLayout m1) rfl rfl hph
      (hup ▸ Run.wr (Run.done _))
  have quiet : ∀ {s s' : Cfg U64 U64 U64 U64}, (∀ q, s'.ph 0#u64 ≠ .arm q) → (∀ q k W, s.ph 0#u64 ≠ .loc q k W) →
      ¬ E2E.SerStep s 0#u64 → Fl4StepPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s K0 0#u64 s' K0 :=
    fun ha hl hs => ⟨fun q h => absurd h (ha q), fun q k W h => absurd h (hl q _ W), fun h => absurd h hs, fun _ => rfl⟩
  have n0 : ¬ E2E.SerStep s0 0#u64 := fun h => by cases h.1
  have n1 : ¬ E2E.SerStep s1 0#u64 := fun h => by cases h.1
  have n2 : ¬ E2E.SerStep s2 0#u64 := fun h => by cases h.1
  have idle : ∀ q k W, s0.ph 0#u64 ≠ .loc q k W := fun _ _ _ h => by cases h
  have ser : ∀ q k W, s1.ph 0#u64 ≠ .loc q k W := fun _ _ _ h => by rw [hph] at h; cases h
  have arm : ∀ q, s1.ph 0#u64 ≠ .arm q := fun _ h => by rw [hph] at h; cases h
  have x1 : ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 K0 s1 K0 :=
    .step .refl (.step t1) (quiet arm idle n0) fun h => absurd h n0
  have x2 : ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 K0 s2 K0 :=
    .step x1 (.step t2) (quiet arm ser n1) fun h => absurd h n1
  have x3 : ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 K0 s3 K0 :=
    .step x2 (.step t3) (quiet arm ser n2) fun h => absurd h n2
  have hep : EpochAP bst K1 m1 := w1_epochAP P
  have h4 : s4.ph 0#u64 = .idle := by simp [s4]
  have f4 : Fl4StepPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s3 K0 0#u64 s4 K1 :=
    ⟨(fun _ h => by rw [h4] at h; cases h), fun q _ W h => absurd h (ser q _ W),
      fun _ => ⟨hep.rok, ⟨rfl, rfl, rfl⟩, hep⟩, fun h => absurd ⟨rfl, rfl⟩ h⟩
  refine ⟨s0, s4, K1, p, ⟨rfl, fun _ h => h⟩, (fun _ _ h => by cases h), rfl, ⟨rfl, rfl, rfl⟩, href,
    .step x3 (.step t4) f4 fun _ => keep, rfl, ?_⟩
  show m1 a ≠ m0 a
  rw [← hup, Function.update_self]
  show v ≠ (w1S kb ib nc r now mt sl uw).m a
  rw [w1S_m h8, w1M_im P h1 h2]
  exact hv

/-- **`w1_ser_nonvacuous` at a concrete word**: `a = bwv IMb`, the first (8-aligned) word of the user image. The theorem
speaks of 8-aligned `a` in the user image only (an unaligned word is 0 in the store, so no write there changes the memory);
this instance shows the aligned hypothesis is satisfiable. -/
theorem w1_ser_nonvacuous_IM (P : BootLay1 kb ib nc) {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar}
    {hm : E2E.MasksWr bst} :
    ∃ (s0 s : Cfg U64 U64 U64 U64) (K : KLayoutP) (p : Prog U64 U64 U64),
      Init s0 ∧ ArmInv s0 ∧ s0.mem = (w1S kb ib nc r now mt sl uw).m ∧ MapsPA (w1KP kb ib nc r now mt sl uw) s0 ∧
      SerRefP1 bst (w1KP kb ib nc r now mt sl uw).toKLayout K.toKLayout p s0.mem ∧
      ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K ∧
      s.log = [p] ∧ s.mem (bwv IMb) ≠ s0.mem (bwv IMb) := by
  have hv : (bwv IMb).val = IMb := BootWit.wv (by norm_num)
  exact w1_ser_nonvacuous P (a := bwv IMb) (by rw [hv]) (by rw [hv]; norm_num)
    (by show (bwv IMb).val % 8 = 0; rw [hv])

end wit

end Fl4ProofsA64.P2.E2EVA
