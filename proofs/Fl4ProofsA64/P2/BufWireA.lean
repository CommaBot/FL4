/-
# P2 (sync, gen 5): **the IPC-buffer placement `BufU` along an AArch64 execution** (DESIGN §9 item 4, Half 1 (e))

The PageMap and Delete-with-PTE starts (`pmSlotP_startAt`, `delSlotP_startAt`, `P2/E2EPStartA.lean`) take the [J]
start fact `BufU` (`P2/E2EPTopA.lean`): every thread's IPC buffer, as `lookup_ipc_buffer` finds it, lies in the user
words. `lookup_ipc_buffer` of a thread `t` reads three words (P1's `IbSame`): the two cap words of `t`'s buffer cap
slot (TCB offsets 64 and 72) and `t`'s `IPC_BUFFER` word (3512), the words **`BufWd`**. Under `ownP` all of them are
the gate's: the buffer cap slot is a TCB slot (rule 2: the cap words of a TCB slot are the gate's), and `IPC_BUFFER`
is a `GateField` (**`ownP_bufWd`**). Serial's `Allowed` lets a local path write only a word whose owner it holds, and a
hardware write is to a `lock` word (`HwWr.own`). So none of the eleven local paths of `fl4LocPB`, and no hardware
step, writes a `BufWd` word: only serial entries change them. This is the P2-side framing of `bufU` across all the
local paths, at the level of Serial's steps (no per-path lemma is needed).

* **`BufSH st K m`**: some state of the store has `m`'s `BufWd` words and `BufU` at `K`.
* **`bufSH_step`** (a step that is no serial entry keeps `BufSH` of the memory), **`bufSH_hw`** (a hardware step),
  **`bufSH_exec`** (induction over `ExecPA`; serial entries by the hypothesis `hSerB`).
* **`bufU_of_sh`**: `BufSH` of a memory gives `BufU` at every state agreeing with it on the aligned kernel words,
  so at every start of a slot (**`bufU_start`**).
* **`serializable_fl4_localVP_buf`**: `bufSH_exec` for `fl4LocPB`. **`pmSlotP_startAtB`** / **`delSlotP_startAtB`**:
  the two PTE starts in an execution, their `BufU` from `BufSH` of the memory.
* Layout helpers: `EpochA.vmLay` (the epoch's `VmLayA` at its user set), **`ownP_of_slot`**, **`ownP_of_tcb`**
  (`ownP` at a slot or non-guest TCB word is `own`'s owner), `bufWd_reg`, `bufWd_nu`.

Hypothesis `hSerB` of `bufSH_exec` / `serializable_fl4_localVP_buf` (serial entries keep `BufSH`): the `bufU` half
of the ruled serial-entry hypothesis `hSer` (Architect 16:45Z / 18:13Z: serial-kernel P1 / S1A work); the S1A / Boot
witness of `BufSH` at the start is those lines'. Otherwise no premise: no [J], [P] or [W]. New module; no existing
statement changes.
-/
import Fl4ProofsA64.P2.MdbWirePDA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (KLayout region own InW TcbSlot slotOwner tcbOwner GateField)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV GuestOff FpOff)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP ownP ownP_off)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA MapsPA GateEpPA Fl4StepPA HwStepPA ExecPA StartAtEP exec_safeRunPA)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv Held hwCfg xsafeRun_greach allowed_of_sinv)
open Fl4ProofsA64.P2.E2EP (PmQF PmEx PmRoot)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section
open Classical

/-! ## Layout -/

section lay
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The epoch's `VmLayA`** at its user set (`vxLay_Ub`). -/
theorem EpochA.vmLay {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) : VmLayA K.toKLayout := by
  obtain ⟨σ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, rfl, E, P, W, hcs, hn, -, -⟩ := h
  exact (S1b.vxLay_Ub E P W hcs hn m).base

theorem EpochAP.vmLay {K : KLayoutP} {e : U64 → U64} (h : EpochAP st K e) : VmLayA K.toKLayout :=
  EpochA.vmLay h.1

end lay

section own
variable {K : KLayoutP}

/-- **`ownP` at a slot word** is `own`'s slot owner (a slot word is no PTE word, no VCPU word, no TCB word). -/
theorem ownP_of_slot (hK : RegionOKP K) {m : U64 → U64} {b q : U64} (hr : region K.toKLayout b = .slot q) :
    ownP K m b = slotOwner K.toKLayout m q (b.val - q.val) := by
  have hnp : b ∉ K.ptes := fun h => by
    have h' := hK.none _ h
    rw [hr] at h'
    cases h'
  rw [ownP_off hnp]
  unfold OwnMapV.ownV
  rw [dif_neg fun ⟨v, hv⟩ => by have h' := hK.base.none v b hv; rw [hr] at h'; cases h']
  unfold OwnMapV.ownT
  simp only [hr, own]

/-- **`ownP` at a TCB word off the rule-8 offsets** is `own`'s TCB owner. -/
theorem ownP_of_tcb (hK : RegionOKP K) {m : U64 → U64} {b t : U64} (hr : region K.toKLayout b = .tcb t)
    (hg : ¬ GuestOff (b.val - t.val)) : ownP K m b = tcbOwner m t (b.val - t.val) := by
  have hnp : b ∉ K.ptes := fun h => by
    have h' := hK.none _ h
    rw [hr] at h'
    cases h'
  rw [ownP_off hnp]
  unfold OwnMapV.ownV
  rw [dif_neg (OwnMapV.not_vcpu_of_tcb hK.base hr), OwnMapV.ownT_tcb hr, if_neg fun h => hg h.2]
  simp only [own, hr]

end own

/-! ## The words `lookup_ipc_buffer` reads -/

section buf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The `lookup_ipc_buffer` words of the layout's threads** (module docstring): of each TCB `t`, its buffer cap
slot's two cap words (`t + 64`, `t + 72`) and its `IPC_BUFFER` word (`t + 3512`). -/
def BufWd (K : KLayout) (b : U64) : Prop :=
  ∃ t, K.heap t = some .tcb ∧ (b = wa t 64#u64 ∨ b = wa t 72#u64 ∨ b = wa t 3512#u64)

variable (st) in
/-- **`BufU` of a word memory** (module docstring): a state of the store with `m`'s `BufWd` words has `BufU`. -/
def BufSH (K : KLayout) (m : U64 → U64) : Prop :=
  ∃ v : S, (∀ b, BufWd K b → L.mem v b = m b) ∧ BufU st K.heap.tcbs K.user v

/-- **`BufU` at a state with the memory's `BufWd` words** (`lookup_ipc_buffer_same`). -/
theorem bufU_of_sh {K : KLayout} {m : U64 → U64} (h : BufSH st K m) {σ : S} (hσ : ∀ b, BufWd K b → L.mem σ b = m b) :
    BufU st K.heap.tcbs K.user σ := by
  obtain ⟨v, hv, hB⟩ := h
  intro t ht
  have ag : ∀ b, BufWd K b → L.mem σ b = L.mem v b := fun b hb => (hσ b hb).trans (hv b hb).symm
  have e : msg.lookup_ipc_buffer st σ true t = msg.lookup_ipc_buffer st v true t :=
    lookup_ipc_buffer_same (st := st)
      ⟨ag _ ⟨t, ht, Or.inr (Or.inr rfl)⟩, by rw [sbWordA_eq]; exact ag _ ⟨t, ht, Or.inl rfl⟩,
        by rw [sbWordA8_eq]; exact ag _ ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
  rw [e]
  exact hB t ht

/-- **Where a `BufWd` word lies**: aligned, and either the thread's `IPC_BUFFER` (TCB offset 3512) or a cap word
(offset below 16) of the thread's buffer cap slot, a TCB slot. -/
theorem bufWd_reg {K : KLayout} (V : VmLayA K) {b : U64} (hb : BufWd K b) :
    Aligned b ∧ ((∃ t, region K b = .tcb t ∧ b.val - t.val = 3512) ∨
      (∃ q, region K b = .slot q ∧ TcbSlot K q ∧ b.val - q.val < 16)) := by
  obtain ⟨t, ht, hb⟩ := hb
  have hT := V.tcbA t ht
  have hq := V.tslot t ht layout.tcb.SLOT_BUFFER (sbWordA t) (by simp [obj.Tcb.slot, lift, sbWordA])
    (by simp [layout.tcb.SLOT_BUFFER])
  have q64 : (sbWordA t).val = t.val + 64 := by rw [sbWordA_eq, field_val hT (K := 64#u64) (by simp)]; simp
  rcases hb with rfl | rfl | rfl
  · have v : (wa t 64#u64).val = t.val + 64 := by rw [field_val hT (K := 64#u64) (by simp)]; simp
    refine ⟨field_aligned hT (by simp) (by simp), Or.inr ⟨sbWordA t, ?_, hq.2, ?_⟩⟩
    · exact V.slotw _ hq.1 _ ⟨by omega, by omega⟩
    · omega
  · have v : (wa t 72#u64).val = t.val + 72 := by rw [field_val hT (K := 72#u64) (by simp)]; simp
    refine ⟨field_aligned hT (by simp) (by simp), Or.inr ⟨sbWordA t, ?_, hq.2, ?_⟩⟩
    · exact V.slotw _ hq.1 _ ⟨by omega, by omega⟩
    · omega
  · have v : (wa t 3512#u64).val = t.val + 3512 := by rw [field_val hT (K := 3512#u64) (by simp)]; simp
    exact ⟨field_aligned hT (by simp) (by simp), Or.inl ⟨t, V.tcbw t ht 3512#u64 (by simp) (by simp), by omega⟩⟩

/-- A `BufWd` word is no user word. -/
theorem bufWd_nu {K : KLayout} (V : VmLayA K) {b : U64} (hb : BufWd K b) : b ∉ K.user := by
  intro hu
  have e := (V.user b hu).1
  rcases (bufWd_reg V hb).2 with ⟨t, hr, -⟩ | ⟨q, hr, -⟩ <;> rw [hr] at e <;> cases e

/-- **Every `BufWd` word is the gate's under `ownP`** (rule 2 for the TCB slot's cap words, `GateField` for
`IPC_BUFFER`), whatever the memory. -/
theorem ownP_bufWd {K : KLayoutP} (hK : RegionOKP K) (V : VmLayA K.toKLayout) {b : U64} (hb : BufWd K.toKLayout b)
    (m : U64 → U64) : ownP K m b = .gate := by
  rcases (bufWd_reg V hb).2 with ⟨t, hr, hd⟩ | ⟨q, hr, hT, hd⟩
  · rw [ownP_of_tcb hK hr (by unfold GuestOff FpOff; omega), hd]
    unfold tcbOwner
    rw [if_pos (by unfold GateField; omega)]
  · rw [ownP_of_slot hK hr]
    unfold slotOwner
    rw [if_neg (by omega), if_pos hT]

/-- `BufU` at a state agreeing with `m` on the aligned kernel words, from `BufSH` of `m`. -/
theorem bufU_start {K : KLayout} (V : VmLayA K) {m : U64 → U64} (h : BufSH st K m) {σ : S}
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = m x) : BufU st K.heap.tcbs K.user σ :=
  bufU_of_sh h fun b hb => hμ b (bufWd_reg V hb).1 (bufWd_nu V hb)

end buf

/-! ## Along an execution -/

section wire
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}

/-- **A core step that is no serial entry keeps `BufSH` of the memory**: a local write is to a word the core holds
(`Allowed`), never the gate's. -/
theorem bufSH_step {K : KLayoutP} (hK : RegionOKP K) (V : VmLayA K.toKLayout) {s s' : Cfg U64 U64 U64 U64}
    {c : U64} (hM : MapsPA K s) (hal : Fl4Proofs.P2.Serial.Allowed s c) (hst : Step s c s')
    (hs : ¬ E2E.SerStep s c) (hB : BufSH st K.toKLayout s.mem) : BufSH st K.toKLayout s'.mem := by
  cases hst with
  | @wr p0 a v k W hc =>
    simp only [Fl4Proofs.P2.Serial.Allowed, hc] at hal
    obtain ⟨hh, -, -⟩ := hal
    obtain ⟨u, hu, hBu⟩ := hB
    refine ⟨u, fun b hb => ?_, hBu⟩
    have hne : b ≠ a := by
      rintro rfl
      rw [hM.own, ownP_bufWd hK V hb] at hh
      exact hh
    show L.mem u b = Function.update s.mem a v b
    rw [Function.update_of_ne hne, hu b hb]
  | serial _ _ _ _ hh hg _ _ => exact absurd ⟨hg, hh⟩ hs
  | arm => exact hB
  | enter => exact hB
  | back => exact hB
  | rd => exact hB
  | rds => exact hB
  | rdc => exact hB
  | start => exact hB
  | lock => exact hB
  | leave => exact hB
  | take => exact hB
  | scan => exact hB
  | drain => exact hB

/-- **A hardware step keeps `BufSH` of the memory**: its word is a `lock` word (`HwWr.own`). -/
theorem bufSH_hw {K : KLayoutP} (hK : ROKP K) (V : VmLayA K.toKLayout) {s : Cfg U64 U64 U64 U64} {v a x : U64}
    (hM : MapsPA K s) (h : HwStepPA K s v a x) (hB : BufSH st K.toKLayout s.mem) :
    BufSH st K.toKLayout (hwCfg s a x).mem := by
  have hw := h.hwWr hK hM
  obtain ⟨u, hu, hBu⟩ := hB
  refine ⟨u, fun b hb => ?_, hBu⟩
  have hne : b ≠ a := by
    rintro rfl
    have e := hw.own
    rw [hM.own, ownP_bufWd hK.1 V hb] at e
    cases e
  show L.mem u b = Function.update s.mem a x b
  rw [Function.update_of_ne hne, hu b hb]

/-- **`BufSH` of the memory along an execution** (module docstring), given it at the start and `hSerB` (serial
entries keep it). -/
theorem bufSH_exec (hV : ∀ K e, Q K e → VmLayA K.toKLayout) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hB0 : BufSH st K0.toKLayout s0.mem)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}, ExecPA Q LP s0 K0 s K → Step s c s' →
      Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c → BufSH st K.toKLayout s.mem → BufSH st K'.toKLayout s'.mem)
    (h : ExecPA Q LP s0 K0 s K) : BufSH st K.toKLayout s.mem := by
  induction h with
  | refl => exact hB0
  | @step s s' K K' c hp hst hS ih =>
    by_cases hs : E2E.SerStep s c
    · exact hSerB hp hst hS hs ih
    · obtain ⟨hr, hK, hM, e, hq, -⟩ := exec_safeRunPA h0 hA0 hK0 hM0 hQ0 hp
      obtain ⟨-, hSI, -⟩ := xsafeRun_greach h0 hA0 hr
      have hKK := hS.keep hs
      subst hKK
      exact bufSH_step hK.1 (hV _ _ hq) hM (allowed_of_sinv hSI _) hst hs ih
  | hw hp hh ih =>
    obtain ⟨-, hK, hM, e, hq, -⟩ := exec_safeRunPA h0 hA0 hK0 hM0 hQ0 hp
    exact bufSH_hw hK (hV _ _ hq) hM hh ih

end wire

/-! ## `fl4LocPB` -/

section fl4
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **`BufU` of the memory along an execution of `fl4LocPB`** (module docstring; `hSerB` as `bufSH_exec`). -/
theorem serializable_fl4_localVP_buf {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hBu0 : BufSH st K0.toKLayout s0.mem)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPB st ar hA hm) s K c s' K' → E2E.SerStep s c →
      BufSH st K.toKLayout s.mem → BufSH st K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K) : BufSH st K.toKLayout s.mem :=
  bufSH_exec (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0 hBu0 hSerB h

variable {st} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} {c : U64} {hs : U64 → Prop} {μ : U64 → U64}

/-- **Starting the PageMap slot with `BufU` from `BufSH`** of the memory the start agrees with
(`pmSlotP_startAt` with `bufU_start`). -/
theorem pmSlotP_startAtB {i : InvArgP S} (h : PmPremP st i K m) {e : U64 → U64} (he : EpochAP st K e)
    (hBu : BufSH st K.toKLayout μ) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : PmQF st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hEx : PmEx st i.p σ) (hRt : PmRoot st i.p σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) K m hK)
      c hs μ q :=
  pmSlotP_startAt (ar := ar) (hA := hA) (hm := hm) (hK := hK) h σ a hJ hQ hub hEx hRt (bufU_start he.vmLay hBu hμ) hc hl hμ

/-- **Starting the Delete-with-PTE slot with `BufU` from `BufSH`** (`delSlotP_startAt` with `bufU_start`). -/
theorem delSlotP_startAtB {i : InvArgP S} (h : DelPremP st i K m) {e : U64 → U64} (he : EpochAP st K e)
    (hBu : BufSH st K.toKLayout μ) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout m σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) {G : List (List U64)} (hM : W7.R.ST.MdbLk st K.toKLayout.slots G σ)
    (hN : W7.R.ST.NullLk st K.toKLayout.slots σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K m hK)
      c hs μ q :=
  delSlotP_startAt (ar := ar) (hA := hA) (hm := hm) (hK := hK) h σ a hJ hQ hub hM hN (bufU_start he.vmLay hBu hμ) hc hl hμ

end fl4

end

end Fl4ProofsA64.P2.E2EVA
