/-
# P2 (AArch64 integration, P2-A64X gens 29–31): **the slots of `fl4LocPB` keep P1's MDB field `MdbS`**

Architect 13:57Z, item 1, and 14:29Z (gen 30, item 1: P1's 5-tuple): per slot of `fl4LocPB` (`P2/E2EPTopA.lean`), a
run of the slot's path from an entry state keeps P1's `MdbS` (`P1/MdbLoop.lean`:
`∃ G, MdbLk ∧ RngOneA64 ∧ KindA ∧ NullLk ∧ ClsA`) at the layout's slot set `K.slots`.
`MdbOK` / `UtInvA` (`MdbST`) are not carried.

* **`MdbKeepP OS P`**: a run of `P` from a `P.Pre` state with `MdbS OS` ends with `MdbS OS`.
* **The frame slots** (the nine slots that write no capability slot, gen 27's audit table): `KeptP K P`, every
  aligned word of a slot region (`SlotWd K`) is kept by the run; then every slot's four words are kept
  (**`osKeep_of_kept`**, P1's `OSKeep`) and `MdbKeepP` (**`mdbKeep_of_kept`**: P1's `MdbS.keep`, the ghost kept).
  - Generic: **`interp_frameW`** (a `NoZero` tree whose writes lie in `W` keeps every aligned word off `W`),
    **`guard_frame`**, **`LocalPath.keptOf`** (a path keeps the slot words if its accepted runs run on a store
    guarded to non-slot writes (`NSl`), and its decline words `DS` are no slot words; declines from `PathObl.dec`);
    `not_slot_of_core` (a word owned by a core is no slot word: `slotOwner` is a lock or the gate);
    `nsl_of_region` (a word of a non-slot region); (gen 30) **`nsl_of_held`** (a word held under a lock map of
    non-slot words, `lkNS`), **`nsl_of_ownV_core`**.
  - Per path: the path's accepted run on a store `gS` answering non-slot writes as `st` (its `*_accG` lemma, which
    takes any `GWr gS st W` with `W` covering its footprint), or its own accepted-run lemma at a narrowed lock map;
    its `DS` words owned by the core or in a node / TCB region.
* `SlotLayK K` (a slot's 32 bytes are its region, aligned, not wrapping): `EpochA.slotLay` from the epoch
  (`vmLayA_of_P1`); each per-slot lemma takes it as a hypothesis `hS` (the wiring gives it as `EpochAP.slotLay` of
  the serial state's epoch data).
* Per slot: gen 29 **`vmFSlotP_mdb`** (`vm_kept`: `vm_accG`, `VmWd` / `STATE` writes), **`rrSlotP_mdb`**
  (`rr_kept`: `rr_vm_accG`, `VmWd` and the two threads' `STATE` / `BLOCK_OBJ`), **`stSlotP_mdb`** (`st_kept`:
  `set_timer_acc_own` at the empty lock map, so every write is owned by the core; `StEnt.dec`), **`vreSlotP_mdb`**
  (`vre_kept`: no write at all); gen 30 **`nbwSlotP_mdb`** (`nbw_kept`: `nbw_accN` at `IoNar` / `NbwNar` with the
  written words off the slot regions, `io_narNS` / `nbw_narNS`, now that `IoNar.curW` starts at AArch64's 224),
  **`irqSlotP_mdb`** (`irq_kept`: `irq_acc_own` / `irq_acc_fire_nw` / `irq_acc_fire_wk2` at the lock map `lkNS`,
  `PlanLk` there from `irqPlan_nsl`), **`vtSlotP_mdb`** (`vt_kept` / `vtP_kept`: `vt_acc` at the empty lock map).
  Gen 31 (Architect 14:49Z, item 1): **`vxSlotP_mdb`** (`vx_kept`: `vxa_accR` at the lock map `lkNS`, `VxPreR`
  there by `vxPreR_nsl`, the ASID table and pool words region `.none` from the epoch data `GateEpPA`,
  `gateEpPA_tabNS`), stated over the entry states with the epoch data (**`MdbKeepPE`**, which every start supplies:
  `StartAtEP`; `MdbKeepP.toE` for the other slots); item 2: **`slSlotP_mdb`** (`sl_kept`: `sl_pathObl_e`'s `acc` at
  `lkNS`, the entry records there by `slPreB_nsl` / `slEntJ_nsl` / `slAccK_nsl`; a queued thread's block object is a
  heap endpoint or notification, `sl_qnsl`). The other two slots (PageMap, Delete-with-PTE) are not covered here
  (handoff `p2a64x.md`, gen 31).

**The wiring along the execution log is deferred** (Architect, option (C), gen 33) to DESIGN §9 item 4
(`par/p2-sync`): carrying `MdbS` from Boot's `MdbST.mdbS` along `RunAll` needs the concrete run of each completed
entry, but `RunAll` / `Serial.Run` keep an arbitrary run of the logged program `p0`: glue `rds` / `rdc` return any
value and `lock` either result, so a logged `Run` need not be a run of `P.F` from a `Pre` state. The 11 slot lemmas
here (and `MdbKeepPmA` / `MdbKeepDelA`) stand as stated; they are the per-entry step that wiring will cite. The
Delete start's `MdbS` facts stay [J] until then.

No new premise: no [J], [P] or [W]. Gen 31 split `osKeep_of_words` out of `osKeep_of_kept` (statement unchanged).
Gen 30 changed `MdbKeepP` / `mdbKeep_of_kept` (and so the four gen-29 slot
lemmas' meaning) from `MdbLk ∧ NullLk` to `MdbS`; the slot lemmas' text is unchanged.
-/
import Fl4ProofsA64.P2.E2EPStartA
import Fl4ProofsA64.P1.MdbLoop
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.OwnMap (KLayout region fld own InW RegionOK oSTATE)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA SlotCPG)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section
open Classical

/-! ## Slot words and the frame of a guarded run -/

/-- An aligned word of a slot region. -/
def SlotWd (K : KLayout) (b : U64) : Prop := ∃ q, region K b = .slot q

/-- An aligned word of no slot region. -/
def NSl (K : KLayout) (b : U64) : Prop := Aligned b ∧ ¬ SlotWd K b

/-- **A word owned by a core is no slot word** (`slotOwner` is a lock or the gate). -/
theorem not_slot_of_core {K : KLayout} {m : U64 → U64} {b c : U64} (h : own K m b = .core c) : ¬ SlotWd K b := by
  rintro ⟨q, hq⟩
  simp only [own, hq, OwnMap.slotOwner] at h
  split_ifs at h <;> cases h

section frame
variable {S A X : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- **The frame of a run within `W`**: a `NoZero` tree whose writes lie in the aligned set `W` keeps every aligned
word off `W`. -/
theorem interp_frameW {R W : U64 → Prop} (hWa : ∀ b, W b → Aligned b) (p : SProg X) (hz : NoZero p) :
    ∀ (s : S) (a : A) (r : X × S × A), interp st ar p s a = ok r → Within st ar R W p s a →
      ∀ b, Aligned b → ¬ W b → L.mem r.2.1 b = L.mem s b := by
  induction p with
  | ret x =>
    intro s a r h _ b _ _
    simp only [interp] at h
    obtain rfl := ok_inj_ff h
    rfl
  | err e => intro s a r h; exact absurd h fail_not_ok
  | rd q k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact ih v (hz v) s a r hk (hW.2 v hv) b hb hn
  | rdp q k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact ih v (hz v) s a r hk (hW.2.2 v hv) b hb hn
  | wr q v k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨s', hv, hk⟩ := bok.mp h
    have e : s' = L.wr s q v := (ok_inj_ff ((L.write_eq s q v).symm.trans hv)).symm
    rw [ih hz s' a r hk (hW.2 s' hv) b hb hn, e]
    exact mem_wr_ne' (hWa q hW.1) hb (fun e => hn (e ▸ hW.1))
  | zero q n k ih => intro _ _ _ _; exact False.elim hz
  | clr q n k ih => intro _ _ _ _; exact False.elim hz
  | ksb k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact ih v (hz v) s a r hk (hW v hv) b hb hn
  | cpu k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact ih v (hz v) s a r hk (hW v hv) b hb hn
  | masks k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact ih v (hz v) s a r hk (hW v hv) b hb hn
  | arch op k ih =>
    intro s a r h hW b hb hn
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨⟨c, a'⟩, hv, hk⟩ := bok.mp h
    exact ih c (hz c) s a' r hk (hW c a' hv) b hb hn

/-- **The frame of a guarded run** (`interp_guard`, `interp_frameW`). -/
theorem guard_frame {R W : U64 → Prop} (hWa : ∀ b, W b → Aligned b) {p : SProg X} (hz : NoZero p) {s : S}
    {a : A} {r : X × S × A} (h : interp (guard st R W) ar p s a = ok r) :
    ∀ b, Aligned b → ¬ W b → L.mem r.2.1 b = L.mem s b :=
  let ⟨h1, h2⟩ := interp_guard p s a r h
  interp_frameW hWa p hz s a r h1 h2

end frame

/-! ## Paths that keep the slot words, and `MdbLk ∧ NullLk` -/

section gen
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64}
  {User : U64 → Prop}

/-- **`P` keeps the slot words of `K`**: a run from an entry state keeps every aligned slot-region word. -/
def KeptP (K : KLayout) (P : E2E.LocalPath own cls ko User) : Prop :=
  ∀ s a r, P.Pre s → P.F P.ar P.st s a = ok r → ∀ b, Aligned b → SlotWd K b → P.L.mem r.2.1 b = P.L.mem s b

/-- **`P` keeps P1's MDB field `MdbS` at the slot set `OS`** (module docstring): `MdbLk ∧ RngOneA64 ∧ KindA ∧
NullLk ∧ ClsA` over some ghost, `P1/MdbLoop.lean`. -/
def MdbKeepP (OS : Set U64) (P : E2E.LocalPath own cls ko User) : Prop :=
  ∀ s a r, P.Pre s → P.F P.ar P.st s a = ok r →
    @W7.R.ST.MdbS P.S P.st P.L OS s → @W7.R.ST.MdbS P.S P.st P.L OS r.2.1

/-- **A path keeps the slot words** (module docstring): its accepted runs run on a store guarded to non-slot writes,
and its decline words are no slot words. -/
theorem LocalPath.keptOf (P : E2E.LocalPath own cls ko User) (K : KLayout) (hz : NoZero P.p)
    (hA : ∀ s a r, P.Pre s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
      ∃ R W : U64 → Prop, (∀ b, W b → NSl K b) ∧ P.F P.ar (guard P.st R W) s a = ok r)
    (hD : ∀ s x, P.Pre s → P.DS s x → ¬ SlotWd K x) : KeptP K P := by
  letI := P.L
  intro s a r hp h b hb hsl
  by_cases hac : P.Acc r.1
  · obtain ⟨R, W, hW, hg⟩ := hA s a r hp h hac
    rw [P.isProg _ (Narrow.guard _ _ _) s (AltOf.pre hp) a] at hg
    exact guard_frame (fun b hb => (hW b hb).1) hz hg b hb (fun hw => (hW b hw).2 hsl)
  · have hg := P.obl.dec hp h hac
    rw [P.isProg _ (Narrow.guard _ _ _) s (AltOf.pre hp) a] at hg
    exact guard_frame (fun b hb => P.obl.aligned s b hp (Or.inr hb)) hz hg b hb (fun hd => hD s b hp hd hsl)

/-- **A path whose write sets hold no slot word keeps the slot words** (`LocalPath.keptOf` at its own `acc`). -/
theorem LocalPath.keptOfWS (P : E2E.LocalPath own cls ko User) (K : KLayout) (hz : NoZero P.p)
    (hW : ∀ s x, P.Pre s → P.WS s x → ¬ SlotWd K x) (hD : ∀ s x, P.Pre s → P.DS s x → ¬ SlotWd K x) :
    KeptP K P := by
  letI := P.L
  exact LocalPath.keptOf P K hz (fun s a r hp h hac => ⟨P.RS s, P.WS s,
    fun b hb => ⟨P.obl.aligned s b hp (Or.inl hb), hW s b hp hb⟩, P.obl.acc s a r hp h hac⟩) hD

/-- **A layout's slots are slot regions** of 32 aligned, non-wrapping bytes. -/
structure SlotLayK (K : KLayout) : Prop where
  s8 : ∀ p ∈ K.slots, p.val % 8 = 0
  sf : ∀ p ∈ K.slots, p.val + 32 ≤ 2 ^ 64
  sw : ∀ p ∈ K.slots, ∀ b, InW p 32 b → region K b = .slot p

/-- A slot's word at an aligned offset below 32 is an aligned slot-region word. -/
theorem SlotLayK.word {K : KLayout} (h : SlotLayK K) {p : U64} (hp : p ∈ K.slots) {k : U64} (hk : k.val < 32)
    (h8 : k.val % 8 = 0) : Aligned (wa p k) ∧ SlotWd K (wa p k) := by
  have s8 := h.s8 p hp
  have sf := h.sf p hp
  have hv : (wa p k).val = p.val + k.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact ⟨by unfold Aligned; omega, p, h.sw p hp _ ⟨by omega, by omega⟩⟩

/-- A slot is an aligned slot-region word. -/
theorem SlotLayK.base {K : KLayout} (h : SlotLayK K) {p : U64} (hp : p ∈ K.slots) : Aligned p ∧ SlotWd K p :=
  ⟨h.s8 p hp, p, h.sw p hp _ ⟨le_refl _, by have := h.sf p hp; omega⟩⟩

/-- **Two states agreeing on the aligned slot-region words agree on every slot's four words** (P1's `OSKeep`,
`SlotLayK`; gen 31: split out of `osKeep_of_kept`). -/
theorem osKeep_of_words {S : Type} {st : machine.Store S} [L : LawfulStore st] {K : KLayout} (hS : SlotLayK K)
    {s r : S} (k : ∀ b, Aligned b → SlotWd K b → L.mem r b = L.mem s b) : W7.R.ST.OSKeep st K.slots s r := by
  have kw : ∀ x ∈ K.slots, ∀ k' : U64, k'.val < 32 → k'.val % 8 = 0 →
      L.mem r (wa x k') = L.mem s (wa x k') := fun x hx k' h1 h2 =>
    let ⟨ha, hw⟩ := hS.word hx h1 h2
    k _ ha hw
  intro x hx
  exact ⟨let ⟨ha, hw⟩ := hS.base hx; k _ ha hw, kw x hx 8#u64 (by simp) (by simp),
    kw x hx 16#u64 (by simp) (by simp), kw x hx 24#u64 (by simp) (by simp)⟩

/-- **A path keeping the slot words keeps every slot's four words** (P1's `OSKeep`, `SlotLayK`). -/
theorem osKeep_of_kept {K : KLayout} (hS : SlotLayK K) {P : E2E.LocalPath own cls ko User} (h : KeptP K P)
    {s : P.S} {a : P.A} {r : P.X × P.S × P.A} (hp : P.Pre s) (hr : P.F P.ar P.st s a = ok r) :
    @W7.R.ST.OSKeep P.S P.st P.L K.slots s r.2.1 :=
  @osKeep_of_words P.S P.st P.L K hS s r.2.1 (h s a r hp hr)

/-- **`MdbS` from the kept slot words** (P1's `MdbS.keep`, the ghost kept). -/
theorem mdbKeep_of_kept {K : KLayout} (hS : SlotLayK K) {P : E2E.LocalPath own cls ko User} (h : KeptP K P) :
    MdbKeepP K.slots P := by
  letI := P.L
  exact fun _ _ _ hp hr hM => W7.R.ST.MdbS.keep hM (osKeep_of_kept hS h hp hr)

end gen

/-! ## The slot layout from the epoch -/

section ep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`SlotLayK` at an epoch layout** (`vmLayA_of_P1`'s `slot8` / `slotf` / `slotw` at the epoch's typing state). -/
theorem EpochA.slotLay {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) : SlotLayK K.toKLayout := by
  obtain ⟨σ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, rfl, E, P, -, hcs, hn, -, -⟩ := h
  have V := S1b.vmLayA_of_P1 E P hcs hn
  exact ⟨V.slot8, V.slotf, V.slotw⟩

theorem EpochAP.slotLay {K : KLayoutP} {e : U64 → U64} (h : EpochAP st K e) : SlotLayK K.toKLayout :=
  EpochA.slotLay h.1

end ep

/-! ## The route-C slots: a cut-and-lifted slot keeps what its path keeps -/

/-- **A lifted route-C slot keeps the slot words** where its path does (`cutLiftPG` keeps the body and narrows the
entry states; the empty path has none). -/
theorem SlotCPG.kept {ι : Type} (D : DfltA) (Y : SlotCPG ι) {i : ι} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K}
    (hX : ∀ h : Y.X.Prem i K.toKLayoutV m, KeptP K.toKLayout (Y.X.path i K.toKLayoutV m hK.v h)) :
    KeptP K.toKLayout (Y.lift D i K m hK) := by
  by_cases h : Y.X.Prem i K.toKLayoutV m
  · rw [SlotCPG.lift_pos D Y h]
    intro s a r hp hr
    exact hX h s a r hp.1 hr
  · unfold SlotCPG.lift
    rw [dif_neg h]
    intro s a r hp
    exact hp.elim

/-! ## Non-slot words -/

/-- A `VmWd` word (node, object, TCB or SC region) is no slot word. -/
theorem not_slot_of_vmWd {K : KLayout} {b : U64} (h : VmWd K b) : ¬ SlotWd K b := by
  rintro ⟨q, hq⟩
  rcases h with ⟨c, hc⟩ | ⟨p, hp⟩ | ⟨t, ht, -⟩ | ⟨p, hp, -⟩
  · rw [hq] at hc; cases hc
  · rw [hq] at hp; cases hp
  · rw [hq] at ht; cases ht
  · rw [hq] at hp; cases hp

/-- **A TCB's `STATE` and `BLOCK_OBJ` words are non-slot words** (`RegionOK.tcb`). -/
theorem tcbW_nsl {K : KLayout} (hK : RegionOK K) {d : U64} (hd : K.heap d = some .tcb) (ha : TcbAddr d) :
    NSl K (stA d) ∧ NSl K (blockA d) := by
  have e1 := (hK.tcb d hd oSTATE (Or.inr (Or.inl rfl))).1
  have e2 := (hK.tcb d hd OwnMap.oBLOCK_OBJ (Or.inr (Or.inr (Or.inl rfl)))).1
  rw [← OwnMap.stA_fld] at e1
  rw [← OwnMap.blockA_fld] at e2
  refine ⟨⟨?_, fun ⟨q, hq⟩ => by rw [hq] at e1; cases e1⟩, ⟨?_, fun ⟨q, hq⟩ => by rw [hq] at e2; cases e2⟩⟩
  · rw [stA_eq]; exact field_aligned ha (by simp) (by simp)
  · exact field_aligned ha (by simp) (by simp)

/-- **A lifted `vq` slot keeps the slot words** where its path does (`cutLiftP` of `restrictC` keeps the body and
narrows the entry states; the empty path has none). -/
theorem SlotVqP.kept {ν : Type} (D : DfltA) (Y : SlotVqP ν) {j : ν} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K}
    (hX : ∀ h : Y.Prem j K.toKLayoutV m, KeptP K.toKLayout (Y.path j K m hK h)) :
    KeptP K.toKLayout (Y.lift D j K m hK) := by
  unfold SlotVqP.lift
  by_cases h : Y.Prem j K.toKLayoutV m
  · rw [dif_pos h]
    intro s a r hp hr
    exact hX h s a r hp.1 hr
  · rw [dif_neg h]
    intro s a r hp
    exact hp.elim

/-! ## The VM-fault slot -/

section vm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **The VM-fault path keeps the slot words**: an accepted run on a store answering the non-slot writes as `st`
(`vm_accG`: its writes are `VmWd` words, of node / object / TCB / SC regions, and `STATE` words); a declined one
writes the node's two timestamp words (owned by the core). -/
theorem vm_kept (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLay : VmLayA K) {addr code : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d OwnMap.oAFFINITY) = L.mem s (fld d OwnMap.oAFFINITY))
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    KeptP K (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp) (Scs := Scs)
      (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0) ar hA hK hU hLay (addr := addr) (code := code)
      hm hmA huf) := by
  refine LocalPath.keptOf _ K (vm_noZero addr code) ?_ ?_
  · intro s a r hp h hr
    change syscall.handle_vm_fault_local st ar s a addr code = ok r at h
    have P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s := hp
    refine ⟨VmRS (st := st) K Locks s, NSl K, fun b hb => hb, ?_⟩
    change syscall.handle_vm_fault_local (guard st (VmRS (st := st) K Locks s) (NSl K)) ar s a addr code = ok r
    refine vm_accG hA P (fun b hwd hws => ⟨hws.1, not_slot_of_vmWd hwd⟩) (fun d v hd _ _ _ => ?_) h hr
    exact SWr.of_W (tcbW_nsl hK (P.hT d hd) (hLay.tcbA d (P.hT d hd))).1
  · intro s x hp hx
    have P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s := hp
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact not_slot_of_core (P.own_node _ (by simp [layout.node.CUR_TIME]) (L.mem s))
    · exact not_slot_of_core (P.own_node _ (by simp [layout.node.CONSUMED]) (L.mem s))

end vm

/-- A word held with no lock is owned by the core. -/
theorem heldBy_bot {c : U64} {o : Owner U64 U64} (h : HeldBy c (fun _ => False) o) : o = .core c := by
  cases o with
  | core d => exact congrArg Owner.core h
  | lock l => exact h.elim
  | gate => exact h.elim

/-! ## The `TCB_SetTimer` slot -/

section st
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {target : U64} {m : U64 → U64} {lk : S → U64 → Prop}
variable {A : Type} {ar : machine.Arch A}

/-- **The `TCB_SetTimer` path keeps the slot words**: an accepted run runs on the store guarded to `MaxW` with no lock
held (`set_timer_acc_own` at the empty lock map: every write is owned by the core), a declined one writes `StDec`
(owned by the core, `StEnt.dec`). -/
theorem st_kept (n : I64) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hNU : ∀ s, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ K.user) :
    KeptP K (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp) (Scs := Scs)
      (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk) ar n hA hK hUO hm hEU hlk hNU) := by
  refine LocalPath.keptOf _ K (st_noZero n target) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp h hr
    change b = true at hr
    subst hr
    change localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a') at h
    have hE : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s := hp
    refine ⟨MaxR K st (fun _ _ => False) s, MaxW K st (fun _ _ => False) s,
      fun b hb => ⟨hb.2, not_slot_of_core (heldBy_bot hb.1)⟩, ?_⟩
    change localtimer.handle_set_timer_local (guard st (MaxR K st (fun _ _ => False) s)
      (MaxW K st (fun _ _ => False) s)) ar s a n target = ok (true, s', a')
    exact set_timer_acc_own ar hA hE.ent.inv hE.ent.tg hE.ent.lay hE.ent.aff h
  · intro s x hp hx
    have hE : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s := hp
    exact not_slot_of_core (hE.ent.dec hx).2.1

end st

/-! ## The VM ReplyRecv slot -/

section rr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- The ReplyRecv `STATE` / `BLOCK_OBJ` writes pass the store guarded to non-slot writes. -/
theorem rrSW_nsl (hK : RegionOK K) {R : U64 → Prop} {t ep u : U64} (ht : K.heap t = some .tcb) (hta : TcbAddr t)
    (hu : K.heap u = some .tcb) (hua : TcbAddr u) : RrSW (st := st) (guard st R (NSl K)) t ep u :=
  have a := tcbW_nsl hK ht hta
  have b := tcbW_nsl hK hu hua
  ⟨SWr.of_W a.1, SWr.of_W a.1, fun _ _ => guard_write a.1, fun _ => guard_write a.2, SWr.of_W b.1, SWr.of_W b.1,
    SWr.of_W b.1⟩

/-- **The VM ReplyRecv path keeps the slot words**: an accepted run on the store guarded to non-slot writes
(`rr_vm_accG`: `VmWd` words and the two threads' `STATE` / `BLOCK_OBJ`), a declined one writes the caller's
`FAULT_IP` and the node's timestamp words (`VmWd`). -/
theorem rr_kept (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d OwnMap.oAFFINITY) = L.mem s (fld d OwnMap.oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s) :
    KeptP K (rr_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Rp := Rp) (Scs := Scs) (Nt := Nt) (Ac := Ac)
      (H := H) (Z := Z) (Locks := Locks) (m0 := m0) (rptr := rptr) (ep := ep) ar hA hK hU hm hmA huf) := by
  refine LocalPath.keptOf _ K (rr_noZero rptr ep) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp h hr
    change b = true at hr
    subst hr
    change syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok (true, s', a') at h
    have hE : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s := hp
    have P := hE.1.base
    refine ⟨VmRS (st := st) K Locks s, NSl K, fun b hb => hb, ?_⟩
    change syscall.handle_reply_recv_vm_local (guard st (VmRS (st := st) K Locks s) (NSl K)) ar s a (rptr, ep) =
      ok (true, s', a')
    exact rr_vm_accG hA hE.1 hE.2.2.2 (fun b hwd hws => ⟨hws.1, not_slot_of_vmWd hwd⟩)
      (fun u hu _ _ => rrSW_nsl hK (P.hT _ P.cT) P.tA (P.hT u hu) (P.lay.tcbA u (P.hT u hu))) h
  · intro s x hp hx
    have hE : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s := hp
    have P := hE.1.base
    rcases (hx : RrDS (st := st) s x) with rfl | rfl | rfl
    · exact not_slot_of_vmWd (P.wdReg P.cT (by simp [layout.reg.FAULT_IP]))
    · exact not_slot_of_vmWd (P.wdNode (by simp [layout.node.CUR_TIME]))
    · exact not_slot_of_vmWd (P.wdNode (by simp [layout.node.CONSUMED]))

end rr

/-! ## The `arm_vm_entry_ready` slot -/

section vre
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hm : E2E.MasksWr st)

/-- **`arm_vm_entry_ready` keeps the slot words**: it writes nothing (`WS = DS = ∅`). -/
theorem vre_kept {j : VreArgA S} {K : KLayoutV} {m : U64 → U64} (hK : OwnMapV.RegionOKV K)
    (hU : OwnMapV.UserOKV K) (h : VrePremVB st j K m) : KeptP K.toKLayout (vre_localPathX ar hm hK hU h) :=
  LocalPath.keptOfWS _ _ (vre_noZero j.n) (fun _ _ _ h => False.elim h) (fun _ _ _ h => False.elim h)

end vre

/-! ## The NBWait slot (gen 30) -/

/-- A word of a region that is no slot region is no slot word. -/
theorem nsl_of_region {K : KLayout} {b : U64} {r : OwnMap.Region} (h : region K b = r)
    (hr : ∀ q, r ≠ .slot q) : ¬ SlotWd K b :=
  fun ⟨q, hq⟩ => hr q (h.symm.trans hq)

/-- A word of a notification's 64 bytes is no slot word. -/
theorem nsl_ntfnW {K : KLayout} {p : U64} (hreg : ∀ b, InW p 64 b → region K b = .ntfn p)
    (hfit : p.val + 64 ≤ 2 ^ 64) {o : U64} (ho : o.val < 64) : ¬ SlotWd K (wa p o) := by
  have hv : (wa p o).val = p.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact nsl_of_region (hreg _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩) (fun _ e => by cases e)

section nbw
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64} {s : S}
variable {A : Type} {ar : machine.Arch A}

/-- **`IoNar` with every written word off the slot regions** (nothing asked of the read words): the core's node,
the caller's TCB words from offset 224 (`IoNar.curW` at AArch64's 224, gen 30), the current SC's ring and
`CONSUMED`, all by region. -/
theorem io_narNS (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    IoNar (L := L) K Z (fun _ => True) (fun b => ¬ SlotWd K b) s := by
  have B := AvoidWA.ioBase P
  obtain ⟨hP, hz⟩ := B.bxi.2.2.1.1.sc _ P.cscS
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  exact
  { nd := fun o h1 _ => ⟨trivial, nsl_of_region (P.lay.node _ _ (B.inNode o h1)) (fun _ e => by cases e)⟩
    cur := fun _ _ _ => trivial
    curW := fun off h1 h2 _ => nsl_of_region (AvoidWA.rb_reg B (off := off) P.cT h1 h2) (fun _ e => by cases e)
    slot := fun _ _ => ⟨trivial, trivial⟩
    ks := fun _ _ _ => trivial
    csc := fun _ => ⟨fun _ _ _ => trivial,
      fun b _ hb => nsl_of_region (AvoidWA.rb_scReg B P.cscS hb.inSC) (fun _ e => by cases e),
      nsl_of_region (AvoidWA.rb_scReg B P.cscS ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩)
        (fun _ e => by cases e)⟩
    td := fun _ => trivial
    rs := fun _ => ⟨trivial, fun _ _ _ => trivial⟩ }

/-- **`NbwNar` with the written word off the slot regions**: the notification's `TAIL_STATE`. -/
theorem nbw_narNS (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwNar (L := L) (fun _ => True) (fun b => ¬ SlotWd K b) n s :=
  ⟨trivial, fun _ => ⟨trivial, trivial, nsl_ntfnW P.nreg P.nfit.2 (by simp [layout.ntfn.TAIL_STATE]), trivial⟩⟩

/-- **The NBWait path keeps the slot words** (gen 30): an accepted run runs on the store guarded to `IoWS` off the
slot regions (`nbw_accN` at `io_narNS` / `nbw_narNS`); a declined one writes the caller's `FAULT_IP` (a TCB word
from offset 224) and the node's two timestamp words. -/
theorem nbw_kept (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64)
    (hm : E2E.MasksWr st) {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb →
      m0 (fld d OwnMap.oAFFINITY) = L.mem s (fld d OwnMap.oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    KeptP K (nbw_localPathG ar hA hK hU hLA number n hm hPE hmA huf) := by
  refine LocalPath.keptOf _ K (nbw_noZero number n) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp h hr
    change b = true at hr
    subst hr
    change syscall.handle_nbwait_local st ar s a number n = ok (true, s', a') at h
    have E := hPE s hp
    refine ⟨fun b => IoRS (st := st) K Locks s b ∧ True, fun b => IoWS (st := st) K Locks s b ∧ ¬ SlotWd K b,
      fun b hb => ⟨hb.1.1, hb.2⟩, ?_⟩
    change syscall.handle_nbwait_local (guard st (fun b => IoRS (st := st) K Locks s b ∧ True)
      (fun b => IoWS (st := st) K Locks s b ∧ ¬ SlotWd K b)) ar s a number n = ok (true, s', a')
    exact nbw_accN hA E (io_narNS E.io) (nbw_narNS E) h
  · intro s x hp hx
    have E := hPE s hp
    have B := AvoidWA.ioBase E.io
    rcases (hx : IoDS (st := st) s x) with rfl | rfl | rfl
    · have hf : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
      obtain ⟨k, hk, e⟩ := regA_eq (B.tp _ E.io.cT) hf
      rw [e]
      exact nsl_of_region (AvoidWA.rb_reg B (off := k) E.io.cT (by omega) (by omega)) (fun _ e => by cases e)
    · exact nsl_of_region (E.io.lay.node _ _ (B.inNode _ (by simp [layout.node.CUR_TIME]))) (fun _ e => by cases e)
    · exact nsl_of_region (E.io.lay.node _ _ (B.inNode _ (by simp [layout.node.CONSUMED]))) (fun _ e => by cases e)

end nbw

/-! ## The timer interrupt and VM-timer slots (gen 30)

No new premise (Architect 14:29Z, item 2): the words these runs write are placed off the slot regions by region
facts the paths already carry. Rather than re-running the fire-case walks on a guard narrowed to `W ∧ ¬ SlotWd`
(`irq_acc_fire_wk2` alone is a 16M-heartbeat proof), the existing accepted-run lemmas are instantiated at a
**narrowed lock map** whose every word is a non-slot word:

* a slot word is owned by its slot's lock (the slot itself) or the gate (`OwnMap.slotOwner`), never by a core;
* timer IRQ: `MaxW` at `lkNS K lk` (the held locks whose word is no slot word). Every write lemma (`irq_acc_own`,
  `irq_acc_fire_nw`) holds for any lock map; `irq_acc_fire_wk2` needs only `PlanLk`, which holds at `lkNS` since
  the plan's notification is the earliest armed thread's bound one, in `Nt` (`IrqLay.ntw`: region `.ntfn`), and
  its endpoint / reply are P1 objects (`plan_pe_pr`, `ObjLay`: region `.obj`) — **`irqPlan_nsl`**;
* VM timer: `vt_acc` holds for any lock map, so at the empty one `VxWS` is user words (region `.none`,
  `VmLayA.user`) or core-owned words (`ownV`: a VCPU word has region `.none`, `RegionOKV.none`; else `own`). -/

/-- **A word held under a lock map of non-slot words is no slot word** (`slotOwner` is the slot's lock or the
gate). -/
theorem nsl_of_held {K : KLayout} (hS : SlotLayK K) {c : U64} {lk : U64 → Prop}
    (hlk : ∀ l, lk l → ¬ SlotWd K l) {m : U64 → U64} {b : U64} (h : HeldBy c lk (own K m b)) :
    ¬ SlotWd K b := by
  rintro ⟨q, hq⟩
  have hq' := (OwnMap.region_slot_inv hq).1
  simp only [own, hq, OwnMap.slotOwner] at h
  split_ifs at h <;> first | exact hlk q h (hS.base hq').2 | exact h

/-- The held locks whose word is no slot word. -/
def lkNS {S : Type} (K : KLayout) (lk : S → U64 → Prop) (s : S) (l : U64) : Prop := lk s l ∧ ¬ SlotWd K l

section irq
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {irq : U64} {m : U64 → U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
variable {A : Type} {ar : machine.Arch A}

/-- **The plan objects of an accepted fire-case run are no slot words** (module section docstring): the
notification is in `Nt` (`IrqLay.ntw`), the endpoint and reply are P1 objects (`plan_pe_pr`, `ObjLay`). -/
theorem irqPlan_nsl (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s)
    (hY : IrqLay K st Nt irq s) (hOL : ObjLay K H Rp) (hq : IrqFire st ar s a)
    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a')) :
    (pl.ntfn ≠ 0#u64 → ¬ SlotWd K pl.ntfn) ∧ (pl.ep ≠ 0#u64 → ¬ SlotWd K pl.ep) ∧
      (pl.reply ≠ 0#u64 → ¬ SlotWd K pl.reply) := by
  have hI := hE.inv
  have h0 := hI.1.choose_spec.choose_spec
  have hX := hI.2.2.1
  obtain ⟨mx, now, i2, tip, x, s1, s2, s3, a1, a2, a3, emx, hle, ei1, etip, eb, eok, eq, eu, enow, erel, ei2, eb4,
    edue, efo, ecb, ehi⟩ := fire_eqs ar hA hq h
  obtain ⟨hPE, hPR⟩ := plan_pe_pr hI etip eb
  obtain ⟨hTM0, hpN⟩ := plan_ntfn etip eb efo
  have hTMs := tmin_facts (BXI.blk hI) h0.cur hTM0
  refine ⟨fun hn => ?_, fun he => ?_, fun hr => ?_⟩
  · have hB0 : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64 := by
      rw [← hpN]; exact hn
    have r := hY.ntw _ (hX.2.2.bnd _ hTMs.1 hB0) 0#u64 (by simp)
    rw [SFF.wadd0', ← hpN] at r
    exact nsl_of_region r (fun _ e => by cases e)
  · have r := hOL.1 _ (hPE he).1 0#u64 (by simp)
    rw [SFF.wadd0'] at r
    exact nsl_of_region r (fun _ e => by cases e)
  · have r := hOL.2 _ (hPR hr).1 0#u64 (by simp)
    rw [SFF.wadd0'] at r
    exact nsl_of_region r (fun _ e => by cases e)

/-- **The timer interrupt path keeps the slot words** (module section docstring): an accepted run runs on the store
guarded to `MaxW` at `lkNS K lk` (`irq_acc_own`, the fire case by `irq_acc_fire_nw` / `irq_acc_fire_wk2` with
`PlanLk` at `lkNS` from `irqPlan_nsl`); a declined one writes `IrqDec` (owned by the core). -/
theorem irq_kept (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay K H Rp)
    (hUB : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧
        ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)
    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s) (hS : SlotLayK K) :
    KeptP K (irq_localPathG4 ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe) := by
  refine LocalPath.keptOf _ K (irq_noZero irq pl) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp h hr
    change b = true at hr
    subst hr
    change localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a') at h
    have hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s := hp
    refine ⟨MaxR K st (lkNS K lk) s, MaxW K st (lkNS K lk) s,
      fun b hb => ⟨hb.2, nsl_of_held hS (fun _ h => h.2) hb.1⟩, ?_⟩
    change localtimer.handle_timer_irq_local (guard st (MaxR K st (lkNS K lk) s) (MaxW K st (lkNS K lk) s)) ar s a
      irq pl = ok (true, s', a')
    refine irq_acc_own ar hA hK hE.k hE.ent.ly hE.ent.aff (fun hf => ?_) h
    by_cases hnw : NoWake st s
    · exact irq_acc_fire_nw ar hA hK hE.k hE.ent.ly hE.ent.aff hE.ent.nth hf hnw h
    · obtain ⟨n1, e1, r1⟩ := irqPlan_nsl hA hE.k hE.ent.ly hOL hf h
      have hPL' : PlanLk (lkNS K lk) pl := fun x =>
        ⟨fun q => ⟨(hPL x).1 q, n1 q⟩, fun q => ⟨(hPL x).2.1 q, e1 q⟩, fun q => ⟨(hPL x).2.2 q, r1 q⟩⟩
      obtain ⟨U, hU, hb⟩ := hUB s hE
      exact irq_acc_fire_wk2 ar hA hK hE.k hE.ent.ly hE.ent.aff hE.ent.nth hOL hPL'
        (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) (hSL s hE).v (hSL s hE).h
        (irq_rvi_run ar hA hE.ent.inv (hRVe s hE) hf h) (hRVe s hE) hf hnw h
  · intro s x hp hx
    have hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s := hp
    exact not_slot_of_core (hE.ent.dec hx).2.1

end irq

/-- **A word `ownV` gives a core is no slot word** (a VCPU word has region `.none`; otherwise `own`). -/
theorem nsl_of_ownV_core {K : KLayoutV} (hK : OwnMapV.RegionOKV K) {m : U64 → U64} {b c : U64}
    (h : ownV K m b = .core c) : ¬ SlotWd K.toKLayout b := by
  rintro ⟨q, hq⟩
  unfold ownV at h
  split_ifs at h with hv
  · have e := hK.none _ _ (Classical.choose_spec hv)
    rw [hq] at e
    cases e
  · have h' : own K.toKLayout m b = .core c := by
      simp only [OwnMapV.ownT, hq] at h
      exact h
    exact not_slot_of_core h' ⟨q, hq⟩

section vt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **The VM-timer path keeps the slot words** (module section docstring): an accepted run runs on the store
guarded to `VxWS` at the empty lock map (`vt_acc`: user words, region `.none`, or core-owned words); a declined one
writes the node's two timestamp words. -/
theorem vt_kept (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : OwnMapV.RegionOKV K)
    (hU : OwnMapV.UserOKV K) (hLay : VxLay K) (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64) (irq : U64)
    (pl : localtimer.TimerIrqPlan) (n : U64)
    (hmA : ∀ s, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s →
      ∀ d, K.heap d = some .tcb → m0 (fld d OwnMap.oAFFINITY) = L.mem s (fld d OwnMap.oAFFINITY))
    (hEU : ∀ s b v, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    KeptP K.toKLayout (vt_localPathG (Locks := Locks) ar hmk hA hK hU hLay hNt m0 irq pl n hmA hEU hlk) := by
  refine LocalPath.keptOf _ K.toKLayout (vti_noZero irq pl n) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp h hr
    change b = true at hr
    subst hr
    change localvm.handle_vm_timer_irq_local st ar s a irq pl n = ok (true, s', a') at h
    have E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s := hp
    refine ⟨VxRS (st := st) K (fun _ _ => False) s, VxWS (st := st) K (fun _ _ => False) s,
      fun b hb => ⟨hb.1, ?_⟩, ?_⟩
    · rcases hb.2 with hu | hw
      · exact nsl_of_region (E.toVBase.lay.base.user b hu).1 (fun _ e => by cases e)
      · exact nsl_of_ownV_core hK (heldBy_bot hw)
    · change localvm.handle_vm_timer_irq_local (guard st (VxRS (st := st) K (fun _ _ => False) s)
        (VxWS (st := st) K (fun _ _ => False) s)) ar s a irq pl n = ok (true, s', a')
      exact vt_acc (Locks := fun _ _ => False) ar hA hK hNt E h
  · intro s x hp hx
    have E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s := hp
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact nsl_of_region (E.toVBase.nodeReg _ (by simp [layout.node.CUR_TIME])) (fun _ e => by cases e)
    · exact nsl_of_region (E.toVBase.nodeReg _ (by simp [layout.node.CONSUMED])) (fun _ e => by cases e)

end vt

/-! ## The slots of `fl4LocPB` -/

section slots
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The VM-fault slot of `fl4LocPB` keeps `MdbS`** (`vm_kept`; a frame slot). -/
theorem vmFSlotP_mdb (i : VmFArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots (fl4LocPB st ar hA hm (.inl i) K m hK) :=
  mdbKeep_of_kept hS <| SlotCPG.kept _ _ fun h =>
    have h' := h.toA hA hm
    vm_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) h'.base.lay hm h'.base.mA h'.base.uf

/-- **The VM ReplyRecv slot of `fl4LocPB` keeps `MdbS`** (`rr_kept`; a frame slot). -/
theorem rrSlotP_mdb (i : RrArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots (fl4LocPB st ar hA hm (.inr (.inl i)) K m hK) :=
  mdbKeep_of_kept hS <| SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    rr_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.hmA h'.huf

/-- **The `TCB_SetTimer` slot of `fl4LocPB` keeps `MdbS`** (`st_kept`; a frame slot). -/
theorem stSlotP_mdb (i : StArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots (fl4LocPB st ar hA hm (.inr (.inr (.inl i))) K m hK) :=
  mdbKeep_of_kept hS <| SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    st_kept i.n hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.base.eu h'.base.lk h'.base.nu

/-- **The `arm_vm_entry_ready` slot of `fl4LocPB` keeps `MdbS`** (`vre_kept`: it writes nothing). -/
theorem vreSlotP_mdb (j : VreArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) K m hK) :=
  mdbKeep_of_kept hS <| SlotVqP.kept (Y := vqSlotP st ar hA hm) (j := .inr (.inr j)) _ fun h =>
    vre_kept ar hm hK.1.base hK.2.base h

/-- **The NBWait slot of `fl4LocPB` keeps `MdbS`** (`nbw_kept`; a frame slot, gen 30). -/
theorem nbwSlotP_mdb (i : NbwArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inl i)))))) K m hK) :=
  mdbKeep_of_kept hS <| SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    nbw_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) h'.hLA i.number hm (fun _ e => e) h'.hmA h'.huf

/-- **The VM-timer path at a PTE layout keeps the slot words** (`vt_kept`; `vt_localPathP` narrows the entry states
of `vt_localPathG` and keeps its body). -/
theorem vtP_kept {j : VtArgA S} {Kp : KLayoutP} {m : U64 → U64} (hKp : OwnMapP.RegionOKP Kp)
    (hU : OwnMapV.UserOKV Kp.toKLayoutV) (h : VtPremVB st j Kp.toKLayoutV m) :
    KeptP Kp.toKLayout (vt_localPathP ar hm hA (EpochAP st) (fun _ _ h => h.1) hKp hU h) := by
  intro s a r hp hr
  obtain ⟨h1, h2, h3⟩ := hp
  have F := h.lv.facts
  exact vt_kept (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
    (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
    ar hm hA hKp.base hU F.1 F.2.2.1 m j.irq j.pl j.n h.hmA (fun _ _ v E hb hba => h.lv.wrA E hb hba v)
    (fun s _ v hb hba => (S1b.kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v) s a r
    (h1.toAP (fun _ _ h => h.1) hKp h.lv h2 h3) hr

/-- **The timer-interrupt slot of `fl4LocPB` keeps `MdbS`** (`irq_kept`, gen 30). -/
theorem irqSlotP_mdb (i : IrqArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inl i)))) K m hK) :=
  mdbKeep_of_kept hS <| SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    irq_kept hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.eu h'.lk h'.pl h'.ol h'.ub h'.sl h'.vc.rve hS

/-- **The VM-timer slot of `fl4LocPB` keeps `MdbS`** (`vt_kept`, gen 30). -/
theorem vtSlotP_mdb (j : VtArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) K m hK) :=
  mdbKeep_of_kept hS <| SlotVqP.kept (Y := vqSlotP st ar hA hm) (j := .inr (.inl j)) _ fun h =>
    vtP_kept st ar hA hm hK.1 hK.2.base h

end slots

/-! ## Entry states with the epoch data (gen 31)

A start of `fl4LocPB` is a `StartAtEP (EpochAP st)` (`Fl4StepPA.start`): its state is a path entry state as soon as
it carries the epoch data `GateEpPA (EpochAP st) K`, which the execution discharges at every start. The
`ARMVCPURun` exit's entry facts place the ASID pools only through the lock map (`VxPreR.tab`); their region comes
from the epoch data, so its slot lemma is stated over the entry states with `GateEpPA` (**`MdbKeepPE`**). Every
`MdbKeepP` gives `MdbKeepPE` (`MdbKeepP.toE`). -/

section genG
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64}
  {User : U64 → Prop}

/-- **`P` keeps the slot words of `K` from its entry states satisfying `G`.** -/
def KeptPG (K : KLayout) (P : E2E.LocalPath own cls ko User) (G : P.S → Prop) : Prop :=
  ∀ s a r, P.Pre s → G s → P.F P.ar P.st s a = ok r → ∀ b, Aligned b → SlotWd K b → P.L.mem r.2.1 b = P.L.mem s b

/-- **`P` keeps `MdbS` at `OS` from its entry states satisfying `G`.** -/
def MdbKeepPG (OS : Set U64) (P : E2E.LocalPath own cls ko User) (G : P.S → Prop) : Prop :=
  ∀ s a r, P.Pre s → G s → P.F P.ar P.st s a = ok r →
    @W7.R.ST.MdbS P.S P.st P.L OS s → @W7.R.ST.MdbS P.S P.st P.L OS r.2.1

/-- `KeptPG` at the entry states with the epoch data `GateEpPA Q K`. -/
def KeptPE (Q : KLayoutP → (U64 → U64) → Prop) (K : KLayoutP) (P : E2E.LocalPath own cls ko User) : Prop :=
  KeptPG K.toKLayout P fun s => @E2EPA.GateEpPA P.S P.st P.L Q K s

/-- **`MdbS` at `K`'s slots from the entry states with the epoch data `GateEpPA Q K`** (module section docstring). -/
def MdbKeepPE (Q : KLayoutP → (U64 → U64) → Prop) (K : KLayoutP) (P : E2E.LocalPath own cls ko User) : Prop :=
  MdbKeepPG K.toKLayout.slots P fun s => @E2EPA.GateEpPA P.S P.st P.L Q K s

theorem MdbKeepP.toE {Q : KLayoutP → (U64 → U64) → Prop} {K : KLayoutP} {P : E2E.LocalPath own cls ko User}
    (h : MdbKeepP K.toKLayout.slots P) : MdbKeepPE Q K P :=
  fun s a r hp _ hr => h s a r hp hr

/-- **`LocalPath.keptOf` from the entry states satisfying `G`.** -/
theorem LocalPath.keptOfG (P : E2E.LocalPath own cls ko User) (K : KLayout) (G : P.S → Prop) (hz : NoZero P.p)
    (hA : ∀ s a r, P.Pre s → G s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
      ∃ R W : U64 → Prop, (∀ b, W b → NSl K b) ∧ P.F P.ar (guard P.st R W) s a = ok r)
    (hD : ∀ s x, P.Pre s → G s → P.DS s x → ¬ SlotWd K x) : KeptPG K P G := by
  letI := P.L
  intro s a r hp hg h b hb hsl
  by_cases hac : P.Acc r.1
  · obtain ⟨R, W, hW, hgd⟩ := hA s a r hp hg h hac
    rw [P.isProg _ (Narrow.guard _ _ _) s (AltOf.pre hp) a] at hgd
    exact guard_frame (fun b hb => (hW b hb).1) hz hgd b hb (fun hw => (hW b hw).2 hsl)
  · have hgd := P.obl.dec hp h hac
    rw [P.isProg _ (Narrow.guard _ _ _) s (AltOf.pre hp) a] at hgd
    exact guard_frame (fun b hb => P.obl.aligned s b hp (Or.inr hb)) hz hgd b hb (fun hd => hD s b hp hg hd hsl)

/-- **`MdbS` from the kept slot words, from the entry states satisfying `G`** (P1's `MdbS.keep`). -/
theorem mdbKeepG_of_kept {K : KLayout} (hS : SlotLayK K) {P : E2E.LocalPath own cls ko User} {G : P.S → Prop}
    (h : KeptPG K P G) : MdbKeepPG K.slots P G := by
  letI := P.L
  exact fun s a r hp hg hr hM => W7.R.ST.MdbS.keep hM (@osKeep_of_words P.S P.st P.L K hS s r.2.1 (h s a r hp hg hr))

end genG

/-- **A lifted `vq` slot keeps the slot words from the entry states with the epoch data** where its path does. -/
theorem SlotVqP.keptE {ν : Type} (D : DfltA) (Y : SlotVqP ν) {j : ν} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K}
    (Q : KLayoutP → (U64 → U64) → Prop) (hX : ∀ h : Y.Prem j K.toKLayoutV m, KeptPE Q K (Y.path j K m hK h)) :
    KeptPE Q K (Y.lift D j K m hK) := by
  unfold SlotVqP.lift
  by_cases h : Y.Prem j K.toKLayoutV m
  · rw [dif_pos h]
    intro s a r hp hg hr
    exact hX h s a r hp.1 hg hr
  · rw [dif_neg h]
    intro s a r hp
    exact hp.elim

/-! ## The `ARMVCPURun` exit slot (gen 31)

Architect 14:49Z, item 1: the smaller lock map again. `vxa_accR` holds at any lock map whose `VxPreR` holds, so it is
run at `lkNS K Locks` (the held locks whose word is no slot word). `VxPreR` at `lkNS` (**`vxPreR_nsl`**): the VCPU
lock word `vc` is a VCPU word (region `.none`, `RegionOKV.none`); the ASID table and pool words `TabRd` reads are
region `.none` (**`TabNS`**), so a lock owning one is a VCPU (`rperm_nsl`). `TabNS` at an entry state with the epoch
data (**`gateEpPA_tabNS`**): the table words by `EpochA.tabW`; the pool words through the table words' agreement with
the epoch memory (`GateEpPA`, as `tabNoEA_carry`) and S1b's `asidPool_of_P1` at the epoch's typing state
(**`EpochA.poolW`**). Every written word is then a user word (region `.none`) or held under `lkNS` (no slot word,
**`nsl_of_heldV`**); a declined run writes the node's two timestamp words. -/

section vx
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A VCPU word of the layout is no slot word (region `.none`). -/
theorem vc_nsl {K : KLayoutV} (hK : OwnMapV.RegionOKV K) {v : U64} (hv : v ∈ K.vcpus) : ¬ SlotWd K.toKLayout v := by
  rintro ⟨q, hq⟩
  have e := hK.none v v ⟨hv, le_refl _, by omega⟩
  rw [hq] at e
  cases e

/-- **A read permission of a region-`.none` word survives dropping the slot locks**: its owner is the gate or a VCPU's
lock. -/
theorem rperm_nsl {K : KLayoutV} (hK : OwnMapV.RegionOKV K) {c : U64} {lk : U64 → Prop} {m : U64 → U64} {x : U64}
    (hx : region K.toKLayout x = .none) (h : RPerm (ownV K) c lk m x) :
    RPerm (ownV K) c (fun l => lk l ∧ ¬ SlotWd K.toKLayout l) m x := by
  have key : ∀ l, ownV K m x = .lock l → ¬ SlotWd K.toKLayout l := by
    intro l e
    unfold ownV at e
    split_ifs at e with hv
    · unfold OwnMapV.vcpuOwner at e
      split_ifs at e
      cases e
      exact vc_nsl hK (Classical.choose_spec hv).1
    · simp only [OwnMapV.ownT, hx, OwnMap.own] at e
      cases e
  rcases h with h | h
  · left
    generalize ownV K m x = o at h key ⊢
    cases o with
    | core d => exact h
    | lock l => exact ⟨h, key l rfl⟩
    | gate => exact h.elim
  · exact Or.inr h

/-- **A word held under a lock map of non-slot words is no slot word**, for `ownV` (`nsl_of_held`; a VCPU word has
region `.none`). -/
theorem nsl_of_heldV {K : KLayoutV} (hK : OwnMapV.RegionOKV K) (hS : SlotLayK K.toKLayout) {c : U64}
    {lk : U64 → Prop} (hlk : ∀ l, lk l → ¬ SlotWd K.toKLayout l) {m : U64 → U64} {b : U64}
    (h : HeldBy c lk (ownV K m b)) : ¬ SlotWd K.toKLayout b := by
  rintro ⟨q, hq⟩
  unfold ownV at h
  split_ifs at h with hv
  · have e := hK.none _ _ (Classical.choose_spec hv)
    rw [hq] at e
    cases e
  · have h' : HeldBy c lk (own K.toKLayout m b) := by
      simp only [OwnMapV.ownT, hq] at h
      exact h
    exact nsl_of_held hS hlk h' ⟨q, hq⟩

variable (st) in
/-- **The ASID table and the pools it names are region-`.none` words** at `s`. -/
def TabNS (K : KLayout) (s : S) : Prop :=
  ∀ hi : U64, hi.val < 128 → region K (atAF (L.ksb s) hi) = .none ∧
    (L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
      region K (peAF (L.mem s (atAF (L.ksb s) hi)) lo) = .none)

/-- **The pools an epoch's table names are region-`.none` words** (S1b's `asidPool_of_P1` at the epoch's typing
state, which agrees with the epoch memory on the table words). -/
theorem EpochA.poolW {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) {hi : U64} (hhi : hi.val < 128)
    (h0 : e (atAF K.ksb hi) ≠ 0#u64) {lo : U64} (hlo : lo.val < 512) :
    region K.toKLayout (peAF (e (atAF K.ksb hi)) lo) = .none := by
  obtain ⟨τ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, hKe, EI, PL, UB, hcs, hn, -, hag⟩ := h
  have tA := S1b.asidTab_of_P1 (Sl := OS) (U := ∅) EI.nil PL.nil hcs hn fun _ h => h
  have kb : K.ksb = L.ksb τ := by rw [hKe]; rfl
  have et : e (atAF (L.ksb τ) hi) = L.mem τ (atAF (L.ksb τ) hi) :=
    (hag _ (tA hi hhi).2 (by rw [hKe]; exact S1b.ubTab EI PL UB hhi)).symm
  rw [kb, et] at h0 ⊢
  have a := (S1b.asidPool_of_P1 (Sl := OS) (U := ∅) EI.nil PL.nil hcs hn (fun _ h => h) hi hhi h0 lo hlo).2.1
  rw [hKe]
  exact a

/-- **`TabNS` at an entry state with the epoch data** whose kernel base is the layout's (module section docstring). -/
theorem gateEpPA_tabNS {K : KLayoutP} {s : S} (G : E2EPA.GateEpPA st (EpochAP st) K s) (hkb : K.ksb = L.ksb s) :
    TabNS st K.toKLayout s := by
  obtain ⟨e, ⟨hE, -, -, -, hT, -, -⟩, hg⟩ := G
  intro hi hhi
  rw [← hkb]
  obtain ⟨ha, hu, hr, hv⟩ := hE.tabW hhi
  have hp := (hT hi hhi).1
  have ag : L.mem s (atAF K.ksb hi) = e (atAF K.ksb hi) := by
    refine hg _ ?_ ha hu
    have hns : ¬ OwnMapV.Special K.toKLayoutV (atAF K.ksb hi) := by
      rintro (hv' | ⟨t', hr', -⟩)
      · exact hv hv'
      · rw [hr] at hr'; cases hr'
    show OwnMapP.ownP K e _ = .gate
    rw [OwnMapP.ownP_off hp, OwnMapV.ownV_off hns]
    simp only [OwnMap.own, hr]
  refine ⟨hr, fun h0 lo hlo => ?_⟩
  rw [ag] at h0 ⊢
  exact hE.poolW hhi h0 hlo

variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}

/-- **The exit's entry facts at the lock map without slot locks** (module section docstring). -/
theorem vxPreR_nsl (hK : OwnMapV.RegionOKV K) (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hT : TabNS st K.toKLayout s) : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac (lkNS K.toKLayout Locks) vc s where
  toVxPre :=
    { toVBase := P.toVBase
      vcg := P.vcg
      lkv := fun h0 => ⟨P.lkv h0, vc_nsl hK (P.vcK h0)⟩
      vcK := P.vcK
      vof := P.vof }
  tab hi hhi :=
    ⟨⟨(P.tab hi hhi).1.1, (P.tab hi hhi).1.2.1, rperm_nsl hK (hT hi hhi).1 (P.tab hi hhi).1.2.2⟩,
      fun lo hlo hne => ⟨((P.tab hi hhi).2 lo hlo hne).1, ((P.tab hi hhi).2 lo hlo hne).2.1,
        rperm_nsl hK ((hT hi hhi).2 hne lo hlo) ((P.tab hi hhi).2 lo hlo hne).2.2⟩⟩
  asid := P.asid
  asidSep := P.asidSep
  hub := P.hub
  vfit := P.vfit
  gbind := P.gbind
  buf := P.buf

end vx

section vxs
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The `ARMVCPURun` exit path at a PTE layout keeps the slot words** from its entry states with the epoch data
(module section docstring): an accepted run runs on the store guarded to `VxWS` at `lkNS K Locks` (`vxa_accR` at
`vxPreR_nsl`); a declined one writes the node's two timestamp words. -/
theorem vx_kept {j : VxArgA S} {Kp : KLayoutP} {m : U64 → U64} (hK : ROKP Kp) (hS : SlotLayK Kp.toKLayout)
    (h : VxPremVB st ar j Kp.toKLayoutV m) :
    KeptPE (EpochAP st) Kp (vxa_localPathP st ar hA hm hK.v h.toA) := by
  have hKV : OwnMapV.RegionOKV Kp.toKLayoutV := hK.1.base
  refine LocalPath.keptOfG _ _ _ (vexitA_noZero j.vc j.stop j.w1 j.w2 j.w3 j.hvc) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp hG hr hb
    change b = true at hb
    subst hb
    change localvm.handle_arm_vcpu_run_exit_local st ar s a j.vc j.stop j.w1 j.w2 j.w3 j.hvc = ok (true, s', a') at hr
    have P : VxPreR st Kp.toKLayoutV j.T j.Cs j.Ω j.H j.Sg j.Rp j.Scs j.Nt j.Z j.Ac j.Locks j.vc s := hp.1.toVxPreR
    have P' := vxPreR_nsl hKV P (gateEpPA_tabNS hG P.kb)
    refine ⟨VxRS (st := st) Kp.toKLayoutV (lkNS Kp.toKLayout j.Locks) s,
      VxWS (st := st) Kp.toKLayoutV (lkNS Kp.toKLayout j.Locks) s, fun b hb => ⟨hb.1, ?_⟩, ?_⟩
    · rcases hb.2 with hu | hw
      · exact nsl_of_region (P.lay.base.user b hu).1 (fun _ e => by cases e)
      · exact nsl_of_heldV hKV hS (fun _ h => h.2) hw
    · change localvm.handle_arm_vcpu_run_exit_local (guard st
        (VxRS (st := st) Kp.toKLayoutV (lkNS Kp.toKLayout j.Locks) s)
        (VxWS (st := st) Kp.toKLayoutV (lkNS Kp.toKLayout j.Locks) s)) ar s a j.vc j.stop j.w1 j.w2 j.w3 j.hvc =
          ok (true, s', a')
      exact vxa_accR (st := st) (Locks := lkNS Kp.toKLayout j.Locks) hA h.hw hKV h.g0 s a _ P' hr rfl
  · intro s x hp _ hx
    have P : VxPreR st Kp.toKLayoutV j.T j.Cs j.Ω j.H j.Sg j.Rp j.Scs j.Nt j.Z j.Ac j.Locks j.vc s := hp.1.toVxPreR
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact nsl_of_region (P.toVBase.nodeReg _ (by simp [layout.node.CUR_TIME])) (fun _ e => by cases e)
    · exact nsl_of_region (P.toVBase.nodeReg _ (by simp [layout.node.CONSUMED])) (fun _ e => by cases e)

/-- **The `ARMVCPURun` exit slot of `fl4LocPB` keeps `MdbS`** from its entry states with the epoch data (`vx_kept`,
gen 31). -/
theorem vxSlotP_mdb (j : VxArgA S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepPE (EpochAP st) K
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) K m hK) :=
  mdbKeepG_of_kept hS <| SlotVqP.keptE (Y := vqSlotP st ar hA hm) (j := .inl j) _ _ fun h =>
    vx_kept st ar hA hm hK hS h

end vxs

/-! ## The syscall_local slot (gen 31)

Architect 14:49Z, item 2: the same lock-map method. The path's accepted run is `sl_pathObl_e`'s `acc` at the lock
map `lkNS K Locks`, given the entry records `SlPreB` / `SlEntJ` / `SlAccK` there (`SlHereJ` has no lock map). Their
lock fields name the locks fl4-sync holds: the handler endpoint and the ReplyRecv endpoint (heap endpoints, region
`.obj`), the reply objects (heap replies, `frp_of`), and in `Safe0` the block object of a queued thread
(**`sl_qnsl`**: P1's `EpsWit` at the prefix state makes a blocked thread's block object a heap endpoint or
notification, and the prefix keeps the thread's `STATE` / `BLOCK_OBJ`); the `STATE` / `BLOCK_OBJ` words in `SlWS`
are their home core's (`own_state_home`). So every lock they name is no slot word, and every written word is a user
word (region `.none`, `RegionOKX.kern`) or held under `lkNS` (`nsl_of_held`); a declined run writes the prefix words
(node or current-TCB region, `SlEntJ.dsR`). -/

section sl
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- A heap endpoint is no slot word. -/
theorem ep_nsl (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .ep) : ¬ SlotWd K p := by
  have r := (hX.epW p hp 0#u64 (by simp) (by simp)).1
  rw [SFF.wadd0'] at r
  exact nsl_of_region r (fun _ e => by cases e)

/-- A heap reply is no slot word. -/
theorem rp_nsl (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .reply) : ¬ SlotWd K p := by
  have r := (hX.rpW p hp 0#u64 (by simp) (by simp)).1
  rw [SFF.wadd0'] at r
  exact nsl_of_region r (fun _ e => by cases e)

/-- A heap notification is no slot word. -/
theorem ntfn_nsl (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .ntfn) : ¬ SlotWd K p := by
  have r := (hX.ntW p hp 0#u64 (by simp) (by simp)).1
  rw [SFF.wadd0'] at r
  exact nsl_of_region r (fun _ e => by cases e)

/-- `Safe0` at the lock map without slot locks, given that a queued thread's block object is no slot word. -/
theorem safe0_nsl {c : U64} {lk : U64 → Prop} {m : U64 → U64} {d : U64} (h : OwnMap.Safe0 c lk m d)
    (hq : OwnMap.QueuedState (m (fld d oSTATE)) → ¬ SlotWd K (m (fld d OwnMap.oBLOCK_OBJ))) :
    OwnMap.Safe0 c (fun l => lk l ∧ ¬ SlotWd K l) m d :=
  ⟨h.1, fun q => ⟨h.2 q, hq q⟩⟩

/-- A word of `SlWS` whose owner is no slot word's lock is in `SlWS` at `lkNS`. -/
theorem slWS_nsl {s : S} {x : U64} (hx : ∀ l, own K (L.mem s) x = .lock l → ¬ SlotWd K l)
    (h : SlWS (st := st) K Locks s x) : SlWS (st := st) K (lkNS K Locks) s x := by
  refine ⟨h.1, h.2.imp id fun hw => ?_⟩
  unfold WPerm at hw ⊢
  revert hw hx
  generalize own K (L.mem s) x = o
  intro hx hw
  cases o with
  | core d => exact hw
  | lock l => exact ⟨hw, hx l rfl⟩
  | gate => exact hw.elim

/-- A TCB's `STATE` / `BLOCK_OBJ` word in `SlWS` is in `SlWS` at `lkNS` (its owner is its home core). -/
theorem slWS_home_nsl (hK : RegionOK K) {s : S} {d : U64} (hd : K.heap d = some .tcb) {off : U64}
    (hoff : off = oSTATE ∨ off = OwnMap.oBLOCK_OBJ) (h : SlWS (st := st) K Locks s (fld d off)) :
    SlWS (st := st) K (lkNS K Locks) s (fld d off) :=
  slWS_nsl (fun l e => by rw [OwnMap.own_state_home hK hd hoff] at e; cases e) h

/-- **A queued thread's block object is no slot word** (module section docstring): P1's `EpsWit` at the prefix
state, whose `STATE` / `BLOCK_OBJ` the prefix keeps. -/
theorem sl_qnsl (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : RegionOKX K)
    (hSe : SlSets K T Rp Scs Nt H Z) (a0 : A) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hj : SlHereJ (st := st) K Z Scs found s) {d : U64} (hd : K.heap d = some .tcb)
    (hq : OwnMap.QueuedState (L.mem s (fld d oSTATE))) : ¬ SlotWd K (L.mem s (fld d OwnMap.oBLOCK_OBJ)) := by
  obtain ⟨X, a1, LP⟩ := lp_ex ar hSt hA E.hT E.hcT a0
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := E.hI a0 X a1 LP
  obtain ⟨Ep, EQ, -, -, -, -, c5, -, -, k0, -⟩ := hSQ.eps
  have hdT : d ∈ T := by
    rw [hSe.tcbs]
    show H d = some .tcb
    rw [← hSe.heap]
    exact hd
  have hc : K.heap (L.curW s) = some .tcb := hSe.tcb E.hcT
  have keep : ∀ o : U64, 224 ≤ o.val → o.val < 4096 → o.val % 8 = 0 → o.val ≠ 528 →
      L.mem X (core.num.U64.wrapping_add d o) = L.mem s (core.num.U64.wrapping_add d o) :=
    fun o h1 h2 h3 h4 => lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW d hd o h1 h2 h3).2.2
      (not_slDS_tcb hX E.hN E.hT E.hcT hc Hj.ksb Hj.cpu hd h1 h2 h3 h4)
  have eS : L.mem X (stA d) = L.mem s (fld d oSTATE) := by
    rw [OwnMap.stA_fld]
    exact keep oSTATE (by rw [OwnMap.oSTATE_val]; omega) (by rw [OwnMap.oSTATE_val]; omega)
      (by rw [OwnMap.oSTATE_val]) (by rw [OwnMap.oSTATE_val]; omega)
  have eB : L.mem X (blockA d) = L.mem s (fld d OwnMap.oBLOCK_OBJ) := by
    rw [OwnMap.blockA_fld]
    exact keep OwnMap.oBLOCK_OBJ (by rw [OwnMap.oBOBJ_val]; omega) (by rw [OwnMap.oBOBJ_val]; omega)
      (by rw [OwnMap.oBOBJ_val]) (by rw [OwnMap.oBOBJ_val]; omega)
  have hB : Blocked (L.mem X (stA d)) := by
    rw [eS]
    rcases hq with h | h
    · exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h]; simp [sched.TS_BLOCKED_ON_RECV])))
    · exact Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [h]; simp [sched.TS_BLOCKED_ON_NTFN])))
  have hE := (c5 d hdT (Set.notMem_empty d) hB).1
  rw [eB] at hE
  rcases (k0 _).1 hE with h | h
  · exact ep_nsl hX (by rw [hSe.heap]; exact h)
  · exact ntfn_nsl hX (by rw [hSe.heap]; exact h)

/-- **`SlPreB` at the lock map without slot locks** (module section docstring). -/
theorem slPreB_nsl (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K)
    (hSe : SlSets K T Rp Scs Nt H Z) (a0 : A) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hj : SlHereJ (st := st) K Z Scs found s) :
    SlPreB (st := st) ar K (lkNS K Locks) m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s :=
  have q := fun {d : U64} (hd : K.heap d = some .tcb) => sl_qnsl ar hSt hA hX hSe a0 E Hj hd
  { E with
    hSt := ⟨E.hSt.1, safe0_nsl E.hSt.2 (q E.hSt.1)⟩
    hSd := fun hS a X a1 LP {_p _b _d _r} hc =>
      have w := E.hSd hS a X a1 LP hc
      have hcT := hSe.tcb E.hcT
      ⟨w.1, safe0_nsl w.2.1 (q w.1),
        by rw [OwnMap.stA_fld]; exact slWS_home_nsl hK hcT (Or.inl rfl) (by rw [← OwnMap.stA_fld]; exact w.2.2.1),
        by rw [OwnMap.stA_fld]; exact slWS_home_nsl hK w.1 (Or.inl rfl) (by rw [← OwnMap.stA_fld]; exact w.2.2.2)⟩
    hSu := fun hS a X a1 LP u usc hc =>
      have w := E.hSu hS a X a1 LP u usc hc
      have hcT := hSe.tcb E.hcT
      ⟨w.1, safe0_nsl w.2.1 (q w.1),
        by rw [OwnMap.stA_fld]; exact slWS_home_nsl hK hcT (Or.inl rfl) (by rw [← OwnMap.stA_fld]; exact w.2.2.1),
        by rw [OwnMap.blockA_fld]; exact slWS_home_nsl hK hcT (Or.inr rfl) (by rw [← OwnMap.blockA_fld]; exact w.2.2.2.1),
        by rw [OwnMap.stA_fld]; exact slWS_home_nsl hK w.1 (Or.inl rfl) (by rw [← OwnMap.stA_fld]; exact w.2.2.2.2)⟩
    hlk := fun hS => ⟨E.hlk hS, ep_nsl hX (Hj.ep hS)⟩ }

/-- **`SlEntJ` at the lock map without slot locks** (the handler endpoint and the reply are heap objects). -/
theorem slEntJ_nsl (hX : RegionOKX K) {s : S} (N : SlEntJ (st := st) K Locks found s) :
    SlEntJ (st := st) K (lkNS K Locks) found s :=
  { N with
    lep := fun hS hE => ⟨N.lep hS hE, ep_nsl hX (N.hep hS hE)⟩
    lrp := fun hS => ⟨N.lrp hS, rp_nsl hX (N.hrp hS)⟩ }

/-- **`SlAccK` at the lock map without slot locks** (the receiver's reply is a heap reply, `frp_of`). -/
theorem slAccK_nsl (hA : P0.ArchTotal ar) (hX : RegionOKX K) (hSe : SlSets K T Rp Scs Nt H Z) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Ak : SlAccK (st := st) ar K Locks found s) : SlAccK (st := st) ar K (lkNS K Locks) found s :=
  { Ak with
    frl := fun hS a X a1 LP {_p _b _d _r} hc => ⟨Ak.frl hS a X a1 LP hc, rp_nsl hX (frp_of ar hA hSe E hS LP hc)⟩ }

/-- **The syscall_local path keeps the slot words** (module section docstring): an accepted run runs on the store
guarded to `SlWS` at `lkNS K Locks` (`sl_pathObl_e`'s `acc` at `slPreB_nsl` / `slEntJ_nsl` / `slAccK_nsl`); a
declined one writes the prefix words. -/
theorem sl_kept (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K)
    (hU : E2E.UserOK K) (hm : E2E.MasksWr st) (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) (hS : SlotLayK K) :
    KeptP K (sl_localPathG2 ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf hNk) := by
  refine LocalPath.keptOf _ K (sl_noZero n found) ?_ ?_
  · rintro s a ⟨b, s', a'⟩ hp h hr
    change b = true at hr
    subst hr
    refine ⟨SlRS (st := st) K (lkNS K Locks) s, SlWS (st := st) K (lkNS K Locks) s,
      fun b hb => ⟨hb.1, ?_⟩, ?_⟩
    · rcases hb.2 with hu | hw
      · exact fun ⟨q, hq⟩ => hX.kern b (by rw [hq]; intro e; cases e) hu
      · exact nsl_of_held hS (fun _ h => h.2) hw
    · exact (sl_pathObl_e ar hSt hA hK hX hU (sl_isProg S n found) (sl_noZero n found) hm hSe hUu a0 (P := P)
        (fun s hp => slPreB_nsl ar hSt hA hK hX hSe a0 (hPE s hp) (hHj s hp))
        (fun s hp => slEntJ_nsl hX (hEj s hp)) hHj
        (fun s hp => slAccK_nsl ar hA hX hSe (hPE s hp) (hAk s hp))).acc s a _ hp h rfl
  · intro s x hp hx
    rcases (hEj s hp).dsR x hx with ⟨c, e⟩ | e
    · exact nsl_of_region e (fun _ e => by cases e)
    · exact nsl_of_region e (fun _ e => by cases e)

end sl

section sls
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The syscall_local slot of `fl4LocPB` keeps `MdbS`** (`sl_kept`; a frame slot, gen 31). -/
theorem slSlotP_mdb (i : SlArgA S A) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout) :
    MdbKeepP K.toKLayout.slots (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inl i))))) K m hK) :=
  mdbKeep_of_kept hS <| SlotCPG.kept _ _ fun h =>
    have h' := h.toA
    sl_kept ar h'.hSt hA (vmapV.base _ hK.v) h'.hX (vmapV.user _ hK.v) hm h'.hSe h'.hUu i.a0 (fun _ e => e.1)
      (fun _ e => e.2.1) (fun _ e => e.2.2.1) (fun _ e => e.2.2.2) h'.huf h'.vc.nuk hS

end sls

end

end Fl4ProofsA64.P2.E2EVA
