/-
P3 (aarch64, A64-P3 Stage-3 integration step 1): **boot witnesses of the unified Stage-3 record** (`P3/Stage3A`) at
the concrete `w0` and `w1` (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores): **`boot_stage3_ex`** (`w0`, empty IPC ghosts)
and **`w1_stage3_ex`** (`w1` at `w1SUA`, the root IPC buffer tracked), with the entry-phase facts
(`JStage3EntryA`). The J5 / J7 slots are arbitrary, given a proof at the boot state.

The D1 clauses (`P3/Stage3FieldsA`) hold with no further hypothesis.

Hypotheses: the platform's node count is 128 (`hnc` / `hnn`), and `sl ≥ MIN_BUDGET` at `w1` (as
`w1_schedWitnessA`). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.Stage3DomIpiA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P3.PtCapBootA
import Fl4ProofsA64.P1.S1aCBootSym
import Fl4ProofsA64.P1.MdbBootInvA
import Fl4ProofsA64.P3.Stage3FBootA
import Fl4ProofsA64.P3.Stage3BootNullA
import Fl4ProofsA64.P3.JEntW0A
import Fl4ProofsA64.P3.W1UserBytesA
import Fl4ProofsA64.P3.TabOffW1A
import Fl4ProofsA64.P3.SlotCoverageBootA
import Fl4ProofsA64.P1.BootWit
import Fl4ProofsA64.P1.BootW1Items
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## The scheduler relation across the byte memory -/

section Um
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem Sched.SchedSRA.withUmA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) :
    SchedSRA st Z m κ s (Fl4ProofsA64.P3.withUmA σ um) :=
  { H with
    sch := { H.sch with }
    rest := { H.rest with }
    scr := { H.scr with }
    scp := { H.scp with }
    inv := H.inv.of_kheap rfl rfl
    run := H.run
    rd := H.rd }

end Um

/-- (record edit #8b-D) No `w1` heap object reached through the boot heap is a non-idle SC (`bootKA_scA` at `w1MA`,
which has `bootMA`'s idle SCs). -/
private theorem w1_bootKA_idleA {kb ib now mt : U64} {nc : Nat} (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.SchedContext} {n : Nat}
    (h : bootKA kb ib nc now mt p = some (.schedContext y n)) : ¬ Sched.NotIdleScA (w1MA ib nc) p :=
  fun hn => (Sched.bootKA_scA hnc h).2.2 ⟨hn.1, fun c hc => hn.2 c hc⟩

/-- Boot SC objects of size exponent 0 fit their heap objects (`HeapOK.scmin`); (record edit #8b-D) a non-idle one
(`NI`) fills a 128-byte object (`h7`). -/
private theorem scSize_of_zeroA {H : Heap} (hH : HeapOK H) {C : Set U64} (hs : H.scs = C)
    {k : Fl4SpecA64.ObjRef → Option Fl4SpecA64.KernelObject} {nm : U64 → Fl4SpecA64.ObjRef} {NI : U64 → Prop}
    (h0 : ∀ c ∈ C, ∀ x n, k (nm c) = some (.schedContext x n) → n = 0)
    (h7 : ∀ c ∈ C, ∀ x n, k (nm c) = some (.schedContext x n) → NI c → H.scBits c = 7) :
    ∀ c ∈ C, ∀ x n, k (nm c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c ∧ (NI c → n + Fl4SpecA64.minSchedContextBits = H.scBits c) := by
  intro c hc x n hk
  refine ⟨?_, fun hn => by rw [h0 c hc x n hk, h7 c hc x n hk hn]; rfl⟩
  rw [h0 c hc x n hk]
  rw [← hs] at hc
  obtain ⟨z, hz⟩ := hc
  have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
  have := hH.scmin c z hz
  rw [e]
  unfold Fl4SpecA64.minSchedContextBits
  omega

/-! ## The TCB relations of a boot TCB, from its words -/

/-- A TCB's word at offset `o`, read through any address of that value. -/
def TcbWordsA (mem : U64 → U64) (t : U64) (f : Nat → U64) : Prop :=
  ∀ (x : U64) (o : Nat), o < 4096 → o ≠ 3576 → x.val = t.val + o → mem x = f o

theorem tcbRels_of_wordsA {mem : U64 → U64} {t : U64} {f : Nat → U64} {x : Fl4SpecA64.Tcb} (ht : TcbAddr t)
    (W : TcbWordsA mem t f)
    (hst : (f 3328).val = tsCode x.tcbState)
    (hs : x.tcbState = .running ∨ x.tcbState = .idleThreadState)
    (hregs : ∀ r, (f (256 + 8 * (regIdxA r).val)).bv = x.tcbArch.tcbContext.userRegs r)
    (hprio : (f 3448).val = x.tcbPriority.toNat)
    (hfault : f 3376 = 0#u64) (hf : x.tcbFault = none)
    (hbnd : f 3368 = 0#u64) (hb : x.tcbBoundNotification = none) :
    TcbRelE ∅ mem t x ∧ TcbRel1 mem t x := by
  have wd : ∀ (K : U64) (o : Nat), K.val = o → o < 4096 → o ≠ 3576 →
      mem (core.num.U64.wrapping_add t K) = f o := fun K o hK h1 h2 =>
    W _ o h1 h2 (by rw [tfield_val ht (by omega), hK])
  have wreg : ∀ r, mem (Endp.regA t (regIdxA r)) = f (256 + 8 * (regIdxA r).val) := fun r => by
    have := regIdxA_lt r
    exact W _ _ (by omega) (by omega) (by rw [Endp.regA_val ht (regIdxA_lt r)]; omega)
  have est : mem (stA t) = f 3328 := by rw [stA_eq]; exact wd 3328#u64 3328 rfl (by omega) (by omega)
  have epr : mem (prioA t) = f 3448 := wd 3448#u64 3448 rfl (by omega) (by omega)
  have efa : mem (tFaultA t) = 0#u64 := (wd 3376#u64 3376 rfl (by omega) (by omega)).trans hfault
  have ebd : mem (tBoundA t) = 0#u64 := (wd 3368#u64 3368 rfl (by omega) (by omega)).trans hbnd
  have ebadge : (mem (badgeRegA t)).bv = badgeOf x := by
    rw [Endp.badgeRegA_eq_regA, wreg]; exact hregs _
  refine ⟨⟨by rw [est]; exact hst, ?_, ?_, ?_, ?_, fun r => by rw [wreg]; exact hregs r,
    by rw [epr]; exact hprio, ?_, ?_, ?_, ?_⟩, ⟨by rw [est]; exact hst, ?_, ebadge, by rw [epr]; exact hprio⟩⟩
  · intro e h; rcases hs with hs | hs <;> rw [hs] at h <;> cases h
  · intro e d h; rcases hs with hs | hs <;> rw [hs] at h <;> cases h
  · intro e r d h; rcases hs with hs | hs <;> rw [hs] at h <;> cases h
  · intro r h; rcases hs with hs | hs <;> rw [hs] at h <;> cases h
  · rw [efa, hf]; simp
  · rw [efa, hf]; simp
  · rw [ebd, hb]; simp [optRef]
  · unfold FaultRel; rw [hf, efa]; rfl
  · intro n h; rcases hs with hs | hs <;> rw [hs] at h <;> cases h

theorem idle_regsA (ib : U64) (c : Nat) (sc : Fl4SpecA64.ObjRef) (r : Fl4SpecA64.Register) :
    (tcbW ib c (256 + 8 * (regIdxA r).val)).bv = (idleTcbA sc).tcbArch.tcbContext.userRegs r := by
  cases r <;> rfl

theorem root_regsA (ib : U64) (r : Fl4SpecA64.Register) :
    (rtW ib (256 + 8 * (regIdxA r).val)).bv = rootTcbA.tcbArch.tcbContext.userRegs r := by
  cases r <;> rfl

theorem idle_relsA {mem : U64 → U64} {t ib : U64} {c : Nat} (sc : Fl4SpecA64.ObjRef) (ht : TcbAddr t)
    (W : TcbWordsA mem t (tcbW ib c)) : TcbRelE ∅ mem t (idleTcbA sc) ∧ TcbRel1 mem t (idleTcbA sc) :=
  tcbRels_of_wordsA ht W rfl (Or.inr rfl) (idle_regsA ib c sc) rfl rfl rfl rfl rfl

theorem root_relsA {mem : U64 → U64} {t ib : U64} (ht : TcbAddr t) (W : TcbWordsA mem t (rtW ib)) :
    TcbRelE ∅ mem t rootTcbA ∧ TcbRel1 mem t rootTcbA :=
  tcbRels_of_wordsA ht W rfl (Or.inl rfl) (root_regsA ib) rfl rfl rfl rfl rfl

section Words
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem w0_wordsA (P : BootLay kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) :
    ∃ c < nc, TcbWordsA (bL.mem (bootS kb ib nc r now mt)) t (tcbW ib c) := by
  obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P ht (K := 0#u64) (k := 0) rfl (by omega)
  refine ⟨c, hc, fun x o ho _ hx => ?_⟩
  exact (bootS_mem P x).trans (tcbV P hc ho (by omega))

theorem w1_wordsA (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) :
    ∃ c < nc, TcbWordsA (w1S kb ib nc r now mt sl uw).m t (tcbW ib c) := by
  obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 ht (K := 0#u64) (k := 0) rfl (by omega)
  refine ⟨c, hc, fun x o ho h' hx => ?_⟩
  have := P.w0.ibw
  have h0 := P.w0.ib4k
  by_cases hal : Aligned x
  · rw [w1S_m hal, w1M_idle P (by omega) (by omega) (by omega)]
    exact tcbV P.w0 hc ho (by omega)
  · have hn : ¬ x.val % 8 = 0 := hal
    exact (BS.m_un _ hal).trans (tcbW_un (by omega)).symm

theorem w1_rootWordsA (P : BootLay1 kb ib nc) : TcbWordsA (w1S kb ib nc r now mt sl uw).m (bwv RTb) (rtW ib) := by
  intro x o ho _ hx
  have hv : x.val = RTb + o := by rw [hx, vRT]
  by_cases hal : Aligned x
  · exact (w1S_m hal).trans (w1M_rt P ho hv)
  · have hn : ¬ x.val % 8 = 0 := hal
    exact (BS.m_un _ hal).trans (rtW_un (by omega)).symm

theorem w1_tvcpuA {t : U64} (P : BootLay1 kb ib nc) (ht : t ∈ (w1H kb ib nc).tcbs) (hp : TcbAddr t) :
    bL.mem (w1S kb ib nc r now mt sl uw) (core.num.U64.wrapping_add t 3664#u64) = 0#u64 := by
  rcases w1T P ht with h | rfl
  · obtain ⟨c, hc, W⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h
    exact (W _ 3664 (by norm_num) (by norm_num) (field_val hp (by decide))).trans (by simp [tcbW])
  · exact (w1_rootWordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P _ 3664 (by norm_num)
      (by norm_num) (field_val hp (by decide))).trans (by simp [rtW])

theorem w1_trunVcpuA {t : U64} (P : BootLay1 kb ib nc) (ht : t ∈ (w1H kb ib nc).tcbs) (hp : TcbAddr t) :
    bL.mem (w1S kb ib nc r now mt sl uw) (core.num.U64.wrapping_add t 3672#u64) = 0#u64 := by
  rcases w1T P ht with h | rfl
  · obtain ⟨c, hc, W⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h
    exact (W _ 3672 (by norm_num) (by norm_num) (field_val hp (by decide))).trans (by simp [tcbW])
  · exact (w1_rootWordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P _ 3672 (by norm_num)
      (by norm_num) (field_val hp (by decide))).trans (by simp [rtW])

end Words

/-! ## Boot caps -/

/-- No root CNode cap is an unmapped table or VSpace root cap. -/
def NoUnmCapA (c : capability.Cap) : Prop :=
  (∀ p asid va, c ≠ .PageTable p false asid va) ∧
  (∀ p asid, c ≠ .Pml4 p false asid) ∧
  (∀ p asid va, c ≠ .Ept p 0#u64 false asid va) ∧
  (∀ p asid, c ≠ .HighVSpace p false asid)

macro "nounm" : tactic => `(tactic| (unfold NoUnmCapA; refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> cases h))

theorem capOf_noUnmA (nc i : Nat) : NoUnmCapA (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> nounm
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; nounm
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> nounm
  · rw [tailC_big (by omega)]; nounm

/-! ## The D1 clauses at boot -/

/-- The idle clause from the boot view's idle objects. -/
private theorem idleAll_bootA {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA}
    {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit} {ib : U64} {nc : Nat}
    (SR : SchedSRA st Z m κ s σ) (hm : ∀ c, m.idleThreadOf c = specPtr (idleTA ib c))
    (hs : ∀ c, m.idleScOf c = specPtr (idleSA ib c)) (hCs : ∀ c ∈ Z.Cs, c.val < nc) (hL : BootLayA ib nc)
    (hn : Fl4SpecA64.fl4A64Platform.numNodes ≤ nc) : IdleAllA st ib.val (ib.val + nc * 8192) Z.Cs m s := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have e := specPtr_inj ((SR.sch.idleOf c hc).symm.trans (hm c.val))
    have := hCs c hc
    rw [e, idleTA_val' hL this]; omega
  · have e := specPtr_inj ((SR.sch.idleScOf c hc).symm.trans (hs c.val))
    have := hCs c hc
    rw [e, idleSA_val' hL this]; omega
  · have : c < nc := by omega
    exact ⟨idleTA ib c, hm c, by rw [idleTA_val' hL this]; omega, by rw [idleTA_val' hL this]; omega⟩

/-- A frame cap's base at `w1`: the extra BootInfo, the IPC buffer, the BootInfo frame or the image frame. -/
private def W1FrPtrA (v : Nat) : Prop := (EFb ≤ v ∧ v < EFb + 131072 ∧ v % 4096 = 0) ∨ v = IPb ∨ v = BIb ∨ v = IMb

/-- (E0.5) The addresses of the `w1` frames' 4 KiB ranges: no range key cap is based in one. -/
private def W1FrRngA (v : Nat) : Prop :=
  (EFb ≤ v ∧ v < EFb + 131072) ∨ (IPb ≤ v ∧ v < IPb + 4096) ∨ (BIb ≤ v ∧ v < BIb + 4096) ∨
    (IMb ≤ v ∧ v < IMb + 4096)

private theorem W1FrPtrA.rngIn {p v : Nat} (h : W1FrPtrA p) (h1 : p ≤ v) (h2 : v < p + 4096) : W1FrRngA v := by
  unfold W1FrPtrA at h
  unfold W1FrRngA
  have hE : EFb % 4096 = 0 := by norm_num
  rcases h with h | h | h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · subst h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · subst h; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · subst h; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- The shape of every `w1` cap: frames are normal frames at `W1FrPtrA`, the tables are `w1Tb`, no zombie, Stage-2 or
high-window cap, and no other range-key cap is based at a frame. -/
private def W1CapA : capability.Cap → Prop
  | .Frame p sz _ dev _ _ _ _ => dev = false ∧ W1FrPtrA p.val ∧ sz = .Small
  | .Thread p => ¬ W1FrRngA p.val
  | .CNode p _ _ _ => ¬ W1FrRngA p.val
  | .AsidPool p _ => ¬ W1FrRngA p.val
  | .SchedContext p _ => ¬ W1FrRngA p.val
  | .PageTable p _ _ _ => p ∈ w1Tb ∧ ¬ W1FrRngA p.val
  | .Pml4 p _ _ => p ∈ w1Tb ∧ ¬ W1FrRngA p.val
  | .Zombie .. => False
  | .Ept .. => False
  | .HighVSpace .. => False
  | c => ¬ RngKeyA c

private theorem notRk_physA {c : capability.Cap} (h : objects.cap_is_physical c = ok false) : ¬ RngKeyA c := by
  intro r
  rw [physA_eq] at h
  have := r.1
  rw [okinj h] at this
  exact Bool.false_ne_true this

private theorem w1CapA_nullA : W1CapA .Null := notRk_physA (by simp [objects.cap_is_physical])

private theorem w1CapA_frA {p v : Nat} (h : p < 2 ^ 64) (hp : W1FrPtrA p) : W1CapA (frC p v) :=
  ⟨rfl, by rw [bwv_val h]; exact hp, rfl⟩

private theorem w1CapA_capOfA (nc i : Nat) : W1CapA (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]
    interval_cases i
    all_goals dsimp only [fixC]
    all_goals norm_num only [if_true, if_false]
    all_goals first
      | exact w1CapA_nullA
      | exact w1CapA_frA (by norm_num) (by unfold W1FrPtrA; norm_num)
      | exact notRk_physA (by simp [objects.cap_is_physical])
      | (show ¬ W1FrRngA _; unfold W1FrRngA; simp only [vRT, vRR, vPL, vSC]; norm_num)
      | (refine ⟨?_, ?_⟩
         · show (bwv VSb).val = VSb ∨ _; exact Or.inl vVS
         · unfold W1FrRngA; simp only [vVS]; norm_num)
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]
    exact notRk_physA (by simp [objects.cap_is_physical])
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  unfold tailC
  split_ifs
  · exact ⟨Or.inr (Or.inl vL1), by unfold W1FrRngA; simp only [vL1]; norm_num⟩
  · exact ⟨Or.inr (Or.inr (Or.inl vL2)), by unfold W1FrRngA; simp only [vL2]; norm_num⟩
  · exact ⟨Or.inr (Or.inr (Or.inr vL3)), by unfold W1FrRngA; simp only [vL3]; norm_num⟩
  · exact w1CapA_frA (by omega) (Or.inl (by omega))
  · exact w1CapA_frA (by norm_num) (by unfold W1FrPtrA; norm_num)
  · exact fun r => by have := r.2.1; simp [isUtA] at this
  · exact w1CapA_nullA

/-- A cap of none of the four pointing kinds satisfies `CapKindA`. -/
private theorem capKind_otherA {H : Heap} {c : capability.Cap} (h1 : ∀ p b x y z w, c ≠ .Endpoint p b x y z w)
    (h2 : ∀ p b x y, c ≠ .Notification p b x y) (h3 : ∀ p g, c ≠ .Reply p g)
    (h4 : ∀ p sz, c ≠ .SchedContext p sz) (h5 : ∀ cpu, c ≠ .SchedControl cpu) : CapKindA H c :=
  ⟨fun p b x y z w e => absurd e (h1 p b x y z w), fun p b x y e => absurd e (h2 p b x y),
    fun p g e => absurd e (h3 p g), fun p sz e => absurd e (h4 p sz), fun cpu e => absurd e (h5 cpu)⟩

/-- Every root-CNode cap of `w1` has its heap object (`CapKindA`; the one pointing cap is the root SC). -/
private theorem w1_capKindA_capOfA (kb ib : U64) (nc i : Nat) (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) :
    CapKindA (w1H kb ib nc) (capOf nc i) := by
  have o : ∀ c : capability.Cap, (∀ p b x y z w, c ≠ .Endpoint p b x y z w) → (∀ p b x y, c ≠ .Notification p b x y) →
      (∀ p g, c ≠ .Reply p g) → (∀ p sz, c ≠ .SchedContext p sz) → (∀ cpu, c ≠ .SchedControl cpu) →
      CapKindA (w1H kb ib nc) c :=
    fun _ => capKind_otherA
  have sc : CapKindA (w1H kb ib nc) (.SchedContext (bwv SCb) 7#u64) :=
    ⟨fun _ _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e), fun _ _ e => (by cases e),
      fun p sz e => by injection e with e1 e2; subst e1 e2; exact w1H_sc, fun _ e => (by cases e)⟩
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]
    interval_cases i
    all_goals dsimp only [fixC]
    all_goals norm_num only [if_true, if_false]
    all_goals first
      | exact sc
      | (refine o _ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [frC])
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]
    refine ⟨fun _ _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e), fun _ _ e => (by cases e),
      fun _ _ e => (by cases e), fun cpu e => ?_⟩
    cases e
    rw [bwv_val (by have : i - 16 < 2 ^ 64 := lt_of_lt_of_le (by have := Fl4SpecA64.fl4A64Platform.numNodes_le; omega : i - 16 < 2 ^ 32) (by norm_num); exact this)]
    omega
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  unfold tailC
  split_ifs <;> refine o _ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [frC]

private theorem w1CapA_frPtrA {c : capability.Cap} (W : W1CapA c) (f : isFrA c = true) : W1FrPtrA (ptrA c).val := by
  cases c <;> try (simp [isFrA] at f; done)
  rename_i q sz r dev m ept a v
  rw [show ptrA (.Frame q sz r dev m ept a v) = q from ptrA_of rfl]
  exact W.2.1

private theorem w1CapA_rkPtrA {c : capability.Cap} (W : W1CapA c) (k : RngKeyA c) : ¬ W1FrRngA (ptrA c).val := by
  cases c with
  | Frame => exact absurd k.2.2 (by simp [isFrA])
  | Thread p => rw [show ptrA (.Thread p) = p from ptrA_of rfl]; exact W
  | CNode p r g gs => rw [show ptrA (.CNode p r g gs) = p from ptrA_of rfl]; exact W
  | AsidPool p b => rw [show ptrA (.AsidPool p b) = p from ptrA_of rfl]; exact W
  | SchedContext p z => rw [show ptrA (.SchedContext p z) = p from ptrA_of rfl]; exact W
  | PageTable p mp a v => rw [show ptrA (.PageTable p mp a v) = p from ptrA_of rfl]; exact W.2
  | Pml4 p mp a => rw [show ptrA (.Pml4 p mp a) = p from ptrA_of rfl]; exact W.2
  | Zombie => exact W.elim
  | Ept => exact W.elim
  | HighVSpace => exact W.elim
  | _ => exact absurd k W

/-- (E0.5) No range key cap's base lies inside a `w1` frame's range (all `w1` frames are 4 KiB). -/
private theorem w1CapA_intA {y z : capability.Cap} (Wy : W1CapA y) (fy : isFrA y = true) (Wz : W1CapA z)
    (k : RngKeyA z) : ¬ (baseA y < baseA z ∧ baseA z ≤ topA y) := by
  cases y <;> try (simp [isFrA] at fy; done)
  rename_i q sz r dev m ept a v
  obtain ⟨-, hp, hsz⟩ := Wy
  subst hsz
  have f := frA_size (ptr := q) (rights := r) (x3 := a) (x4 := v) (dv := dev) (x1 := m) (x2 := ept)
    (size := .Small) (bits := 12#u64) rfl
  have e12 : (12#u64 : U64).val = 12 := rfl
  have hq : q.val + 4096 < 2 ^ 64 := by
    unfold W1FrPtrA at hp
    omega
  have b1 : baseA (.Frame q .Small r dev m ept a v) = q.val := by unfold baseA; rw [f.1]
  have t1 : topA (.Frame q .Small r dev m ept a v) = q.val + 4095 := by
    unfold topA
    rw [f.1, f.2.1, wa_val, mskA_val (by rw [e12]; norm_num), e12]
    have h4 : (2 : Nat) ^ 12 - 1 = 4095 := by norm_num
    rw [h4]
    exact Nat.mod_eq_of_lt (by omega)
  rintro ⟨c1, c2⟩
  rw [b1] at c1
  rw [t1] at c2
  exact w1CapA_rkPtrA Wz k (W1FrPtrA.rngIn hp (by unfold baseA at c1; omega) (by unfold baseA at c2; omega))

section w1caps
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

private theorem w1CapA_osA (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ w1OS kb ib nc) :
    W1CapA (capA bst (w1S kb ib nc r now mt sl uw) u) := by
  rcases w1_capS P hu with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, -, -, -, h⟩ <;> rw [h]
  · exact w1CapA_nullA
  · exact w1CapA_capOfA _ _
  · exact w1CapA_capOfA _ _
  · exact w1CapA_capOfA _ _
  · exact ⟨rfl, by rw [vIP]; unfold W1FrPtrA; norm_num, rfl⟩
  · exact w1CapA_nullA

/-- **`w1` holds no device frame cap.** -/
theorem w1_noDevFrA (P : BootLay1 kb ib nc) {y p : U64} (hy : y ∈ w1OS kb ib nc) {size rights mapped ept asid va}
    (h : capA bst (w1S kb ib nc r now mt sl uw) y = .Frame p size rights true mapped ept asid va) : False := by
  have W := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
  rw [h] at W
  exact Bool.noConfusion W.1

/-- `CapTyA` at `w1`. -/
private theorem w1_capTyA (P : BootLay1 kb ib nc) (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) :
    CapTyA bst (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) := fun u hu => by
  have n : CapKindA (w1H kb ib nc) .Null :=
    capKind_otherA (fun _ _ _ _ _ _ h => (by cases h)) (fun _ _ _ _ h => (by cases h)) (fun _ _ h => (by cases h))
      (fun _ _ h => (by cases h)) (fun _ h => (by cases h))
  rcases w1_capS P hu with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, -, -, -, h⟩ <;> rw [h]
  · exact n
  · exact w1_capKindA_capOfA _ _ _ _ hnc
  · exact w1_capKindA_capOfA _ _ _ _ hnc
  · exact w1_capKindA_capOfA _ _ _ _ hnc
  · exact capKind_otherA (fun _ _ _ _ _ _ h => (by cases h)) (fun _ _ _ _ h => (by cases h)) (fun _ _ h => (by cases h))
      (fun _ _ h => (by cases h)) (fun _ h => (by cases h))
  · exact n

private theorem w1_bufOffA (P : BootLay1 kb ib nc) :
    BufOffA bst (w1ZA kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) w1BfA := by
  have bv : ∀ b, BufW w1BfA b → IPb ≤ b.val ∧ b.val < IPb + 1024 := by
    rintro b ⟨bp, hbp, k, hk, rfl⟩
    obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    dsimp only
    rw [bufW_ipb hk]; omega
  have kbR := P.kbR
  have ibR := P.ibR
  refine ⟨fun b hb => ?_, fun b hb h => ?_, fun b hb p hp o o1 _ e => ?_, fun _ _ v hv => absurd hv (Set.notMem_empty v),
    fun bp hbp => ?_⟩
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨b1, b2⟩ := bv b hb
    rcases hy with (hy | ⟨i, hi, rfl⟩) | ⟨i, hi, e⟩
    · rcases bootOS_val P.w0 hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;> omega
    · rw [slotRT hi] at h1; omega
    · omega
  · obtain ⟨b1, b2⟩ := bv b hb
    change VsFootA w1Pp w1Tb ∅ kb b at h
    cases h with
    | asid hi hh =>
      rw [atAF_valA (by omega) hh] at b1 b2; omega
    | pool p lo hp hl =>
      have e : p.val = PLb := hp
      rw [peAF_valA (by omega) hl] at b1 b2; omega
    | pt p i hp hi =>
      rcases w1Tb_val hp with e | e | e | e <;> rw [peAF_valA (by omega) hi] at b1 b2 <;> omega
    | high y i hy => exact absurd hy (Set.notMem_empty y)
  · obtain ⟨b1, b2⟩ := bv b hb
    have pg : p ∈ w1Pp ∨ p ∈ w1Tb := by
      rcases hp with hp | hp | hp | hp | ⟨_, hp, -⟩ | hp | ⟨_, hp, -⟩ | ⟨u, hu, hp⟩
      · exact Or.inl hp
      · exact Or.inr hp
      · exact absurd hp (Set.notMem_empty _)
      · exact absurd hp (Set.notMem_empty _)
      · exact absurd hp (Set.notMem_empty _)
      · exact absurd hp (Set.notMem_empty _)
      · exact absurd hp (Set.notMem_empty _)
      · have W := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu
        rcases hp with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [h] at W
        · exact Or.inr W.1
        · exact Or.inr W.1
        · exact W.elim
        · exact W.elim
        · exact W.elim
    have pv : p.val = PLb ∨ p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := by
      rcases pg with h | h
      · exact Or.inl h
      · exact Or.inr (w1Tb_val h)
    have ev : (core.num.U64.wrapping_add p o).val = p.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega
  · obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    have hsO : sbWordA (bwv RTb) ∈ w1OS kb ib nc := by
      refine Or.inl (Or.inr ⟨2#u64, by decide, ?_⟩)
      unfold sbWordA slotIdx layout.tcb.SLOT_BUFFER layout.cte.SIZE
      rfl
    have hc : capA bst (w1S kb ib nc r now mt sl uw) (sbWordA (bwv RTb)) = rtCapA 2 := by
      rw [← bufSlot_eqA, ← capAtA_eq (st := bst)]
      exact rt_capA P (by decide)
    have e2 : rtCapA 2 = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by simp [rtCapA]
    refine ⟨by rw [vIP], bwv RTb, w1H_rt, hsO, bwv IPb, .Small, 3#u64, false, false, 0#u64, bwv 0, 12#u64, hc.trans e2,
      by simp [capability.FrameSize.bits], fun k hk => ?_⟩
    have v := bufW_ipb hk
    have e12 : (12#u64 : U64).val = 12 := rfl
    refine ⟨?_, by rw [v, vIP]; omega, by rw [v, vIP, e12]; omega⟩
    unfold Aligned
    rw [v]
    have : IPb % 8 = 0 := by decide
    omega


/-- (record edit #8) **`bufVs` at `w1`**: the root IPC buffer is off the installed pool, its tables and the ASID
table. -/
private theorem w1_bufVsA (P : BootLay1 kb ib nc) :
    ∀ b, BufW w1BfA b → ¬ VsR (bL.ksb (w1S kb ib nc r now mt sl uw))
      (utVsPtA bst (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv (w1S kb ib nc r now mt sl uw))
      b := by
  intro b hb h
  have bv : IPb ≤ b.val ∧ b.val < IPb + 1024 := by
    obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
    obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    dsimp only
    rw [bufW_ipb hk]; omega
  obtain ⟨b1, b2⟩ := bv
  have kbR := P.kbR
  have ibR := P.ibR
  change VsR kb _ b at h
  rcases h with ⟨p, hp, o, h1, h2, e⟩ | ⟨o, o1, o2, -, e⟩
  · have pv : p.val = PLb ∨ p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := by
      rcases utVsPtA_sub hp with h | h
      · exact Or.inl (by rw [Fl4ProofsA64.P2.BootEpB.w1_pp P h]; exact vPL)
      · exact Or.inr (w1Tb_val h)
    have ev : (core.num.U64.wrapping_add p o).val = p.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega
  · have ev : (core.num.U64.wrapping_add kb o).val = kb.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega

end w1caps

/-! ## `w0` -/

/-- **`w0`'s heap is in the kernel window** (record edit #5), from the [P] layout facts `BootCanon` and the `2^44`
bound. -/
theorem boot_heapWinA {kb ib : U64} {nc : Nat} (P : BootLay kb ib nc) (Q : BootCanon kb ib nc)
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44) :
    ∀ p k, bootH kb ib nc p = some k →
      layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44 := by
  intro p k h
  have := Q.kbB; have := Q.ibB
  rcases bootH_pos P h with ⟨-, rfl, -, h1, h2⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
  · rw [show (2 : Nat) ^ (HKind.other 6).bits = 64 by simp [HKind.bits]]; omega
  · rw [show (2 : Nat) ^ (HKind.tcb).bits = 4096 by simp [HKind.bits]]; omega
  · rw [show (2 : Nat) ^ (HKind.sc 8).bits = 256 by simp [HKind.bits]]; omega

/-- **`w1`'s heap is in the kernel window** (record edit #5). -/
theorem w1_heapWinA {kb ib : U64} {nc : Nat} (P : BootLay1 kb ib nc) (Q : BootCanon kb ib nc)
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44) :
    ∀ p k, w1H kb ib nc p = some k →
      layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44 := by
  intro p k h
  have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  rcases w1H_pos P h with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, -, hj, -, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact boot_heapWinA P.w0 Q hk hi p k g
  · rw [show (2 : Nat) ^ (HKind.other 18).bits = 262144 by simp [HKind.bits]]; omega
  · rw [show (2 : Nat) ^ (HKind.tcb).bits = 4096 by simp [HKind.bits]]; omega
  · rw [show (2 : Nat) ^ (HKind.other 12).bits = 4096 by simp [HKind.bits]]; omega
  · rw [show (2 : Nat) ^ (HKind.sc 7).bits = 128 by simp [HKind.bits]]; omega
  · rw [show (2 : Nat) ^ (HKind.other 12).bits = 4096 by simp [HKind.bits]]; omega

/-- (record edit #6, item 12) A root frame page of `w1` is a spec non-device small data page. -/
theorem w1KA_frA {kb ib now mt sl : U64} {nc : Nat} {p : U64} (hp : FrPg p.val) :
    w1KA kb ib nc now mt sl (specPtr p) = some (.archObj (.dataPage false .armSmallPage)) := by
  have hT : p ∉ w1Tb := fun h => by have := w1Tb_val h; unfold FrPg at hp; omega
  unfold w1KA
  rw [fl4Ptr_specPtr, if_neg (by unfold FrPg at hp; omega), if_neg (by unfold FrPg at hp; omega),
    if_neg (by unfold FrPg at hp; omega), if_neg (by unfold FrPg at hp; omega), if_neg hT, if_pos hp]

/-- **F8 at `w0`** (vacuous: empty queues, the idle thread current, no blocked thread). -/
theorem boot_schedValidA (kb ib : U64) (nc : Nat) (now mt : U64) : SchedValidA (bootSA kb ib nc now mt) := by
  refine ⟨fun d p t h => ?_, fun _ h => absurd rfl h, fun t x c e1 e2 _ => ?_, fun t h => ?_⟩
  rotate_right
  · change t ∈ ([] : List _) at h; cases h
  · change t ∈ ([] : List _) at h; cases h
  · change bootKA kb ib nc now mt t = _ at e1
    unfold bootKA at e1
    split_ifs at e1 <;> cases e1
    simp [BlockedTsA, idleTcbA, Fl4SpecA64.defaultTcb] at e2

/-- **F8 at `w1`** (vacuous: empty queues, a switch pending, no blocked thread). -/
theorem w1_schedValidA (kb ib : U64) (nc : Nat) (now mt sl : U64) (uw : U64 → U64) :
    SchedValidA (w1SUA kb ib nc now mt sl uw) := by
  refine ⟨fun d p t h => ?_, fun e _ => ?_, fun t x c e1 e2 _ => ?_, fun t h => ?_⟩
  rotate_right
  · change t ∈ ([] : List _) at h; cases h
  · change t ∈ ([] : List _) at h; cases h
  · change Fl4SpecA64.SchedulerAction.switchThread _ = .resumeCurThread at e
    cases e
  · change w1KA kb ib nc now mt sl t = _ at e1
    unfold w1KA at e1
    split_ifs at e1
    all_goals first
      | (cases e1; simp [BlockedTsA, rootTcbA, Fl4SpecA64.defaultTcb] at e2; done)
      | (cases e1; done)
      | (unfold bootKA at e1
         split_ifs at e1 <;> cases e1
         simp [BlockedTsA, idleTcbA, Fl4SpecA64.defaultTcb] at e2)

theorem boot_stage3_ex {A : Type} (AR : A → HwRootA → Prop) {a : A} (r now mt : U64) (Lv : U64 → Nat)
    (hAR : AR a bootHwA) (hnc : 128 ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ 128) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (J5 J7 : JSlotA _)
    (h5 : J5 (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) (bootH 18446603337294938112#u64 18446603338368679936#u64 128)
      (bootOS 18446603337294938112#u64 18446603338368679936#u64 128) (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)
      (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) (bootMA 18446603338368679936#u64 128))
    (h7 : J7 (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) (bootH 18446603337294938112#u64 18446603338368679936#u64 128)
      (bootOS 18446603337294938112#u64 18446603338368679936#u64 128) (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)
      (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) (bootMA 18446603338368679936#u64 128)) :
    JStage3EntryA bst AR (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) (bootH 18446603337294938112#u64 18446603338368679936#u64 128)
      (bootOS 18446603337294938112#u64 18446603338368679936#u64 128) ∅ (bootH 18446603337294938112#u64 18446603338368679936#u64 128).scs ∅ ∅ Lv
      (18446603338368679936#u64 : U64).val ((18446603338368679936#u64 : U64).val + 128 * 8192) ∅ ∅ ∅ ∅ (fun _ => [])
      (bootSchedScCoreA 18446603338368679936#u64) 128 J5 J7 (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt) a
      (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) (bootMA 18446603338368679936#u64 128) := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  have P : BootLay 18446603337294938112#u64 18446603338368679936#u64 128 := bootLayC_ex
  have hsc : 18446603336221208576 < (18446603338368679936#u64 : U64).val ∨
      (18446603338368679936#u64 : U64).val + 128 * 8192 ≤ 18446603336221208576 := Or.inl (by rw [hi]; omega)
  have hsk : 18446603336221208576 < (18446603337294938112#u64 : U64).val ∨
      (18446603337294938112#u64 : U64).val + 788736 ≤ 18446603336221208576 := Or.inl (by rw [hk]; omega)
  obtain ⟨J, SI⟩ := boot_jEntA_ex (r := r) (now := now) (mt := mt) AR (a := a) Lv hAR
  have hL := bootLayA_of P hsc
  obtain ⟨SR, SC⟩ := w0_schedWitnessA (r := r) (now := now) (mt := mt) P hsc hsk hnc
  have hT : ∀ t ∈ (bootZA 18446603337294938112#u64 18446603338368679936#u64 128).T,
      t ∈ (bootH 18446603337294938112#u64 18446603338368679936#u64 128).tcbs := fun t ht => by rw [J.tcbs]; exact ht
  have TP : TcbPlaced (bootZA 18446603337294938112#u64 18446603338368679936#u64 128).T := fun t ht =>
    J.sys.ent.bxi.1.choose_spec.choose_spec.tcbs t (hT t ht)
  have idle : ∀ t ∈ (bootZA 18446603337294938112#u64 18446603338368679936#u64 128).T, ∃ sc,
      (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt).kheap (specPtr t) = some (.tcb (idleTcbA sc)) ∧
      TcbRelE ∅ (bL.mem (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)) t (idleTcbA sc) ∧
      TcbRel1 (bL.mem (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)) t (idleTcbA sc) := by
    intro t ht
    obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
    obtain ⟨c', hc', rfl⟩ := bootT_of hL (hT t ht)
    exact ⟨_, bootKA_tcb hL hc', idle_relsA _ (TP _ ht) W⟩
  have nul : ∀ u ∈ bootOS 18446603337294938112#u64 18446603338368679936#u64 128,
      capA bst (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt) u = .Null := Fl4ProofsA64.P1.W7.R.ST.BootWit.boot_null P
  have noFree : ∀ dev x, ¬ UtFreeA bst (bootOS 18446603337294938112#u64 18446603338368679936#u64 128)
      (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt) dev x := by
    rintro dev x ⟨u, hu, q, b, fi, d, hc, -⟩
    rw [nul u hu] at hc; cases hc
  have cur := w0_curTimingA (kb := 18446603337294938112#u64) (now := now) (mt := mt) hL
  have hK := bootKsA_of P hsk
  refine
    { toJEntA := J
      sr := SR
      scCov := SC
      scSize := scSize_of_zeroA J.sys.ent.heap J.scs (fun c hc x n hk => by
          change bootKA 18446603337294938112#u64 18446603338368679936#u64 128 now mt _ = _ at hk
          unfold bootKA at hk
          split_ifs at hk <;> cases hk <;> rfl)
        fun c hc x n hk hni => by
          change bootKA 18446603337294938112#u64 18446603338368679936#u64 128 now mt _ = _ at hk
          exact absurd hni (Sched.bootKA_scA hnc hk).2.2
      ep := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
        fun t ht => let ⟨_, hk, h, _⟩ := idle t ht; ⟨_, hk, h⟩, fun _ h => absurd h (Set.notMem_empty _)⟩
      ntfn := ⟨fun _ h => absurd h (Set.notMem_empty _), fun t ht => let ⟨_, hk, _, h⟩ := idle t ht; ⟨_, hk, h⟩⟩
      reply := ?_
      bufCover := ?_
      bufNative := J.tcbs ▸ w0_bufNativeA (r := r) (now := now) (mt := mt) P
      iplaced := ?_
      ipcPlace := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
        fun _ h => absurd h (Set.notMem_empty _), fun b ⟨_, h, _⟩ => absurd h (Set.notMem_empty _)⟩
      idleNoFault := w0_idleNoFaultA hL hnn
      mcp := w0_mcpRelA hL P hnc
      yieldRel := w0_yieldRelA hL P
      sinv := SI
      setsInH := ?_
      utIpc := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
        fun _ h => absurd h (Set.notMem_empty _)⟩
      ipcTh := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
        fun _ h => absurd h (Set.notMem_empty _)⟩
      deadExt := ?_
      specFree := ⟨fun p h => (noFree _ _ h).elim, fun _ _ _ p h => (noFree _ _ h).elim,
        fun _ _ p h => (noFree _ _ h).elim⟩
      utBlk := fun u hu q b fi d hc => by rw [nul u hu] at hc; cases hc
      unmPt := ⟨fun u hu p asid va hc => (by rw [nul u hu] at hc; cases hc),
        fun u hu p asid hc => (by rw [nul u hu] at hc; cases hc),
        fun u hu p asid va hc => (by rw [nul u hu] at hc; cases hc),
        fun u hu p asid hc => (by rw [nul u hu] at hc; cases hc)⟩
      tabS1 := fun q h => absurd h (Set.notMem_empty _)
      tabExt := ?_
      specZero := fun _ h => (noFree _ _ h).elim
      origLive := fun _ h => Bool.noConfusion h
      nullOrig := fun _ _ => rfl
      thPos := fun p z h => thPos_bootA h
      frBase := ⟨fun u hu _ _ f => by rw [nul u hu] at f; simp [isFrA] at f,
        fun u hu _ _ f => by rw [nul u hu] at f; simp [isFrA] at f,
        fun u hu _ _ _ _ _ _ hc => by rw [nul u hu] at hc; cases hc⟩
      devFr := fun u hu _ _ _ _ _ _ _ h => by rw [nul u hu] at h; cases h
      finCov := ⟨(boot_slotHeapCovA hL hK).cnode, (boot_slotHeapCovA hL hK).tcb⟩
      idleAll := idleAll_bootA SR (fun _ => rfl) (fun _ => rfl) (fun _ h => h) hL hnn
      ipcHeapCov := by
        refine ⟨fun p h => ?_, fun p h => ?_, fun p h => ?_⟩ <;>
          (unfold bootH ks64H at h; split_ifs at h <;> cases h)
      zombieNoVcpu := fun u hu _ _ h => by rw [nul u hu] at h; cases h
      zombieTcb := fun u hu _ _ h => by rw [nul u hu] at h; cases h
      bufOff := by
        have bw : ∀ a, ¬ BufW (∅ : Set (U64 × Fl4SpecA64.Word)) a := fun a ⟨_, h, _⟩ => h
        exact ⟨fun a h => (bw a h).elim, fun a h => (bw a h).elim, fun a h => (bw a h).elim,
          fun a h => (bw a h).elim, fun _ h => h.elim⟩
      vsOk := vrOK_monoPtA (boot_vrOK P) (utVsPtA_sub.trans (by rw [Set.union_empty]))
      bufAl := fun t ht y hy => by
        obtain ⟨sc, hk, -⟩ := idle t ht
        rw [hk] at hy
        cases hy
        simp [idleTcbA, Fl4SpecA64.defaultTcb]
      zombieBnd := fun u hu _ _ _ h => by rw [nul u hu] at h; cases h
      devUtOff := ⟨fun u hu _ _ _ h => (by rw [nul u hu] at h; cases h),
        fun u hu _ _ _ h => (by rw [nul u hu] at h; cases h),
        fun u hu _ _ _ h => (by rw [nul u hu] at h; cases h),
        fun u hu _ _ _ h => (by rw [nul u hu] at h; cases h)⟩
      sidle := boot_sidleA hL hK
      capTy := fun u hu => by
        rw [nul u hu]
        exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
          fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      scCpu := by
        rintro _ ⟨j, hj, rfl⟩
        have e : bootSchedScCoreA 18446603338368679936#u64 (idleSA 18446603338368679936#u64 j) = bwv j := by
          unfold bootSchedScCoreA
          rw [idleSA_val hL hj]
          exact congrArg bwv (by omega)
        rw [e, bwv_val (lt_of_lt_of_le hj (by norm_num))]
        omega
      scNZ := by
        rintro _ ⟨j, hj, rfl⟩ e
        have h0 := idleSA_val hL hj
        rw [e] at h0
        have : (0#u64 : U64).val = 0 := rfl
        omega
      vcRun := ⟨fun t ht => by
          obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
          rw [W (core.num.U64.wrapping_add t 3664#u64) 3664 (by norm_num) (by norm_num)
            (field_val (TP t ht) (by decide))]
          exact Or.inl (by simp [tcbW]),
        fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _), fun t ht => by
          obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
          rw [show runVcpuA t = core.num.U64.wrapping_add t 3672#u64 from rfl,
            W (core.num.U64.wrapping_add t 3672#u64) 3672 (by norm_num) (by norm_num)
            (field_val (TP t ht) (by decide))]
          exact Or.inl (by simp [tcbW]),
        fun t ht h0 => by
          obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
          rw [W (core.num.U64.wrapping_add t 3664#u64) 3664 (by norm_num) (by norm_num)
            (field_val (TP t ht) (by decide))] at h0
          exact absurd (by simp [tcbW]) h0⟩
      heapWin := boot_heapWinA P bootWinC_ex.1 bootWinC_ex.2.1 bootWinC_ex.2.2
      coresAll := fun k hk => ⟨bwv k, cs_mem P (lt_of_lt_of_le hk hnn),
        bwv_val (lt_of_lt_of_le (lt_of_lt_of_le hk hnn) (by norm_num))⟩
      ptCapIn := ptCapIn_w0A hL (bootWordsA_w0 (r := r) (now := now) (mt := mt) P hsc hsk)
      symL := boot_symL P
      fhOK := fun t ht => by
        obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P (hT t ht) (K := 0#u64) (k := 0) rfl (by omega)
        exact Or.inl (nul _ (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_FAULT_HANDLER,
          by simp [layout.tcb.SLOT_FAULT_HANDLER], rfl⟩))
      vfh := fun t ht => by
        obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P (hT t ht) (K := 0#u64) (k := 0) rfl (by omega)
        refine ⟨?_, ?_⟩
        · rw [nul _ (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_FAULT_HANDLER,
            by simp [layout.tcb.SLOT_FAULT_HANDLER], rfl⟩)]
          exact VfhC.null
        · rw [nul _ (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_TIMEOUT_HANDLER,
            by simp [layout.tcb.SLOT_TIMEOUT_HANDLER], rfl⟩)]
          exact VfhC.null
      zwf := fun y hy p zt n h => by
        rw [nul y ((Set.ext_iff.1 (bootOS_eq hL hK) y).1 hy)] at h; cases h
      schedValid := boot_schedValidA _ _ _ _ _
      utWin := fun u hu q b fi hc => by rw [nul u hu] at hc; cases hc
      devWin := fun u hu => ⟨fun q b fi hc => by (rw [nul u hu] at hc; cases hc),
        fun p sz r m e a v hc => by (rw [nul u hu] at hc; cases hc)⟩
      vcBack := fun v h => absurd h (Set.notMem_empty _)
      runBack := fun t ht h0 => by
        obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
        exact absurd ((W (runVcpuA t) 3672 (by norm_num) (by norm_num)
          (field_val (TP t ht) (K := 3672#u64) (by decide))).trans (by simp [tcbW])) h0
      vcSnap := VcpuStateSnapA.empty _ _
      vcOS := fun b ⟨v, hv, _⟩ => absurd hv (Set.notMem_empty _)
      userFr := fun u hu _ _ _ _ _ _ _ h => by rw [nul u hu] at h; cases h
      frTh := fun u hu _ _ _ _ _ _ _ _ h _ => by rw [nul u hu] at h; cases h
      bfSpec := fun _ h => absurd h (Set.notMem_empty _)
      vcSym1 := fun t ht h0 => by
        obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
        exact absurd ((W (core.num.U64.wrapping_add t 3664#u64) 3664 (by norm_num) (by norm_num)
          (field_val (TP t ht) (by decide))).trans (by simp [tcbW])) h0
      runVcpu := fun t ht h0 => by
        obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
        exact absurd ((W (runVcpuA t) 3672 (by norm_num) (by norm_num)
          (field_val (TP t ht) (K := 3672#u64) (by decide))).trans (by simp [tcbW])) h0
      vcSym2 := fun _ h => absurd h (Set.notMem_empty _)
      blkQ := ⟨fun t ht x hx e hb => by
          obtain ⟨sc, hk', -⟩ := idle t ht
          rw [hk'] at hx
          cases hx
          simp [idleTcbA, Fl4SpecA64.epBlocked] at hb,
        fun t ht x hx p hb => by
          obtain ⟨sc, hk', -⟩ := idle t ht
          rw [hk'] at hx
          cases hx
          simp [idleTcbA] at hb⟩
      curVcpuNone := rfl
      ipcSorted := ⟨fun _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _), fun _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _)⟩
      activeReplyScs := boot_actRepA hL hK
      domOK := Sched.boot_ndOKA (r := r) (now := now) (mt := mt) hr (by rw [hk]; norm_num) (by rw [hk])
        (le_antisymm hnc hnn) (le_refl _)
      ipiZero := Sched.boot_ipiZeroA (r := r) (now := now) (mt := mt) (by rw [hk]; norm_num) (by norm_num)
      bufVs := fun _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _)
      j5 := h5
      j7 := h7
      sact := boot_sactA hL hK
      curInv := cur.1
      offOK := cur.2.1
      offReady := cur.2.2.1
      actIdle := cur.2.2.2
      curScNotIdle := fun h => absurd rfl h
      validTime := BitVec.le_refl _ }
  · refine ⟨fun c hc => ?_, fun _ _ _ _ _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩
    obtain ⟨x, n, hk, -⟩ := SR.scr.sc c hc
    refine ⟨⟨x, n, hk, ?_⟩, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    change bootKA 18446603337294938112#u64 18446603338368679936#u64 128 now mt _ = _ at hk
    unfold bootKA at hk
    split_ifs at hk <;> cases hk <;> rfl
  · intro t ht x b sb w hk hb _
    obtain ⟨sc, hk', -⟩ := idle t ht
    rw [hk'] at hk; cases hk
    cases hb
  · have e : ∀ x : U64, x ∈ (∅ : Set U64) → False := fun _ h => h
    have bw : ∀ a, ¬ BufW (∅ : Set (U64 × Fl4SpecA64.Word)) a := fun a ⟨_, h, _⟩ => h
    exact ⟨⟨TP, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim⟩,
      ⟨TP, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim,
        fun _ h => (e _ h).elim, fun a h => (bw a h).elim, fun a h => (bw a h).elim, fun a h => (bw a h).elim,
        fun a h => (bw a h).elim, fun _ h => absurd h (Set.notMem_empty _)⟩,
      fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim⟩
  · refine ⟨fun p h => ?_, fun p h => ?_⟩
    · rcases h with ((h | h) | h) | h <;> exact absurd h (Set.notMem_empty _)
    · rcases h with h | h <;> exact absurd h (Set.notMem_empty _)
  · refine ⟨fun v h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _), fun i p h => ?_,
      fun t ht _ => ?_, fun v h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩
    · simp [bootSA, Fl4SpecA64.initASt] at h
      cases h
    · obtain ⟨c, hc, W⟩ := w0_wordsA (r := r) (now := now) (mt := mt) P (hT t ht)
      rw [W (core.num.U64.wrapping_add t 3664#u64) 3664 (by norm_num) (by norm_num)
        (field_val (TP t ht) (by decide))]
      simp [tcbW]
  · refine ⟨fun q h => ?_, fun p h => ?_⟩
    · rcases h with (h | ⟨_, h, -⟩) | ⟨_, h, -⟩ <;> exact absurd h (Set.notMem_empty _)
    · rcases h with h | h | h <;> exact absurd h (Set.notMem_empty _)

/-! ## `w1` -/

/-- **`w1_stage3_ex` at any core count `nc`** equal to the platform's (`hnc` / `hnn`), over any layout that is
`BootLay1`, canonical (`BootCanon`), inside the `2^44` kernel window and off the global user VSpace page. -/
theorem w1_stage3 {kb ib : U64} {nc : Nat} (P : BootLay1 kb ib nc) (Q : BootCanon kb ib nc)
    (hkw : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hiw : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576)
    (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576)
    {A : Type} (AR : A → HwRootA → Prop) {a : A} (r now mt sl : U64) (uw : U64 → U64)
    (hAR : AR a bootHwA) (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ nc) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (J5 J7 : JSlotA _)
    (h5 : J5 (w1ZA kb ib nc) (w1H kb ib nc)
      (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw)
      (w1SUA kb ib nc now mt sl uw) (w1MA ib nc))
    (h7 : J7 (w1ZA kb ib nc) (w1H kb ib nc)
      (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw)
      (w1SUA kb ib nc now mt sl uw) (w1MA ib nc)) :
    JStage3EntryA bst AR (w1ZA kb ib nc) (w1H kb ib nc)
      (w1OS kb ib nc) w1U (w1H kb ib nc).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv
      (ib : U64).val ((ib : U64).val + nc * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
      (w1SchedScCoreA ib) nc J5 J7 (w1S kb ib nc r now mt sl uw) a
      (w1SUA kb ib nc now mt sl uw) (w1MA ib nc) := by
  have J := JEntA_withUmA (w1_jEntA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (bootLayA_of P.w0 hsc)
    (bootKsA_of P.w0 hsk) P (bootWordsA_w0 (r := r) (now := now) (mt := mt) P.w0 hsc hsk) AR (a := a) hAR) (userBytesA uw)
  have SI := SInvXA_withUmA (w1_sinvXA (now := now) (mt := mt) (sl := sl) (bootLayA_of P.w0 hsc)
    (bootKsA_of P.w0 hsk) P) (userBytesA uw)
  have hL := bootLayA_of P.w0 hsc
  have hK := bootKsA_of P.w0 hsk
  obtain ⟨SR, SC⟩ := w1_schedWitnessA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hsc hsk hnc hnn hsl
  have TP : TcbPlaced (w1ZA kb ib nc).T := fun t ht =>
    J.sys.ent.bxi.1.choose_spec.choose_spec.tcbs t (by rw [J.tcbs]; exact ht)
  have tcbs : ∀ t ∈ (w1ZA kb ib nc).T, ∃ x,
      (w1SUA kb ib nc now mt sl uw).kheap (specPtr t) = some (.tcb x) ∧
      TcbRelE ∅ (bL.mem (w1S kb ib nc r now mt sl uw)) t x ∧
      TcbRel1 (bL.mem (w1S kb ib nc r now mt sl uw)) t x := by
    intro t ht
    have htp := TP t ht
    change t ∈ (w1H _ _ _).tcbs at ht
    rcases w1T P ht with h | rfl
    · obtain ⟨c, hc, W⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h
      obtain ⟨c', hc', rfl⟩ := bootT_of hL h
      exact ⟨_, w1KA_idle hL P hc', idle_relsA _ htp W⟩
    · exact ⟨_, w1KA_rt, root_relsA htp (w1_rootWordsA P)⟩
  have C := w1SA_cs (now := now) (mt := mt) (sl := sl) hL hK P
  have free : ∀ dev x, UtFreeA bst (w1OS kb ib nc)
      (w1S kb ib nc r now mt sl uw) dev x → UTb ≤ x ∧ x < UTb + 1048576 := by
    rintro dev x ⟨u, hu, q, b, fi, d, hc, -, h1, h2⟩
    obtain ⟨-, rfl, rfl, rfl, -⟩ := w1_ut P hu hc
    rw [vUT] at h1 h2
    have e0 : (0#u64 : U64).val = 0 := rfl
    have e20 : (20#u64 : U64).val = 20 := rfl
    rw [e0] at h1; rw [e20] at h2
    exact ⟨by omega, by simpa using h2⟩
  have cur := w1_curTimingA (kb := kb) (now := now) (mt := mt) (sl := sl) hL P
  have yl := w1_yieldRelA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL P
  have e : ∀ x : U64, x ∈ (∅ : Set U64) → False := fun _ h => h
  refine
    { toJEntA := J
      sr := SR.withUmA (userBytesA uw)
      scCov := SC
      scSize := scSize_of_zeroA J.sys.ent.heap J.scs (fun c hc x n hk => by
          change w1KA kb ib nc now mt sl _ = _ at hk
          unfold w1KA at hk
          split_ifs at hk <;> first
            | (cases hk; rfl)
            | (cases hk)
            | (unfold bootKA at hk; split_ifs at hk <;> cases hk <;> rfl))
        fun c hc x n hk hni => by
          change w1KA kb ib nc now mt sl _ = _ at hk
          unfold w1KA at hk
          split_ifs at hk with g1 g2 g3
          · cases hk
          · cases hk
          · -- the root SC: `c` is `SCb`, a 128-byte object
            have hn : scNameA (w1MA ib nc) c = specPtr c := by
              unfold scNameA
              split_ifs with e
              · exact absurd (show scNameA (w1MA ib nc) c = Fl4SpecA64.idleScPtr by
                  unfold scNameA; rw [if_pos e]) hni.1
              · rfl
            rw [hn, fl4Ptr_specPtr] at g3
            have ec : c = bwv SCb := UScalar.eq_of_val_eq (by rw [g3, vSC])
            rw [ec]
            exact Heap.scBits_eq w1H_sc
          all_goals first
            | (cases hk)
            | exact absurd hni (w1_bootKA_idleA hnc hk)
      ep := ⟨fun _ h => (e _ h).elim, fun _ h => (e _ h).elim,
        fun t ht => let ⟨_, hk, h, _⟩ := tcbs t ht; ⟨_, hk, h⟩, w1_bufRelA P⟩
      ntfn := ⟨fun _ h => (e _ h).elim, fun t ht => let ⟨_, hk, _, h⟩ := tcbs t ht; ⟨_, hk, h⟩⟩
      reply := ?_
      bufCover := w1_bufCoverA hL hK P
      bufNative := w1_bufNativeA P
      iplaced := ?_
      ipcPlace := ⟨fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, ?_⟩
      idleNoFault := w1_idleNoFaultA hL P hnn
      mcp := w1_mcpRelA hL P hnc
      yieldRel := { tcb := yl.tcb, toSc := yl.toSc, frm := yl.frm }
      sinv := SI
      setsInH := ?_
      utIpc := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
        fun _ h => absurd h (Set.notMem_empty _)⟩
      ipcTh := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
        fun _ h => absurd h (Set.notMem_empty _)⟩
      deadExt := ?_
      specFree := ?_
      utBlk := ?_
      unmPt := ?_
      tabS1 := fun q hq => tabOff_w1A hL hK P hq
      tabExt := ?_
      specZero := ?_
      origLive := fun x h => by
        change (w1SA kb ib nc now mt sl).isOriginalCap x = true at h
        rw [C.orig] at h
        unfold w1OrigA at h
        split_ifs at h with hx
        refine ⟨bwv RRb, hx.1, Or.inl ?_⟩
        rw [hx.2]
        exact w1ThA_rr (kb := kb) (ib := ib) (nc := nc)
      nullOrig := fun x h => w1_nullOrigA C x h
      thPos := fun p z h => thPos_w1A h
      frBase := ⟨fun y hy z hz f k e => by
        have Wy := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
        have Wz := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hz
        exact w1CapA_rkPtrA Wz k (e ▸ W1FrPtrA.rngIn (w1CapA_frPtrA Wy f) (le_refl _) (Nat.lt_add_of_pos_right (by norm_num))),
        fun y hy z hz f k => by
          have Wy := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
          have Wz := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hz
          exact w1CapA_intA Wy f Wz k,
        fun y hy p rt mp e asid va hcy => by
          have Wy := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
          rw [hcy] at Wy
          exact absurd Wy.2.2 (fun h => by cases h)⟩
      devFr := fun u hu p _ _ _ _ _ _ h => by
        have W := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu
        rw [h] at W
        exact Bool.noConfusion W.1
      finCov := ⟨(w1_slotHeapCovA hL hK).cnode, (w1_slotHeapCovA hL hK).tcb⟩
      idleAll := idleAll_bootA (SR.withUmA (userBytesA uw)) (fun _ => rfl) (fun _ => rfl) (fun _ h => h) hL hnn
      ipcHeapCov := by
        refine ⟨fun p h => ?_, fun p h => ?_, fun p h => ?_⟩ <;>
          (unfold w1H bootH ks64H at h; split_ifs at h <;> cases h)
      zombieNoVcpu := fun u hu _ _ h => by
        have W := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu
        rw [h] at W
        exact W.elim
      zombieTcb := fun u hu _ _ h => by
        have W := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu
        rw [h] at W
        exact W.elim
      bufOff := w1_bufOffA P
      vsOk := vrOK_monoPtA (w1_vrOK P) (utVsPtA_sub.trans (Set.union_subset (fun p hp => Or.inr (Or.inl (by rw [Fl4ProofsA64.P2.BootEpB.w1_pp P hp]; exact vPL)))
        (fun p hp => by rcases hp with h | h | h | h
                        exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
                          Or.inr (Or.inr (Or.inr (Or.inr h)))])))
      bufAl := fun t ht y hy => by
        change t ∈ (w1H _ _ _).tcbs at ht
        rcases w1T P ht with h | rfl
        · obtain ⟨c, hc, -⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h
          obtain ⟨c', hc', rfl⟩ := bootT_of hL h
          change (w1KA _ _ _ _ _ _) _ = _ at hy
          rw [w1KA_idle hL P hc'] at hy
          cases hy
          simp [idleTcbA, Fl4SpecA64.defaultTcb]
        · change (w1KA _ _ _ _ _ _) _ = _ at hy
          rw [w1KA_rt] at hy
          cases hy
          rfl
      zombieBnd := fun u hu _ _ _ h => by
        have W := w1CapA_osA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu
        rw [h] at W
        exact W.elim
      devUtOff := by
        have nd : ∀ u ∈ w1OS kb ib nc, ∀ q b fi,
            capA bst (w1S kb ib nc r now mt sl uw) u ≠ .Untyped q b fi true :=
          fun u hu _ _ _ h => Bool.noConfusion (w1_ut P hu h).2.2.2.2
        exact ⟨fun u hu q b fi h => (nd u hu q b fi h).elim, fun u hu q b fi h => (nd u hu q b fi h).elim,
          fun u hu q b fi h => (nd u hu q b fi h).elim, fun u hu q b fi h => (nd u hu q b fi h).elim⟩
      sidle := (w1_sidleA (now := now) (mt := mt) (sl := sl) hL hK P).congr rfl rfl (BitVec.le_refl _)
      capTy := w1_capTyA P hnc
      scCpu := fun c hc => by
        unfold w1SchedScCoreA
        split_ifs with h
        · exact Fl4SpecA64.fl4A64Platform.numNodes_pos
        · rcases w1H_scs P hc with ⟨hb, -⟩ | ⟨hv, -⟩
          · obtain ⟨j, hj, hval, -⟩ := memS P.w0 hb
            have e : bootSchedScCoreA ib c = bwv j := by
              unfold bootSchedScCoreA
              rw [hval]
              exact congrArg bwv (by omega)
            rw [e, bwv_val (lt_of_lt_of_le hj (le_trans P.w0.nc128 (by norm_num)))]
            omega
          · exact absurd (UScalar.eq_of_val_eq (hv.trans vSC.symm)) h
      scNZ := fun c hc e => by
        have : (0#u64 : U64).val = 0 := rfl
        subst e
        rcases w1H_scs P hc with ⟨hb, -⟩ | ⟨hv, -⟩
        · obtain ⟨j, -, hval, -⟩ := memS P.w0 hb
          omega
        · omega
      vcRun := ⟨fun t ht => Or.inl (w1_tvcpuA P (by rw [J.tcbs]; exact ht) (TP t ht)),
        fun _ h => (e _ h).elim, fun _ h => (e _ h).elim,
        fun t ht => Or.inl (w1_trunVcpuA P (by rw [J.tcbs]; exact ht) (TP t ht)),
        fun t ht h0 => absurd (w1_tvcpuA P (by rw [J.tcbs]; exact ht) (TP t ht)) h0⟩
      heapWin := w1_heapWinA P Q hkw hiw
      coresAll := fun k hk => ⟨bwv k, cs_mem P.w0 (lt_of_lt_of_le hk hnn),
        bwv_val (lt_of_lt_of_le (lt_of_lt_of_le hk hnn) (le_trans P.w0.nc128 (by norm_num)))⟩
      ptCapIn := ptCapIn_w1A hL hK P
      symL := w1_symL P
      fhOK := fun t ht => by
        have ht' : t ∈ (w1H kb ib nc).tcbs := by rw [J.tcbs]; exact ht
        rcases w1T P ht' with h | rfl
        · obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 h (K := 0#u64) (k := 0) rfl (by omega)
          exact Or.inl (cap_idle P (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_FAULT_HANDLER,
            by simp [layout.tcb.SLOT_FAULT_HANDLER], rfl⟩))
        · have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
          have h := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
            (i := layout.tcb.SLOT_FAULT_HANDLER) (by omega)
          rw [e3, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
          exact Or.inl h
      vfh := fun t ht => by
        have ht' : t ∈ (w1H kb ib nc).tcbs := by rw [J.tcbs]; exact ht
        rcases w1T P ht' with h | rfl
        · obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 h (K := 0#u64) (k := 0) rfl (by omega)
          refine ⟨?_, ?_⟩
          · rw [cap_idle P (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_FAULT_HANDLER,
              by simp [layout.tcb.SLOT_FAULT_HANDLER], rfl⟩)]
            exact VfhC.null
          · rw [cap_idle P (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_TIMEOUT_HANDLER,
              by simp [layout.tcb.SLOT_TIMEOUT_HANDLER], rfl⟩)]
            exact VfhC.null
        · refine ⟨?_, ?_⟩
          · have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
            have h := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
              (i := layout.tcb.SLOT_FAULT_HANDLER) (by omega)
            rw [e3, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
            rw [h]; exact VfhC.null
          · have e4 : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
            have h := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
              (i := layout.tcb.SLOT_TIMEOUT_HANDLER) (by omega)
            rw [e4, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
            rw [h]; exact VfhC.null
      zwf := fun y hy p zt n h =>
        absurd h (w1_no_zombie P ((Set.ext_iff.1 (w1OS_eqA hL hK P) y).1 hy) p zt n)
      schedValid := w1_schedValidA _ _ _ _ _ _ _
      utWin := fun u hu q b fi hc => by
        obtain ⟨-, rfl, rfl, -, -⟩ := w1_ut P hu hc
        have e1 := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
        have e2 : (bwv 18446605535244451840).val = 18446605535244451840 := bwv_val (by norm_num)
        have e3 : (20#u64 : U64).val = 20 := rfl
        rw [e1, e2, e3]; norm_num
      devWin := fun u hu => ⟨fun q b fi h => Bool.noConfusion (w1_ut P hu h).2.2.2.2,
        fun p sz r m e a v h _ _ => (w1_noDevFrA P hu h).elim⟩
      vcBack := fun _ h => (e _ h).elim
      runBack := fun t ht h0 => absurd (w1_trunVcpuA P (by rw [J.tcbs]; exact ht) (TP t ht)) h0
      vcSnap := ⟨fun _ h => (e _ h).elim, fun _ h => (e _ h).elim⟩
      vcOS := fun b ⟨v, hv, _⟩ => (e _ hv).elim
      userFr := fun y hy p size rights mapped ept asid va hc => by
        obtain ⟨rfl, hF⟩ := (w1_rootCap P hy).fr _ _ _ _ _ _ _ _ hc
        exact ⟨_, .armSmallPage, frPg_obj hF, w1KA_frA hF, le_rfl, le_rfl⟩
      frTh := fun y hy p size rights x1 x2 x3 x4 bits hc hb => by
        obtain ⟨rfl, hF⟩ := (w1_rootCap P hy).fr _ _ _ _ _ _ _ _ hc
        rw [show 2 ^ bits.val = 4096 by simp [small_bits hb]]
        exact ⟨_, 4096, w1ThA_fr hF, le_rfl, le_rfl⟩
      bfSpec := fun bp h => by
        change bp ∈ ({(bwv 18446604435733225472, specPtr (bwv 18446604435733225472))} :
          Set (U64 × Fl4SpecA64.Word)) at h
        rw [Set.mem_singleton_iff] at h
        subst h; rfl
      vcSym1 := fun t ht h0 => absurd (w1_tvcpuA P (by rw [J.tcbs]; exact ht) (TP t ht)) h0
      runVcpu := fun t ht h0 => absurd (w1_trunVcpuA P (by rw [J.tcbs]; exact ht) (TP t ht)) h0
      vcSym2 := fun _ h => (e _ h).elim
      blkQ := by
        have nb : ∀ t ∈ (w1ZA kb ib nc).T, ∀ y,
            (w1SUA kb ib nc now mt sl uw).kheap (specPtr t) = some (.tcb y) →
            y.tcbState = .idleThreadState ∨ y.tcbState = .running := by
          intro t ht y hy
          change t ∈ (w1H _ _ _).tcbs at ht
          rcases w1T P ht with h | rfl
          · obtain ⟨c, hc, -⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h
            obtain ⟨c', hc', rfl⟩ := bootT_of hL h
            change (w1KA _ _ _ _ _ _) _ = _ at hy
            rw [w1KA_idle hL P hc'] at hy
            cases hy
            exact Or.inl rfl
          · change (w1KA _ _ _ _ _ _) _ = _ at hy
            rw [w1KA_rt] at hy
            cases hy
            exact Or.inr rfl
        refine ⟨fun t ht x hx p hb => ?_, fun t ht x hx p hb => ?_⟩
        · rcases nb t ht x hx with h | h <;> rw [h] at hb <;> simp [Fl4SpecA64.epBlocked] at hb
        · rcases nb t ht x hx with h | h <;> rw [h] at hb <;> cases hb
      curVcpuNone := rfl
      ipcSorted := ⟨fun _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _), fun _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _)⟩
      activeReplyScs := (w1_actRepA (now := now) (mt := mt) (sl := sl) hL hK P)
      domOK := { Sched.w1_ndOKA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hr P (by have := P.w0.kb64; omega) (le_antisymm hnc hnn) with }
      ipiZero := Sched.w1_ipiZeroA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P P.w0.nc0
      bufVs := w1_bufVsA P
      j5 := h5
      j7 := h7
      sact := (w1_sactA (now := now) (mt := mt) (sl := sl) hL hK P).congr rfl rfl rfl rfl
      curInv := { tcb := cur.1.tcb, sc := cur.1.sc, active := cur.1.active, notRel := cur.1.notRel }
      offOK := cur.2.1
      offReady := cur.2.2.1
      actIdle := cur.2.2.2
      curScNotIdle := fun h => absurd rfl h
      validTime := BitVec.le_refl _ }
  · refine ⟨fun c hc => ?_, fun _ _ _ _ _ h => absurd h List.not_mem_nil, fun _ h => (e _ h).elim,
      fun _ h => (e _ h).elim⟩
    obtain ⟨x, n, hk, -⟩ := SR.scr.sc c hc
    refine ⟨⟨x, n, hk, ?_⟩, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    change w1KA kb ib nc now mt sl _ = _ at hk
    rcases w1KA_cases hL hk with h | h | h | h | ⟨-, h⟩ | h | ⟨-, ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | h⟩ <;> cases h <;> rfl
  · exact ⟨⟨TP, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim⟩,
      ⟨TP, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim,
        fun _ h => (e _ h).elim, w1Bf_align, w1Bf_tcb hL P, fun _ _ _ h => (e _ h).elim,
        fun _ _ _ h => (e _ h).elim, w1Bf_inj⟩,
      fun _ h => (e _ h).elim, fun _ h => (e _ h).elim, fun _ h => (e _ h).elim⟩
  · rintro b ⟨bp, hbp, k, hk', rfl⟩
    obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    refine ⟨bwv IPb, 4096, w1ThA_ip (kb := kb) (ib := ib) (nc := nc), ?_, ?_⟩
    all_goals dsimp only; rw [bufW_ipb hk', vIP]; omega
  · refine ⟨fun p h => ?_, fun p h => ?_⟩
    · rcases h with ((h | h) | h) | h
      · exact w1_ptHA p (Or.inl h)
      · exact w1_ptHA p (Or.inr h)
      · exact (e _ h).elim
      · exact (e _ h).elim
    · rcases h with h | h <;> exact (e _ h).elim
  · refine ⟨fun v h => (e _ h).elim, fun _ h => (e _ h).elim, fun i p h hd => ?_, fun t ht _ => ?_,
      fun v h => (e _ h).elim, fun _ h => (e _ h).elim⟩
    swap
    · have ht' : t ∈ (w1H kb ib nc).tcbs := by rw [J.tcbs]; exact ht
      exact w1_tvcpuA P ht' (TP t ht)
    change w1AsidA i = some (specPtr p) at h
    unfold w1AsidA at h
    split_ifs at h
    have hp : p = bwv PLb := specPtr_inj (Option.some.inj h).symm
    have h6 : rs 6 ∈ w1OS kb ib nc := Or.inr ⟨6, by norm_num, rfl⟩
    have hc : capA bst (w1S kb ib nc r now mt sl uw) (rs 6) =
        .AsidPool (bwv PLb) 0#u64 := by
      rw [cap_root P (i := 6) (by norm_num) (rs_val (by norm_num))]
      rfl
    exact hd (rs 6) h6 ⟨0#u64, by rw [hc, hp]⟩
  · refine ⟨fun p h => ?_, fun x y h p hp => ?_, fun x h p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := free _ _ h
      have ibR := P.ibR; have kbR := P.kbR
      change w1KA kb ib nc now mt sl _ = none
      unfold w1KA
      rw [fl4Ptr_specPtr, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by rintro (h | h | h | h) <;> omega), if_neg (by unfold FrPg; omega)]
      unfold bootKA
      rw [if_neg (fun h => by rw [specPtr_eq_idleSc] at h; omega), if_neg, if_neg, if_neg]
      · rintro ⟨q, ⟨j, hj, rfl⟩, h⟩
        have := congrArg UScalar.val (specPtr_inj h)
        rw [irqSlotA_val hK.fit hj] at this; omega
      · rintro ⟨c, -, hc, h⟩
        have := congrArg UScalar.val (specPtr_inj h)
        rw [idleSA_val hL hc] at this; omega
      · rintro ⟨c, hc, h⟩
        have := congrArg UScalar.val (specPtr_inj h)
        rw [idleTA_val' hL hc] at this; omega
    · have := C.cdt x
      change (w1SA kb ib nc now mt sl).cdt x = _ at h
      rw [this] at h
      obtain ⟨h1, -⟩ := free _ _ hp
      have nrr : specPtr (bwv RRb) ≠ specPtr p := fun heq => by
        have := congrArg UScalar.val (specPtr_inj heq); rw [vRR] at this; omega
      have nrt : specPtr (bwv RTb) ≠ specPtr p := fun heq => by
        have := congrArg UScalar.val (specPtr_inj heq); rw [vRT] at this; omega
      unfold w1CdtA at h
      by_cases h0 : x = w1RtSlotA 0
      · rw [if_pos h0] at h; obtain rfl := Option.some.inj h
        exact ⟨by rw [h0]; exact nrt, nrr⟩
      · by_cases h1' : x = w1RtSlotA 1
        · rw [if_neg h0, if_pos h1'] at h; obtain rfl := Option.some.inj h
          exact ⟨by rw [h1']; exact nrt, nrr⟩
        · by_cases h2 : x = w1RtSlotA 2
          · rw [if_neg h0, if_neg h1', if_pos h2] at h; obtain rfl := Option.some.inj h
            exact ⟨by rw [h2]; exact nrt, nrr⟩
          · rw [if_neg h0, if_neg h1', if_neg h2] at h; cases h
    · obtain ⟨h1, -⟩ := free _ _ hp
      change (w1SA kb ib nc now mt sl).isOriginalCap x = true at h
      rw [C.orig] at h
      unfold w1OrigA at h
      split_ifs at h with hx
      rw [hx.1]
      intro heq
      have := congrArg UScalar.val (specPtr_inj heq)
      rw [vRR] at this; omega
  · intro u hu q b fi d hc
    obtain ⟨-, -, rfl, -⟩ := w1_ut P hu hc
    decide
  · have no : ∀ u ∈ w1OS kb ib nc,
        NoUnmCapA (capA bst (w1S kb ib nc r now mt sl uw) u) := by
      intro u hu
      rcases w1_capS P hu with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, -, -, -, h⟩ <;> rw [h]
      · nounm
      · exact capOf_noUnmA _ _
      · exact capOf_noUnmA _ _
      · exact capOf_noUnmA _ _
      · nounm
      · nounm
    exact ⟨fun u hu p asid va hc => ((no u hu).1 p asid va hc).elim,
      fun u hu p asid hc => ((no u hu).2.1 p asid hc).elim,
      fun u hu p asid va hc => ((no u hu).2.2.1 p asid va hc).elim,
      fun u hu p asid hc => ((no u hu).2.2.2 p asid hc).elim⟩
  · refine ⟨fun q h => ?_, fun p h => ?_⟩
    · rcases h with (h | ⟨_, h, -⟩) | ⟨_, h, -⟩ <;> exact (e _ h).elim
    · rcases h with h | h | h <;> exact (e _ h).elim
  · intro a h
    obtain ⟨h1, h2⟩ := free _ _ h
    exact userBytesA_ut uw h1 h2

theorem w1_stage3_ex {A : Type} (AR : A → HwRootA → Prop) {a : A} (r now mt sl : U64) (uw : U64 → U64)
    (hAR : AR a bootHwA) (hnc : 128 ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ 128) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (J5 J7 : JSlotA _)
    (h5 : J5 (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) (w1H 18446603337294938112#u64 18446603338368679936#u64 128)
      (w1OS 18446603337294938112#u64 18446603338368679936#u64 128) (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw)
      (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) (w1MA 18446603338368679936#u64 128))
    (h7 : J7 (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) (w1H 18446603337294938112#u64 18446603338368679936#u64 128)
      (w1OS 18446603337294938112#u64 18446603338368679936#u64 128) (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw)
      (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) (w1MA 18446603338368679936#u64 128)) :
    JStage3EntryA bst AR (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) (w1H 18446603337294938112#u64 18446603338368679936#u64 128)
      (w1OS 18446603337294938112#u64 18446603338368679936#u64 128) w1U (w1H 18446603337294938112#u64 18446603338368679936#u64 128).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw) w1Tb w1Lv
      (18446603338368679936#u64 : U64).val ((18446603338368679936#u64 : U64).val + 128 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
      (w1SchedScCoreA 18446603338368679936#u64) 128 J5 J7 (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw) a
      (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) (w1MA 18446603338368679936#u64 128) := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  exact w1_stage3 (kb := 18446603337294938112#u64) (ib := 18446603338368679936#u64) (nc := 128)
    ⟨bootLayC_ex, by rw [hk]; norm_num, by rw [hi]; norm_num⟩ bootWinC_ex.1 bootWinC_ex.2.1 bootWinC_ex.2.2
    (Or.inl (by rw [hi]; omega)) (Or.inl (by rw [hk]; omega)) AR r now mt sl uw hAR hnc hnn hsl hr J5 J7 h5 h7

end

end Fl4ProofsA64.P3
