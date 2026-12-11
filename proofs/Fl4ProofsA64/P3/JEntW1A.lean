/-
P3 (aarch64, A64-P3 S3 gen 15, ruling 16:55Z item 4): **the entry-level relation `JEntA` at A64-Boot's
post-`create_root_task` witness `w1`** — the joint relation `JAtZA` with its three extension records, the spec
invariant `SInvXA`, and A64 P1's invariants beside them, against the abstract state `w1SA` (`P3/JBootW1SA`). The x86
counterpart is `JBoot`'s `w1`; the A64 `w0` counterparts are `P3/JBootA` / `P3/JBootW0A` / `P3/JEntW0A`.

* **`w1_schedRelA`** (`SchedRelA`: each core still runs its idle thread on its idle SC — `create_root_task` only sets
  core 0's `SCHED_ACTION` to the root TCB, which is the spec's `switchThread`; the root TCB `Running` on the root SC,
  affinity core 0), **`w1_restA`** (`SchedRestA`: empty queues, `w0`'s node and domain words, the root TCB's priority
  255, the root SC's `REFILL_MAX` 2), **`w1_irqRelA`** (`IrqRelA`: the IRQ states FL4's `irqW`, the IRQ node `w0`'s).
* **`w1_jAtZA`** (`JAtZA` at the ghosts `w1ZA`: `w1_stateRelA` / `w1_cdtRelA` / `w1_placeA` / `w1_cvA` of
  `P3/JBootW1A` at `w1SA_cs`, `w1_vsRelA`), **`w1_extA`** (no VCPU, Stage-2 root or high window; no slot holds such a
  cap, `capOf_noExtA`), **`w1_sinvXA`** (`SInvXA` at `nc` cores; the IRQ node `w0`'s, `w1_specIrqA`).
* **`w1_slotApA`** (`SlotApA`: A64-Boot gen 8's `w1_slotAp`, and the VSpace footprint (ASID table, pool, the four
  tables) off every slot and every TCB, `w1_vsApA`).
* **`w1_jEntA`** (`JEntA` at `w1`: `SysInvA` from A64-Boot's `w1_sysParts`, the queues `w1_bxiQ`, `SlotApA`, and gen
  13's `pp` (`w1Pp` is A64-Boot gen 7's pool set), `s1` (`w1Tb` itself), `ko` (`w1H_ksOff`), `ptH` (the pool and the
  tables are `other 12` pages of `w1H`)) and **`w1_jEntA_ex`** (with `SInvXA`, `SpecVsA`, `HwTieA`, at A64-Boot's
  concrete layout `kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores; as `boot_jEntA_ex` at `w0`).

Premises: `hAR : AR a bootHwA` **[P]** (the arch relation at boot, as at `w0`: the current thread is still idle);
`hsc` / `hsk` (w0's distance of the idle area and the block from l4v's `idle_sc_ptr`) as hypotheses of the generic
form, closed at the concrete layout. No new premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.JBootW1SA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P3.JEntW0A
import Fl4ProofsA64.P2.BootSysA
import Fl4ProofsA64.P3.VsW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt

/-! ## Names -/

theorem sp_ne_scA {x : Nat} (hx : x < 2 ^ 64) (h : x ≠ 18446603336221208576) : specPtr (bwv x) ≠ Fl4SpecA64.idleScPtr :=
  fun e => h (by rw [← bwv_val hx]; exact specPtr_eq_idleSc.1 e)

theorem sp_ne_ofVal {p q : U64} (h : p.val ≠ q.val) : specPtr p ≠ specPtr q := fun e => h (by rw [specPtr_inj e])

theorem w1Ren_SC (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) :
    scRenA (w1MA ib nc) (bwv SCb) = specPtr (bwv SCb) := by
  have h1 := idleSA_val' hL hL.nc0
  have h2 := P.ibR
  have h3 := hL.nc0
  refine if_neg (fun e => ?_)
  have e' : bwv SCb = idleSA ib 0 := specPtr_inj (e.trans rfl)
  have := congrArg UScalar.val e'
  rw [vSC] at this
  omega

theorem w1KA_sc0 (hL : BootLayA ib nc) :
    w1KA kb ib nc now mt sl Fl4SpecA64.idleScPtr = some (.schedContext (idleScObjA now mt (specPtr (idleTA ib 0))) 0) := by
  rw [w1KA_old (by rw [fl4Ptr_idleSc]; norm_num)]
  exact bootKA_sc0 hL

theorem w1KA_scc (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : Nat} (h0 : 0 < c) (hc : c < nc) :
    w1KA kb ib nc now mt sl (specPtr (idleSA ib c)) = some (.schedContext (idleScObjA now mt (specPtr (idleTA ib c))) 0) := by
  have := P.ibR
  rw [w1KA_old (by rw [fl4Ptr_specPtr, idleSA_val' hL hc]; omega)]
  exact bootKA_sc hL h0 hc

theorem idle_ne_rtA (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : Nat} (hc : c < nc) :
    specPtr (idleTA ib c) ≠ specPtr (bwv RTb) := by
  have := idleTA_val' hL hc; have := P.ibR
  exact sp_ne_ofVal (by rw [vRT]; omega)

theorem bootT_of (hL : BootLayA ib nc) {t : U64} (h : t ∈ (bootH kb ib nc).tcbs) : ∃ c < nc, t = idleTA ib c := by
  have : t ∈ bootTA ib nc := by rw [bootTA_eq (kb := kb) hL]; exact h
  exact this

theorem bootC_of (hL : BootLayA ib nc) {p : U64} (h : p ∈ (bootH kb ib nc).scs) : ∃ c < nc, p = idleSA ib c := by
  have : p ∈ bootCA ib nc := by rw [bootCA_eq (kb := kb) hL]; exact h
  exact this

theorem idleT_in (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : Nat} (hc : c < nc) :
    idleTA ib c ∈ (w1H kb ib nc).tcbs := w1_idleT P ⟨c, hc, idleTA_val' hL hc⟩

theorem idleS_in (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : Nat} (hc : c < nc) :
    idleSA ib c ∈ (w1H kb ib nc).scs := by
  have : idleSA ib c ∈ bootCA ib nc := ⟨c, hc, rfl⟩
  rw [bootCA_eq (kb := kb) hL] at this
  exact (w1_idleS P this).1

/-! ## The scheduler relation at `w1` -/

variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
  (hW : BootWordsA bst S0 kb ib now nc)

include P in
theorem w1_nodeA {c K : U64} (hc : c.val < nc) (hK4 : K.val < 4288) (h16 : K.val ≠ 16) :
    bL.mem S1 (bL.nodeAt S1 c K) = bL.mem S0 (bL.nodeAt S0 c K) :=
  w1_node P hc hK4 (by omega)

include hL P hW in
/-- **`SchedRelA` at `w1`** (module docstring). -/
theorem w1_schedRelA :
    SchedRelA (L := bL) (w1H kb ib nc).tcbs (w1H kb ib nc).scs (bootCs nc) (w1ZA kb ib nc).curOf
      (w1ZA kb ib nc).curScOf S1 (w1SA kb ib nc now mt sl) (w1MA ib nc) where
  core := rfl
  cpuCs := hL.nc0
  curOfW c hc := by
    show specPtr (idleTA ib c.val) = _
    rw [w1_nodeA P hc (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]), hW.curT c hc]
  curScOfW c hc := by
    show scRenA (w1MA ib nc) (idleSA ib c.val) = _
    rw [w1_nodeA P hc (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]), hW.curS c hc]
  cur := rfl
  csc := bootRen0 hL
  idle := by
    show specPtr (idleTA ib 0) = specPtr (bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.IDLE_THREAD))
    rw [w1_nodeA P (c := 0#u64) hL.nc0 (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]),
      hW.idleT 0#u64 hL.nc0]
    rfl
  idleOf c hc := by
    rw [w1_nodeA P hc (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]), hW.idleT c hc]; rfl
  idleScOf c hc := by
    rw [w1_nodeA P hc (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]), hW.idleS c hc]; rfl
  act := by
    show Fl4SpecA64.SchedulerAction.switchThread (specPtr (bwv RTb)) = actOfA (bL.actionW S1)
    rw [w1_act P]
    unfold actOfA
    rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [vRT] at this; simp at this),
      if_neg (fun e => by have := congrArg UScalar.val e; rw [vRT] at this; simp at this)]
  time := by
    show now.bv = (bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.CUR_TIME)).bv
    rw [w1_nodeA P (c := 0#u64) hL.nc0 (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]), hW.time]
  aff t ht := by
    rcases m1_aff P ht with ⟨h, e⟩ | ⟨rfl, e⟩
    · obtain ⟨c, hc, rfl⟩ := bootT_of hL h
      show (if specPtr (idleTA ib c) = specPtr (bwv RTb) then some 0 else (bootMA ib nc).tcbAffinity _) = _
      rw [if_neg (idle_ne_rtA hL P hc), bootMA_aff hL hc, e, hW.aff c hc]
    · show (if specPtr (bwv RTb) = specPtr (bwv RTb) then some 0 else (bootMA ib nc).tcbAffinity _) = _
      rw [if_pos rfl, e]; rfl
  affT p c h := by
    change (if p = specPtr (bwv RTb) then some 0 else (bootMA ib nc).tcbAffinity p) = some c at h
    split_ifs at h with hp
    · exact ⟨bwv RTb, w1_rtT, hp.symm⟩
    · simp only [bootMA] at h
      split_ifs at h with hq
      obtain ⟨d, hd, e⟩ := hq
      exact ⟨idleTA ib d, idleT_in hL P hd, e.symm⟩
  tcb t ht := by
    rcases m1_st P ht with ⟨h, es⟩ | ⟨rfl, es⟩
    · obtain ⟨c, hc, rfl⟩ := bootT_of hL h
      refine ⟨_, w1KA_idle hL P hc, by rw [es]; rfl, ?_⟩
      rcases m1_sc P ht with ⟨-, e⟩ | ⟨e', -⟩
      · rw [e, hW.tsc c hc]
        show some _ = (if idleSA ib c = 0#u64 then none else some _)
        rw [if_neg (idleSA_ne0 hL hc)]; rfl
      · exact absurd (congrArg specPtr e') (idle_ne_rtA hL P hc)
    · refine ⟨rootTcbA, w1KA_rt, by rw [es]; rfl, ?_⟩
      rcases m1_sc P ht with ⟨h, -⟩ | ⟨-, e⟩
      · obtain ⟨c, hc, e⟩ := bootT_of hL h
        exact absurd (congrArg specPtr e).symm (idle_ne_rtA hL P hc)
      · rw [e]
        show some (specPtr (bwv SCb)) = (if bwv SCb = 0#u64 then none else some (scRenA (w1MA ib nc) (bwv SCb)))
        rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [vSC] at this; simp at this), w1Ren_SC hL P]
  sc x hx := by
    rcases w1Sc P hx with ⟨h, -⟩ | ⟨rfl, -⟩
    · obtain ⟨c, hc, rfl⟩ := bootC_of hL h
      rw [w1_sI P h (K := 24#u64) (by simp), hW.scTcb c hc]
      have hz : optRefA (idleTA ib c) = some (specPtr (idleTA ib c)) := if_neg (idleTA_ne0 hL hc)
      rw [hz]
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        exact ⟨_, _, (congrArg (w1KA kb ib nc now mt sl) (bootRen0 hL)).trans (w1KA_sc0 hL), rfl⟩
      · exact ⟨_, _, (congrArg (w1KA kb ib nc now mt sl) (bootRen hL h0 hc)).trans (w1KA_scc hL P h0 hc), rfl⟩
    · refine ⟨rootScA now sl, 0, (congrArg (w1KA kb ib nc now mt sl) (w1Ren_SC hL P)).trans w1KA_sc, ?_⟩
      rw [w1_sR P (K := 24#u64) (by simp)]
      show some (specPtr (bwv RTb)) = optRefA (rscW now sl 24)
      rw [show rscW now sl 24 = bwv RTb by simp [rscW]]
      exact (if_neg rt_ne0).symm
  scOff x hx _ := by
    rcases w1Sc P hx with ⟨h, -⟩ | ⟨rfl, -⟩
    · obtain ⟨c, hc, rfl⟩ := bootC_of hL h
      exact idleSA_ne_sc hL hc
    · exact sp_ne_scA (by norm_num) (by norm_num)

include hL P hW in
/-- **`SchedRestA` at `w1`** (module docstring). -/
theorem w1_restA : SchedRestA (L := bL) (w1ZA kb ib nc) S1 (w1SA kb ib nc now mt sl) (w1MA ib nc) where
  rq _ _ := rfl
  rqDom _ _ _ := rfl
  rel := rfl
  consumed := by
    show (0 : BitVec 64) = (bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.CONSUMED)).bv
    rw [w1_nodeA P (c := 0#u64) hL.nc0 (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]), hW.cons]; rfl
  repr := by
    show true = decide (bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.REPROGRAM) ≠ 0#u64)
    rw [w1_nodeA P (c := 0#u64) hL.nc0 (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]), hW.repr]; decide
  curDom := by
    refine ⟨rfl, ?_⟩
    have hk := P.w0.kbw
    have hv : (wa kb 8#u64).val = kb.val + 8 := by
      rw [wa_valP]; have : (8#u64 : U64).val = 8 := rfl; rw [this]; omega
    have := P.w0.kb64
    refine (w1S_m_val hv (by omega)).trans ?_
    rw [w1M_ksOld P (o := 8) (by omega) hv (by omega) (by omega) (by omega)]
    exact (bootS_mem P.w0 _).symm.trans hW.curD
  domTime := by
    have hk := P.w0.kbw
    have hv : (wa kb 16#u64).val = kb.val + 16 := by
      rw [wa_valP]; have : (16#u64 : U64).val = 16 := rfl; rw [this]; omega
    have := P.w0.kb64
    have e : bL.mem S1 (wa kb 16#u64) = w1M kb ib nc r now mt sl uw (wa kb 16#u64) := w1S_m_val hv (by omega)
    show 72057594037927935#64 = (bL.mem S1 (wa kb 16#u64)).bv
    rw [e, w1M_ksOld P (o := 16) (by omega) hv (by omega) (by omega) (by omega)]
    rw [← bootS_mem P.w0 (wa kb 16#u64), hW.domT]; rfl
  prio t ht := by
    rcases w1T P ht with h | rfl
    · obtain ⟨c, hc, rfl⟩ := bootT_of hL h
      refine ⟨_, w1KA_idle hL P hc, rfl, ?_, ?_⟩
      · rw [show domA (idleTA ib c) = wa (idleTA ib c) 3432#u64 from rfl,
          w1_tI P h (K := 3432#u64) (by simp) (fun _ => by simp)]
        exact hW.dom c hc
      · rw [show prioA (idleTA ib c) = wa (idleTA ib c) 3448#u64 from rfl,
          w1_tI P h (K := 3448#u64) (by simp) (fun _ => by simp)]
        rw [show wa (idleTA ib c) 3448#u64 = prioA (idleTA ib c) from rfl, hW.prio c hc]; rfl
    · refine ⟨rootTcbA, w1KA_rt, rfl, ?_, ?_⟩
      · exact (w1_tR P (K := 3432#u64) (by simp)).trans (by simp [rtW])
      · have e : bL.mem S1 (prioA (bwv RTb)) = 255#u64 := (w1_tR P (K := 3448#u64) (by simp)).trans (by simp [rtW])
        rw [e]; rfl
  scMem t ht _ := sc1_mem P ht
  refillMax x hx := by
    rcases w1Sc P hx with ⟨h, -⟩ | ⟨rfl, -⟩
    · obtain ⟨c, hc, rfl⟩ := bootC_of hL h
      rw [w1_sI P h (K := 72#u64) (by simp), hW.rmax c hc]
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        exact ⟨_, _, (congrArg (w1KA kb ib nc now mt sl) (bootRen0 hL)).trans (w1KA_sc0 hL), rfl⟩
      · exact ⟨_, _, (congrArg (w1KA kb ib nc now mt sl) (bootRen hL h0 hc)).trans (w1KA_scc hL P h0 hc), rfl⟩
    · refine ⟨rootScA now sl, 0, (congrArg (w1KA kb ib nc now mt sl) (w1Ren_SC hL P)).trans w1KA_sc, ?_⟩
      rw [w1_sR P (K := 72#u64) (by simp)]
      show 2 = (rscW now sl 72).val
      rw [show rscW now sl 72 = 2#u64 by simp [rscW]]; rfl

include hK P hW in
/-- **`IrqRelA` at `w1`** (module docstring). -/
theorem w1_irqRelA : IrqRelA (bL.mem S1) (bL.ksb S1) (w1SA kb ib nc now mt sl) where
  st i hi := by
    have hk64 := P.w0.kb64
    have e : bL.mem S1 (irqWordA kb i) = w1M kb ib nc r now mt sl uw (irqWordA kb i) :=
      w1S_m_val (n := kb.val + 224 + 8 * i.val) (irqWordA_val hK.fit hi) (by omega)
    show irqStOfA (irqW (BitVec.ofNat 13 i.val).toNat) = irqStOfA (bL.mem S1 (irqWordA kb i))
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      w1M_ks P (o := 224 + 8 * i.val) (by omega) (by rw [irqWordA_val hK.fit hi]; omega)]
    unfold ksW1
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (224 + 8 * i.val - 224) / 8 = i.val by omega]
  node i hi := (boot_irqRel (mt := mt) hW).node i hi
  nodeHi i hi := (boot_irqRel (mt := mt) hW).nodeHi i hi

/-! ## The joint relation at `w1` -/

/-- The only root named by the root CNode's caps is the initial VSpace. -/
private theorem capOf_rootA (nc i : Nat) {p : U64} {mp : Bool} {asid : U64}
    (h : capOf nc i = .Pml4 p mp asid) : p = bwv VSb := by
  unfold capOf at h
  by_cases hlo : i < 16
  · rw [slotC_lo hlo] at h
    interval_cases i <;> cases h <;> rfl
  by_cases hsc : i < 16 + nc
  · rw [slotC_sch (by omega) hsc] at h
    cases h
  rw [slotC_hi (by omega)] at h
  generalize i - (16 + nc) = k at h
  by_cases hlt : k < 37
  · interval_cases k <;> cases h
  · rw [tailC_big (by omega)] at h
    cases h

include hL hK P in
/-- Both copies of the root cap at `w1` name the depth-0 table in `w1Tb`. -/
theorem w1_pmlA (y : U64) (hy : IsSlotA (w1ThA kb ib nc) y) (p : U64) (mp : Bool) (asid : U64)
    (hc : capAtA (bL.mem S1) y = .Pml4 p mp asid) : p ∈ w1Tb ∧ w1Lv p = 0 := by
  have hy' : y ∈ w1OS kb ib nc :=
    (congrArg (fun slots : Set U64 => y ∈ slots) (w1OS_eqA hL hK P)).mp hy
  change capA bst S1 y = .Pml4 p mp asid at hc
  have hp : p = bwv VSb := by
    rcases w1_capS P hy' with e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨i, -, -, -, e⟩ <;> rw [e] at hc
    · cases hc
    · exact capOf_rootA nc i hc
    · exact capOf_rootA nc 2 hc
    · exact capOf_rootA nc 3 hc
    · cases hc
    · cases hc
  subst p
  refine ⟨Or.inl vVS, ?_⟩
  unfold w1Lv
  rw [vVS]
  decide

include hL hK P in
include hL hK P in
/-- **`VsUniqA` at `w1`** (`P3/VsW1A`). -/
theorem w1_vsuA : VsUniqA (w1ZA kb ib nc).th (w1ZA kb ib nc).Pp (w1ZA kb ib nc).S1 (w1ZA kb ib nc).X
    (w1ZA kb ib nc).Y (w1ZA kb ib nc).T2 (w1ZA kb ib nc).Sh2 (bL.mem S1) (bL.ksb S1) (w1SA kb ib nc now mt sl) :=
  w1_vsuA_of hL hK P _ _

include hL hK P hW in
/-- **`JAtZA` at `w1`** (module docstring). -/
theorem w1_jAtZA {A : Type} (AR : A → HwRootA → Prop) {a : A} (hAR : AR a bootHwA) :
    JAtZA (L := bL) AR (w1ZA kb ib nc) S1 a (w1SA kb ib nc now mt sl) (w1MA ib nc) where
  st := w1_stateRelA hL hK P (w1SA_cs hL hK P)
  cdt := w1_cdtRelA hL hK P (w1SA_cs hL hK P)
  sch := w1_schedRelA hL P hW
  ar := hAR
  place := w1_placeA hL hK P
  irq := w1_irqRelA hK P hW
  rest := w1_restA hL P hW
  thT t := by
    constructor
    · intro h
      rcases w1ThA_cases h with ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩ | hb
      · cases e
      · exact w1_rtT
      · cases e
      · obtain ⟨c, hc, rfl⟩ := bootThA_tcb hL hK hb
        exact idleT_in hL P hc
    · intro h
      rcases w1T P h with h' | rfl
      · obtain ⟨c, hc, rfl⟩ := bootT_of hL h'
        have := P.ibR
        show w1ThA kb ib nc (idleTA ib c) = some .tcb
        rw [w1ThA_old (by rw [idleTA_val' hL hc]; omega)]
        exact if_pos ⟨c, hc, rfl⟩
      · exact w1ThA_rt (kb := kb) (ib := ib) (nc := nc)
  csN := ⟨nc, hL.nc0, hL.nc128, fun _ => Iff.rfl⟩
  idleT c hc := by
    rw [w1_nodeA P hc (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]), hW.idleT c hc]
    exact idleT_in hL P hc
  idleC c hc := by
    rw [w1_nodeA P hc (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]), hW.idleS c hc]
    exact idleS_in hL P hc
  curT c hc := by
    rw [w1_nodeA P hc (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]), hW.curT c hc]
    exact idleT_in hL P hc
  cscC c hc := by
    rw [w1_nodeA P hc (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]), hW.curS c hc]
    exact idleS_in hL P hc
  ksFit := hK.fit
  scOffD p hp _ := by
    rcases hp with hp | hp | hp | hp
    · obtain ⟨k, hk⟩ : ∃ k, w1ThA kb ib nc p = some k := by
        cases e : w1ThA kb ib nc p with
        | none => exact absurd e hp
        | some k => exact ⟨k, rfl⟩
      rcases w1ThA_cases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hF, -⟩ | hb
      · exact sp_ne_scA (by norm_num) (by norm_num)
      · exact sp_ne_scA (by norm_num) (by norm_num)
      · intro e
        have h1 := specPtr_eq_idleSc.1 e
        unfold FrPg at hF; omega
      · rcases bootTh_loc hL hK hb with ⟨c, hc, rfl, -⟩ | ⟨hn, -⟩
        · exact idleTA_ne_sc hL hc
        · exact irqN_ne_sc hK hn
    all_goals exact absurd hp (Set.notMem_empty _)
  cv := w1_cvA hL hK P
  pml := w1_pmlA hL hK P
  vs := (w1_vsRelA P).of_mem fun b hb => by
    have hk := P.w0.kbw
    have hR := P.kbR
    have hk64 := P.w0.kb64
    cases hb with
    | asid hi hh => exact w1S_m (by show (atAF kb hi).val % 8 = 0; rw [atAF_valA hk hh]; omega)
    | pool p lo hp hl =>
      have e : p.val = PLb := hp
      exact w1S_m (by show (peAF p lo).val % 8 = 0; rw [peAF_valA (by omega) hl, e]; omega)
    | pt p i hp hi =>
      have e := w1Tb_val hp
      exact w1S_m (by show (peAF p i).val % 8 = 0; rw [peAF_valA (by omega) hi]; omega)
    | high y i hy hi => exact absurd hy (Set.notMem_empty _)
  ext := ExtVsRelA.empty _ _ _ _ _
  vsu := w1_vsuA hL hK P

/-! ## The extension records at `w1` -/

/-- No cap of `w1` is a Stage-2 or high-window cap. -/
def NoExtCapA (c : capability.Cap) : Prop :=
  (∀ p l mp asid va, c ≠ .Ept p l mp asid va) ∧ ∀ p mp asid, c ≠ .HighVSpace p mp asid

macro "noext" : tactic => `(tactic| (unfold NoExtCapA; refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;> cases h))

theorem capOf_noExtA (nc i : Nat) : NoExtCapA (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> noext
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; noext
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> noext
  · rw [tailC_big (by omega)]; noext

include P in
theorem w1_noExtA {y : U64} (hy : y ∈ w1OS kb ib nc) : NoExtCapA (capAtA (bL.mem S1) y) := by
  show NoExtCapA (capA bst S1 y)
  rcases w1_capS P hy with e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨i, -, -, -, e⟩ <;> rw [e]
  · noext
  · exact capOf_noExtA nc i
  · exact capOf_noExtA nc 2
  · exact capOf_noExtA nc 3
  · noext
  · noext

include hL hK P in
/-- **The extension records at `w1`** (module docstring). -/
theorem w1_extA :
    VcpuCoreA (L := bL) (w1ZA kb ib nc) S1 (w1SA kb ib nc now mt sl) ∧
      Stage2CoreA (L := bL) (w1ZA kb ib nc) S1 (w1SA kb ib nc now mt sl) ∧
      HighVSpaceCoreA (L := bL) (w1ZA kb ib nc) S1 (w1SA kb ib nc now mt sl) := by
  have hos : ∀ y, IsSlotA (w1ThA kb ib nc) y → y ∈ w1OS kb ib nc := fun y hy => by
    rw [← w1OS_eqA hL hK P]; exact hy
  refine ⟨⟨fun _ h => absurd h (Set.notMem_empty _), fun p x h => ?_, fun t ht => ?_,
      fun y hy p e => (w1_rootCap P (hos y hy)).nv p e⟩,
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun p es h => ?_,
      fun y hy p l mp asid va e => absurd e ((w1_noExtA P (hos y hy)).1 p l mp asid va)⟩,
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun p l1 h => ?_,
      fun y hy p mp asid e => absurd e ((w1_noExtA P (hos y hy)).2 p mp asid)⟩⟩
  · change w1KA kb ib nc now mt sl _ = _ at h
    rcases w1KA_cases hL h with e1 | e1 | e1 | e1 | ⟨-, e1⟩ | e1 | ⟨-, ⟨_, _, _, _, e1⟩ | ⟨_, e1⟩ | e1⟩ <;> cases e1
  · have hv : bL.mem S1 (wa t 3664#u64) = 0#u64 := m1_vc P ht
    have hr : bL.mem S1 (runVcpuA t) = 0#u64 := m1_run P ht
    rcases w1T P ht with h | rfl
    · obtain ⟨c, hc, rfl⟩ := bootT_of hL h
      refine ⟨_, w1KA_idle hL P hc, ?_, ?_⟩
      · show none = optRefA _; rw [hv]; rfl
      · show none = optRefA _; rw [hr]; rfl
    · refine ⟨rootTcbA, w1KA_rt, ?_, ?_⟩
      · show none = optRefA _; rw [hv]; rfl
      · show none = optRefA _; rw [hr]; rfl
  · change w1KA kb ib nc now mt sl _ = _ at h
    rcases w1KA_cases hL h with e1 | e1 | e1 | e1 | ⟨-, e1⟩ | e1 | ⟨-, ⟨_, _, _, _, e1⟩ | ⟨_, e1⟩ | e1⟩ <;> cases e1
  · change w1KA kb ib nc now mt sl _ = _ at h
    rcases w1KA_cases hL h with e1 | e1 | e1 | e1 | ⟨-, e1⟩ | e1 | ⟨-, ⟨_, _, _, _, e1⟩ | ⟨_, e1⟩ | e1⟩ <;> cases e1

/-! ## The spec invariant at `w1` -/

/-- A CNode cap of the root CNode names the root CNode. -/
theorem capOf_cnodeA {nc i : Nat} {x : Fl4SpecA64.ObjRef} {n : Nat} {g : List Bool}
    (h : absCapA (capOf nc i) = .cnodeCap x n g) : x = specPtr (bwv RRb) := by
  unfold capOf at h
  by_cases h1 : i < 16
  · rw [slotC_lo h1] at h; interval_cases i <;> first | (cases h; done) | (cases h; rfl)
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2] at h; cases h
  rw [slotC_hi (by omega)] at h
  generalize i - (16 + nc) = k at h
  by_cases h3 : k < 37
  · interval_cases k <;> cases h
  · rw [tailC_big (by omega)] at h; cases h

/-- The root TCB's caps (`rtCapA`, or null). -/
theorem rootTcbA_cap {b : Fl4SpecA64.CnodeIndex} {a : Fl4SpecA64.Cap}
    (h : Fl4SpecA64.tcbCnodeMap rootTcbA b = some a) :
    a = .nullCap ∨ a = absCapA (rtCapA 0) ∨ a = absCapA (rtCapA 1) ∨ a = absCapA (rtCapA 2) := by
  simp only [Fl4SpecA64.tcbCnodeMap, Function.update_apply] at h
  split_ifs at h <;> cases h <;> simp [rootTcbA, Fl4SpecA64.defaultTcb, Fl4SpecA64.ExtTcb.default]

include hL hK P in
/-- **`SpecIrqA` at `w1SA`**: the IRQ node's CNodes are `w0`'s, and no cap of the root task names one. -/
theorem w1_specIrqA : SpecIrqA (w1SA kb ib nc now mt sl) := by
  have B := boot_specIrq (now := now) (mt := mt) hL hK
  have heq : ∀ irq : Fl4SpecA64.Irq, (w1SA kb ib nc now mt sl).kheap (irqNodeOfA kb irq) =
      (bootSA kb ib nc now mt).kheap (irqNodeOfA kb irq) := fun irq => by
    have := irqNodeOfA_val hL hK irq; have := irqU_lt irq; have := P.kbR
    exact w1KA_old (by omega)
  refine ⟨⟨⟨B.node.1.1, fun irq hi => ?_⟩, fun irq hi n hc => ?_⟩, fun irq hi o b a ho hb => ?_,
    fun p o b a ho hb => ?_⟩
  · obtain ⟨cs, e, w⟩ := B.node.1.2 irq hi
    exact ⟨cs, (heq irq).trans e, w⟩
  · obtain ⟨cs, e, w⟩ := hc
    exact B.node.2 irq hi n ⟨cs, (heq irq).symm.trans e, w⟩
  · exact B.slot irq hi o b a ((heq irq).symm.trans ho) hb
  · rintro ⟨irq, hi, n, g, ha⟩
    have hv := irqNodeOfA_val hL hK irq
    have hlt := irqU_lt irq
    have hR := P.kbR
    have hne : fl4Ptr (irqNodeOfA kb irq) ≠ bwv RRb := fun e => by rw [e, vRR] at hv; omega
    change w1KA kb ib nc now mt sl p = some o at ho
    rcases w1KA_cases hL ho with rfl | rfl | rfl | rfl | ⟨-, rfl⟩ | rfl | ⟨hb', -⟩
    · simp only [Fl4SpecA64.capOf, rootCsA] at hb
      split_ifs at hb
      have e := Option.some.inj hb
      rw [ha] at e
      exact hne (by rw [show irqNodeOfA kb irq = specPtr (bwv RRb) from capOf_cnodeA e, fl4Ptr_specPtr])
    · rcases rootTcbA_cap hb with e | e | e | e <;> rw [ha] at e
      · cases e
      · rw [show rtCapA 0 = capOf nc 2 by rw [cap2]; rfl] at e
        exact hne (by rw [show irqNodeOfA kb irq = specPtr (bwv RRb) from capOf_cnodeA e.symm, fl4Ptr_specPtr])
      · rw [show rtCapA 1 = .Pml4 (bwv VSb) true 1#u64 from rfl] at e; cases e
      · rw [show rtCapA 2 = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) from rfl] at e; cases e
    all_goals first | (simp [Fl4SpecA64.capOf] at hb; done) | skip
    exact B.ref p o b a hb' hb ⟨irq, hi, n, g, ha⟩

include hL hK P in
/-- **`SInvXA` at `w1`** (module docstring). -/
theorem w1_sinvXA : SInvXA (w1SA kb ib nc now mt sl) (w1MA ib nc) nc where
  mc := ⟨hL.nc0, fun c d hc hd e => idleTA_inj hL hc hd e, fun c d hc hd e => idleSA_inj hL hc hd e,
    fun t c h => by
      change (if t = specPtr (bwv RTb) then some 0 else (bootMA ib nc).tcbAffinity t) = some c at h
      split_ifs at h with ht
      · cases h; exact hL.nc0
      · simp only [bootMA] at h
        split_ifs at h with hp
        cases h; exact (Classical.choose_spec hp).1⟩
  view := rfl
  curTcb := ⟨_, w1KA_idle hL P hL.nc0⟩
  idleTcb := ⟨_, w1KA_idle hL P hL.nc0, rfl⟩
  onlyIdle t x h hs := by
    change w1KA kb ib nc now mt sl t = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨-, ⟨c, hc, et, -, -⟩ | ⟨_, e⟩ | e⟩
    · cases e
    · cases e; cases hs
    · cases e
    · cases e
    · cases e
    · cases e
    · exact ⟨c, hc, et⟩
    · cases e
    · cases e
  idleSc := ⟨_, _, _, w1KA_idle hL P hL.nc0, by rw [bootRen0 hL]; rfl, w1KA_sc0 hL, rfl⟩
  curSc := ⟨_, _, w1KA_sc0 hL⟩
  ctQ _ _ _ h := by cases h
  idleQ _ _ _ _ h := by cases h
  rq _ _ _ h := by cases h
  rls _ h := by cases h
  rpos p y k h _ := by
    change w1KA kb ib nc now mt sl p = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨-, ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e⟩ <;> cases e
    · simp [rootScA]
    · simp [idleScObjA]
  zc _ _ _ _ h := by cases h
  rlsRun _ h := by cases h
  curScReady hc := absurd rfl hc
  faultSt t x h hf := by
    change w1KA kb ib nc now mt sl t = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨-, ⟨c, hc, -, sc, e⟩ | ⟨_, e⟩ | e⟩ <;> cases e <;>
      exact (hf rfl).elim
  irqN := w1_specIrqA hL hK P

/-! ## The slot apartness and the entry relation at `w1` -/

include P in
/-- **The VSpace footprint at `w1` is off every slot and every TCB** (`SlotApA.vs`). -/
theorem w1_vsApA : ∀ b, VsFootA w1Pp w1Tb ∅ kb b →
    ¬ InOS (w1OS kb ib nc) b ∧ ∀ t ∈ (w1H kb ib nc).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  have hk := P.w0.kbw; have hA := P.w0.apart; have h1 := P.kbR; have h2 := P.ibR
  have key : ∀ b : U64, ((kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376) ∨ (VSb ≤ b.val ∧ b.val < PLb + 4096) ∨
      (L1b ≤ b.val ∧ b.val < L3b + 4096)) →
      ¬ InOS (w1OS kb ib nc) b ∧ ∀ t ∈ (w1H kb ib nc).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb
    refine ⟨?_, fun t ht => ?_⟩
    · rintro ⟨y, hy, g1, g2⟩
      rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨i, hi, -, ey⟩ | ⟨i, hi, ey⟩ | ⟨j, hj, -, ey⟩ <;>
        omega
    · rcases w1H_tcbs P ht with ⟨c, hc, e⟩ | e <;> omega
  intro b hb
  apply key
  cases hb with
  | asid hi hh => have := atAF_valA (kb := kb) hk hh; omega
  | pool p lo hp hl =>
    have e : p.val = PLb := hp
    have := peAF_valA (p := p) (by omega) hl; omega
  | pt p i hp hi =>
    have := peAF_valA (p := p) (by rcases w1Tb_val hp with e | e | e | e <;> omega) hi
    rcases w1Tb_val hp with e | e | e | e <;> omega
  | high y i hy hi => exact absurd hy (Set.notMem_empty _)

include P in
/-- **`SlotApA` at `w1`** (module docstring). -/
theorem w1_slotApA : SlotApA (w1ZA kb ib nc) (w1H kb ib nc) (w1OS kb ib nc) (bL.ksb S1) :=
  ⟨(Fl4ProofsA64.P2.BootSysA.w1_slotAp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).1,
    (Fl4ProofsA64.P2.BootSysA.w1_slotAp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).2.1,
    (Fl4ProofsA64.P2.BootSysA.w1_slotAp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).2.2.1,
    (Fl4ProofsA64.P2.BootSysA.w1_slotAp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).2.2.2,
    w1_vsApA P, fun _ hb => (extFoot_emptyE hb).elim⟩

include P in
/-- The relation's pools are A64-Boot gen 7's pool set (`JEntA.pp`). -/
theorem w1_ppEqA : (w1ZA kb ib nc).Pp = Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw := by
  ext x
  constructor
  · intro h
    obtain rfl : x = bwv PLb := UScalar.eq_of_val_eq (by rw [vPL]; exact h)
    exact Fl4ProofsA64.P2.BootEpB.w1_ppNe P
  · intro h
    rw [Fl4ProofsA64.P2.BootEpB.w1_pp P h]
    exact vPL

/-- The pool's and the tables' pages are `other 12` objects of `w1H` (`JEntA.ptH`). -/
theorem w1_ptHA : PtHA (w1H kb ib nc) (w1Pp ∪ w1Tb) := by
  intro p hp
  refine ⟨p, 12, ?_, le_refl _, by norm_num⟩
  rcases hp with e | e
  · exact w1H_pg (j := 97) (by omega) (by omega) (by omega) (by have : p.val = PLb := e; omega)
  · rcases w1Tb_val e with e | e | e | e
    · exact w1H_pg (j := 96) (by omega) (by omega) (by omega) (by omega)
    · exact w1H_pg (j := 101) (by omega) (by omega) (by omega) (by omega)
    · exact w1H_pg (j := 102) (by omega) (by omega) (by omega) (by omega)
    · exact w1H_pg (j := 103) (by omega) (by omega) (by omega) (by omega)

include hL hK P hW in
/-- **`JEntA` at `w1`** (module docstring). -/
theorem w1_jEntA {A : Type} (AR : A → HwRootA → Prop) {a : A} (hAR : AR a bootHwA) :
    JEntA (L := bL) AR (w1ZA kb ib nc) (w1H kb ib nc) (w1OS kb ib nc) w1U (w1H kb ib nc).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv ib.val (ib.val + nc * 8192) S1 a
      (w1SA kb ib nc now mt sl) (w1MA ib nc) where
  sys := ⟨EntryInvA3.of_full (Fl4ProofsA64.P2.BootSysA.w1_sysParts P).1, (Fl4ProofsA64.P2.BootSysA.w1_sysParts P).2⟩
  j := ⟨w1_jAtZA hL hK P hW AR hAR, w1_extA hL hK P⟩
  tcbs := rfl
  scs := rfl
  sq := (Fl4ProofsA64.P2.BootSysA.w1_bxiQ P).2
  ap := w1_slotApA P
  pp := w1_ppEqA P
  s1 := fun _ h => h
  ko := w1H_ksOff P
  ptH := w1_ptHA
  tabInj := (w1_specVsA (kb := kb) (now := now) (mt := mt) (sl := sl) hL).tabInj
  poolOff := PoolOff.bootG (w1H_ok P) (w1_bootTab P)
  objAlloc := by
    intro p bytes hp u hu q b i d hc
    obtain ⟨_, rfl, rfl, _, _⟩ := w1_ut P hu hc
    rw [vUT]
    refine Or.imp_right Or.inl ?_
    rcases hp with ⟨rfl, hp | hp | hp | hp | rfl⟩ | ⟨rfl, hp | hp⟩ | ⟨kind, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · left; have h : p.val = PLb := hp; rw [h]; norm_num
    · left; rcases w1Tb_val hp with h | h | h | h <;> rw [h] <;> norm_num
    · exact (Set.notMem_empty p hp).elim
    · exact (Set.notMem_empty p hp).elim
    · left; rw [fl4Ptr_idleSc]; norm_num
    · exact (Set.notMem_empty p hp).elim
    · exact (Set.notMem_empty p hp).elim
    · rcases w1ThA_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hOld
      · left; rw [vRR]; norm_num [ObjKindA.size]
      · left; rw [vRT]; norm_num [ObjKindA.size]
      · have h20 : (20#u64 : U64).val = 20 := rfl
        unfold FrPg at hF; simp only [ObjKindA.size, h20]; omega
      · left
        rcases bootTh_loc hL hK hOld with ⟨c, hc, _, hv, _, hn⟩ | ⟨_, i, hi, hv, _, hn⟩
        · rw [hv, hn]; have ht := P.ibR; omega
        · rw [hv, hn]; have ht := P.kbR; omega
    · have h20 : (20#u64 : U64).val = 20 := rfl
      rw [h20]
      simpa using w1H_offUT P hk
  idleAnchor := by
    intro u hu q b i d hc
    obtain ⟨_, rfl, rfl, _, _⟩ := w1_ut P hu hc
    rw [vUT, fl4Ptr_idleSc]; left; norm_num
  vsVc := fun _ _ ⟨v, hv, _⟩ => Set.notMem_empty v hv

end

/-- **`JEntA` at A64-Boot's concrete `w1`** (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores; any `r`, `now`, `mt`, `sl`, `uw`),
with `SInvXA`, `SpecVsA` and the hardware-root tie (as `boot_jEntA_ex` at `w0`). -/
theorem w1_jEntA_ex {A : Type} (AR : A → HwRootA → Prop) {a : A} (r now mt sl : U64) (uw : U64 → U64)
    (s2 : Option HwRootA) (hAR : AR a bootHwA) :
    JEntA (L := bL) AR (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) (w1H 18446603337294938112#u64 18446603338368679936#u64 128)
      (w1OS 18446603337294938112#u64 18446603338368679936#u64 128) w1U (w1H 18446603337294938112#u64 18446603338368679936#u64 128).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw) w1Tb w1Lv
      (18446603338368679936#u64 : U64).val ((18446603338368679936#u64 : U64).val + 128 * 8192)
      (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw) a (w1SA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl)
      (w1MA 18446603338368679936#u64 128) ∧
    SInvXA (w1SA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl) (w1MA 18446603338368679936#u64 128) 128 ∧
    SpecVsA (w1SA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl) ∧
    HwTieA (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) s2 (w1SA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl) := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  have P := bootLay1C_ex
  have hsc : 18446603336221208576 < (18446603338368679936#u64 : U64).val ∨
      (18446603338368679936#u64 : U64).val + 128 * 8192 ≤ 18446603336221208576 := Or.inl (by rw [hi]; omega)
  have hsk : 18446603336221208576 < (18446603337294938112#u64 : U64).val ∨
      (18446603337294938112#u64 : U64).val + 788736 ≤ 18446603336221208576 := Or.inl (by rw [hk]; omega)
  have hL := bootLayA_of P.w0 hsc
  have hK := bootKsA_of P.w0 hsk
  have hW := bootWordsA_w0 (r := r) (now := now) (mt := mt) P.w0 hsc hsk
  exact ⟨w1_jEntA hL hK P hW AR hAR, w1_sinvXA hL hK P, w1_specVsA hL, w1_hwTieA hL P s2⟩

end

end Fl4ProofsA64.P3
