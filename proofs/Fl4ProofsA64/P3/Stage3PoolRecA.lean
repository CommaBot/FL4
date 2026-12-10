/-
P3 (aarch64, Stage 5, line pool, Group D): **the record-edit-#5/#6 fields and the small tail of the record after
`ARMASIDControlMakePool`**, the pool twins of `utRt_rec5A` / `utRt_rec6A` (`P3/UtApRec5A`, `P3/UtApRec6A`) without the
creation window: MakePool creates no VCPU, TCB or SC, only the `other 12` pool object at `frame`.

The step is read from the record after the caller's restart write and the parent's block drop (`J`, state `sr`), the
step data `PoolStepA` (footprint = cap words, pool page, ASID-table word `i`; spec change = CNodes and the new pool)
and the shared context `PoolCtxA` (`capP`/`capD` and the spec shape). The grown record is `Zn` at the grown typed heap
`PoolH Hd frame 12`, the same slot set `OSd`, state `s5`, spec outcome `σ'`.

* `PoolRecOutA`: R5 `heapWin coresAll ptCapIn symL fhOK zwf schedValid`, R6 `utWin devWin vcBack runBack vcOS userFr
  frTh`, and the tail `vcSnap domOK ipiZero` (`bufVs`: `poolRt_bufVsA`).
* **`poolRt_recA`**: the fields. `symL` is Group C's output, taken as a hypothesis.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolCoreA
import Fl4ProofsA64.P3.Stage3PoolIpcA
import Fl4ProofsA64.P3.UtApRec6A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Zd Zn : XSetsA} {Hd : Heap} {OSd U Ac Pp Tb N E Rp : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64}
  {s sr s5 : S} {a : A} {σ1 σ' : State Unit} {m m' : McState} {parent dest : CslotPtr} {frame fi i base : U64}

/-- **The record-edit-#5/#6 fields and the tail but `bufVs`** (module docstring). -/
structure PoolRecOutA (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (H' : Heap) (OS' : Set U64) (s' : S)
    (σ' : State Unit) : Prop extends UtRec5OutA st Z' H' s' σ', UtRec6OutA st Z' H' OS' s' σ' where
  vcSnap : VcpuStateSnapA Z'.V (L.mem s') σ'
  domOK : Sched.NdOKA (st := st) s' σ'
  ipiZero : Sched.SilentScheduleIpiA (st := st) s'

section ctx
variable (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
include C

theorem PoolCtxA.eCs : Zn.Cs = Zd.Cs := by
  have h := congrArg (fun z : XSetsA => z.Cs) C.zn
  exact h
theorem PoolCtxA.eT : Zn.T = Zd.T := by
  have h := congrArg (fun z : XSetsA => z.T) C.zn
  exact h
theorem PoolCtxA.eV : Zn.V = Zd.V := by
  have h := congrArg (fun z : XSetsA => z.V) C.zn
  exact h
theorem PoolCtxA.eth : Zn.th = Zd.th := by
  have h := congrArg (fun z : XSetsA => z.th) C.zn
  exact h
theorem PoolCtxA.eS1 : Zn.S1 = Zd.S1 := by
  have h := congrArg (fun z : XSetsA => z.S1) C.zn
  exact h
theorem PoolCtxA.eT2 : Zn.T2 = Zd.T2 := by
  have h := congrArg (fun z : XSetsA => z.T2) C.zn
  exact h
theorem PoolCtxA.eLv : Zn.Lv = Zd.Lv := by
  have h := congrArg (fun z : XSetsA => z.Lv) C.zn
  exact h

end ctx

variable (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
  (J : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) sr a σ1 m')
  (P : PoolStepA st Zd Hd OSd sr s5 σ1 σ' m' n (cslotAddrA parent) (cslotAddrA dest) frame fi i)
include C J P

/-- A slot's cap after: the parent's untyped, the destination's pool, or kept. -/
theorem poolRec_capA {y : U64} (hy : y ∈ OSd) :
    capA st s5 y = .Untyped frame 12#u64 4096#u64 false ∨ capA st s5 y = .AsidPool frame base ∨
      capA st s5 y = capA st sr y := by
  by_cases e1 : y = cslotAddrA parent
  · exact Or.inl (by rw [e1]; exact C.expo.capP)
  by_cases e2 : y = cslotAddrA dest
  · exact Or.inr (Or.inl (by rw [e2]; exact C.expo.capD))
  exact Or.inr (Or.inr (P.capK y hy e1 e2))

/-- The dropped heap keeps clear of the pool block. -/
theorem poolRec_grow : ∀ q k, Hd q = some k → PoolH Hd frame 12 q = some k := fun q k h => by
  have nf : ¬ q = frame := fun e => by
    have := Nat.two_pow_pos k.bits
    rcases P.disj q _ (Or.inr (Or.inr (Or.inr ⟨k, h, rfl⟩))) with g | g <;> rw [e] at g <;> omega
  exact (Heap.add_of_not (N := (· = frame)) nf).trans h

theorem poolRec_heapWin : ∀ p k, PoolH Hd frame 12 p = some k →
    layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44 := by
  intro p k h
  rcases Heap.add_eq_some.1 h with ⟨e, rfl⟩ | ⟨-, e⟩
  · have e' : p = frame := e
    rw [e']
    have w := J.utWin _ P.mem _ _ _ P.cap
    simpa only [show (12#u64 : U64).val = 12 from rfl, show (HKind.other 12).bits = 12 from rfl] using w
  · exact J.heapWin p k e

theorem poolRec_coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Zn.Cs, c.val = k := fun k hk => by
  obtain ⟨c, hc, e⟩ := J.coresAll k hk
  exact ⟨c, by rw [C.eCs]; exact hc, e⟩

theorem poolRec_ptCapIn : PtCapInA Zn (L.mem s5) := by
  intro y hy ptr asid va h
  rw [C.eth] at hy
  change capA st s5 y = _ at h
  rcases poolRec_capA C J P (P.sub y hy) with g | g | g
  · rw [g] at h; cases h
  · rw [g] at h; cases h
  · rw [g] at h
    rw [C.eS1, C.eLv, C.eT2]
    exact J.ptCapIn y hy ptr asid va h

/-- The parent and destination slots are no TCB's fault-handler slot. -/
theorem poolRec_fhNe {t : U64} (tth : Zd.th t = some .tcb) {d : CslotPtr}
    (hd : ∃ q, d.1 = specPtr q ∧ Zd.th q = some (.cnode d.2.length)) (ad : AbsSlotA Zd.th d) :
    slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ cslotAddrA d := by
  obtain ⟨q, eq, hq⟩ := hd
  intro e
  have a1 : AbsSlotA Zd.th (specPtr t, Fl4SpecA64.tcbCnodeIndex 3) :=
    ⟨t, rfl, Or.inr ⟨tth, 3, by unfold tcbSlotsA; omega, rfl⟩⟩
  have ea : cslotAddrA (specPtr t, Fl4SpecA64.tcbCnodeIndex 3) = cslotAddrA d := by
    rw [← e, slotIdx_fhA]
    unfold cslotAddrA
    rw [ofBl_tcbIdx 3 (by omega)]
  have := cslotAddrA_inj J.j.1.place a1 ad ea
  rw [← this] at eq
  have e2 := specPtr_inj eq
  rw [← e2, tth] at hq
  cases hq

theorem poolRec_fhOK : ∀ t ∈ Zn.T, NullOrEp (PoolH Hd frame 12) (capA st s5 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := by
  intro t ht
  rw [C.eT] at ht
  have tth : Zd.th t = some .tcb := (J.sr.thT t).2 ht
  have yO := P.sub _ (isSlot_fhA tth)
  have was := J.fhOK t ht
  rw [P.capK _ yO (poolRec_fhNe C J P tth C.holdP C.absP) (poolRec_fhNe C J P tth C.holdD C.absD)]
  exact was.imp id fun ⟨ep, b0, b1, b2, b3, b4, e, he⟩ => ⟨ep, b0, b1, b2, b3, b4, e, poolRec_grow C J P _ _ he⟩

/-- The parent and destination slots are no TCB's timeout-handler slot. -/
theorem poolRec_tmoNe {t : U64} (tth : Zd.th t = some .tcb) {d : CslotPtr}
    (hd : ∃ q, d.1 = specPtr q ∧ Zd.th q = some (.cnode d.2.length)) (ad : AbsSlotA Zd.th d) :
    slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ≠ cslotAddrA d := by
  obtain ⟨q, eq, hq⟩ := hd
  intro e
  have a1 : AbsSlotA Zd.th (specPtr t, Fl4SpecA64.tcbCnodeIndex 4) :=
    ⟨t, rfl, Or.inr ⟨tth, 4, by unfold tcbSlotsA; omega, rfl⟩⟩
  have ea : cslotAddrA (specPtr t, Fl4SpecA64.tcbCnodeIndex 4) = cslotAddrA d := by
    rw [← e, slotIdx_tmoA]
    unfold cslotAddrA
    rw [ofBl_tcbIdx 4 (by omega)]
  have := cslotAddrA_inj J.j.1.place a1 ad ea
  rw [← this] at eq
  have e2 := specPtr_inj eq
  rw [← e2, tth] at hq
  cases hq

theorem poolRec_vfh : VfhA st Zn.T s5 := by
  intro t ht
  rw [C.eT] at ht
  have tth : Zd.th t = some .tcb := (J.sr.thT t).2 ht
  refine ⟨?_, ?_⟩
  · rw [P.capK _ (P.sub _ (isSlot_fhA tth)) (poolRec_fhNe C J P tth C.holdP C.absP) (poolRec_fhNe C J P tth C.holdD C.absD)]
    exact (J.vfh t ht).1
  · rw [P.capK _ (P.sub _ (isSlot_tmoA tth)) (poolRec_tmoNe C J P tth C.holdP C.absP) (poolRec_tmoNe C J P tth C.holdD C.absD)]
    exact (J.vfh t ht).2

theorem poolRec_zwf : DelInvA st Zn.th s5 := by
  intro y hy p zt k h
  rw [C.eth] at hy ⊢
  rcases poolRec_capA C J P (P.sub y hy) with g | g | g
  · rw [g] at h; cases h
  · rw [g] at h; cases h
  · rw [g] at h
    exact J.zwf y hy p zt k h

theorem poolRec_schedValid : SchedValidA σ' := by
  have O := poolRt_specObjA P.fresh P.pool P.kh P.glob
  have keep : ∀ q ko, σ1.kheap q = some ko → (∀ r cs, ko ≠ .cnode r cs) →
      σ'.kheap q = some ko := O.keep
  have act : ∀ q, ScActiveAtA σ1 q → ScActiveAtA σ' q := fun q ⟨y, k, e, g⟩ =>
    ⟨y, k, keep q _ e (fun _ _ h => by cases h), g⟩
  refine ⟨fun dm pr t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_, fun t hm => ?_⟩
  · rw [O.glob.rq] at hm
    obtain ⟨⟨x, sc, e, es, g⟩, nr⟩ := J.schedValid.rq dm pr t hm
    exact ⟨⟨x, sc, keep t _ e (fun _ _ h => by cases h), es, act _ g⟩, by rw [O.glob.rls]; exact nr⟩
  · rw [O.glob.act] at e1
    rw [O.glob.cur, O.glob.idle] at e2
    obtain ⟨⟨x, sc, e, es, g⟩, nr⟩ := J.schedValid.act e1 e2
    rw [O.glob.cur, O.glob.rls]
    exact ⟨⟨x, sc, keep _ _ e (fun _ _ h => by cases h), es, act _ g⟩, nr⟩
  · rcases O.back t _ e1 (fun _ _ h => by cases h) with old | ⟨-, e⟩
    · exact act _ (J.schedValid.blk t x sc old e2 e3)
    · cases e
  · rw [O.glob.rls] at hm
    obtain ⟨x, sc, e, es, g⟩ := J.schedValid.rls t hm
    exact ⟨x, sc, keep t _ e (fun _ _ h => by cases h), es, act _ g⟩

theorem poolRec_utWin : UtWinCapA st OSd s5 := by
  intro u hu p sb f h
  rcases poolRec_capA C J P hu with g | g | g
  · rw [g] at h
    cases h
    exact J.utWin _ P.mem _ _ _ P.cap
  · rw [g] at h; cases h
  · rw [g] at h
    exact J.utWin u hu p sb f h

theorem poolRec_devWin : DevWinCapA st OSd s5 := by
  intro u hu
  rcases poolRec_capA C J P hu with g | g | g
  · exact ⟨fun p sb f h => (by rw [g] at h; cases h), fun p sz r mp e a v h => (by rw [g] at h; cases h)⟩
  · exact ⟨fun p sb f h => (by rw [g] at h; cases h), fun p sz r mp e a v h => (by rw [g] at h; cases h)⟩
  · rw [g]
    exact J.devWin u hu

theorem poolRec_frTh : FrThA st Zn.th OSd s5 := by
  intro y hy p size rights x1 x2 x3 x4 bits h hb
  rw [C.eth]
  rcases poolRec_capA C J P hy with g | g | g
  · rw [g] at h; cases h
  · rw [g] at h; cases h
  · rw [g] at h
    exact J.frTh y hy p size rights x1 x2 x3 x4 bits h hb

theorem poolRec_userFr : UserFrSpecA st (PoolH Hd frame 12) OSd s5 σ' := by
  intro y hy p size rights mp ept asid va h
  rcases poolRec_capA C J P hy with g | g | g
  · rw [g] at h; cases h
  · rw [g] at h; cases h
  · rw [g] at h
    obtain ⟨b, pg, hHb, hk, hb1, hb2⟩ := J.userFr y hy p size rights mp ept asid va h
    have ne : specPtr b ≠ specPtr frame := fun e => by rw [e, P.fresh] at hk; cases hk
    rcases P.kh _ ne with k | ⟨r, cs, cs', h1, -⟩
    · exact ⟨b, pg, poolRec_grow C J P _ _ hHb, by rw [k]; exact hk, hb1, hb2⟩
    · rw [h1] at hk; cases hk

/-! ### Words kept by the pool's footprint -/

/-- A word of a VCPU of the record is kept. -/
theorem poolRec_vcWord {v o : U64} (hv : v ∈ Zd.V) (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
    L.mem s5 (wa v o) = L.mem sr (wa v o) := by
  obtain ⟨hv12, ev, al, -, -⟩ := utVc_wordA J hv ho h8
  refine poolRt_memA J P al (J.vcOS _ ⟨v, hv, o, ho, h8, rfl⟩) (fun ⟨g1, g2⟩ => ?_)
    (fun e => J.vsVc _ (.asid i P.hi) ⟨v, hv, o, ho, h8, e.symm⟩)
  exact (poolRt_clrA J P).inObj (Or.inr (Or.inr (Or.inr ⟨_, hv12, rfl⟩))) (a := wa v o) (by omega)
    (by simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow]; omega) ⟨g1, g2⟩

/-- A TCB word above the slots is kept. -/
theorem poolRec_tcbWord {t K : U64} (ht : t ∈ Zd.T) (h1 : 224 ≤ K.val) (h2 : K.val < 4096) (h8 : K.val % 8 = 0)
    (h3 : K.val ≠ 3584) : L.mem s5 (wa t K) = L.mem sr (wa t K) := by
  obtain ⟨al, -⟩ := utT_wordA J ht h2 h8
  have W := ut_tcbFieldA J ht h1 h2
  have f := (ut_tcbThA J ht).2
  have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  exact poolRt_memA J P al (utRt_tcbOffA J ht al (by omega) (by omega) (by omega)).1
    (ut_where_regionA J (poolRt_clrA J P) W) (poolRt_atOffA J P.hi W)

theorem poolRec_vcBack : ∀ v ∈ Zn.V, L.mem s5 v ≠ 0#u64 →
    L.mem s5 (wa (L.mem s5 v) 3664#u64) = v := by
  intro v hv h0
  rw [C.eV] at hv
  have e0 : L.mem s5 v = L.mem sr v := by
    have := poolRec_vcWord C J P (o := 0#u64) hv (by decide) (by decide)
    rwa [wa_zeroVcA] at this
  rw [e0] at h0 ⊢
  have tT : L.mem sr v ∈ Zd.T := (J.vcRun.vtcb v hv).resolve_left h0
  rw [poolRec_tcbWord C J P tT (K := 3664#u64) (by decide) (by decide) (by decide) (by decide)]
  exact J.vcBack v hv h0

theorem poolRec_runBack : ∀ t ∈ Zn.T, L.mem s5 (runVcpuA t) ≠ 0#u64 →
    L.mem s5 (wa (L.mem s5 (runVcpuA t)) 24#u64) = t := by
  intro t ht h0
  rw [C.eT] at ht
  have e0 : L.mem s5 (runVcpuA t) = L.mem sr (runVcpuA t) :=
    poolRec_tcbWord C J P ht (K := 3672#u64) (by decide) (by decide) (by decide) (by decide)
  rw [e0] at h0 ⊢
  have vV : L.mem sr (runVcpuA t) ∈ Zd.V := (J.vcRun.run t ht).resolve_left h0
  rw [poolRec_vcWord C J P vV (o := 24#u64) (by decide) (by decide)]
  exact J.runBack t ht h0

/-- The spec's domain schedule is kept. -/
theorem poolRec_domKeep : DomKeepA σ1 σ' := by
  obtain ⟨ms', ko3, σ5, -, -, -, -, -, -, ⟨ko5, b, v, h5, -⟩, h'⟩ := C.expo.spec
  subst h' h5
  exact DomKeepA.ofKey rfl

theorem poolRec_domOK : Sched.NdOKA (st := st) s5 σ' := by
  have hks : (L.ksb sr).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have Cl := poolRt_clrA J P
  refine J.domOK.keepS J.sr.toSchedSRN (poolRec_domKeep C J P) P.w.1 P.w.2.1 fun b hb hd => P.w.mem_eq hb (fun h => ?_)
  rcases h with h | ⟨g1, g2⟩ | e
  · exact J.capw_domA h hd
  · unfold DomW at hd
    rcases Cl.ks with g | g <;> omega
  · rw [e, DomW] at hd
    rw [atAF_valA hks P.hi] at hd
    omega

theorem poolRec_ipi : Sched.SilentScheduleIpiA (st := st) s5 := by
  have hks : (L.ksb sr).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have Cl := poolRt_clrA J P
  refine J.ipiKeepOf P.w fun o ho h => ?_
  obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
  rcases h with h | ⟨g1, g2⟩ | e
  · exact J.ipi_capwA ho h
  · rcases Cl.ks with g | g <;> omega
  · have := congrArg UScalar.val e
    rw [atAF_valA hks P.hi] at this
    omega

theorem poolRec_vcSnap : VcpuStateSnapA Zn.V (L.mem s5) σ' := by
  have conv : ∀ v ∈ Zn.V, ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      σ1.kheap (specPtr v) = some (.archObj (.vcpu x)) := fun v _ x hk => by
    have ne : specPtr v ≠ specPtr frame := fun e => by rw [e, P.pool] at hk; cases hk
    rcases P.kh _ ne with k | ⟨r, cs, cs', h1, h2, -⟩
    · rw [← k]; exact hk
    · rw [h2] at hk; cases hk
  refine ⟨fun v hv x hk => ?_, fun v hv x hk => ?_⟩
  · have exy := conv v hv x hk
    rw [C.eV] at hv
    obtain ⟨g1, g2, g3, g4, g5⟩ := J.vcSnap.snap v hv x exy
    have words : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s5 (wa v o) = L.mem sr (wa v o) := fun o o1 o8 =>
      poolRec_vcWord C J P hv o1 o8
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨o1, o2⟩ := snapOffA i hi
      rw [words _ o1 o2]; exact g1 i hi
    · rw [words 16#u64 (by simp) (by simp)]; exact g2
    · rw [words 32#u64 (by simp) (by simp)]; exact g3
    · rw [words 40#u64 (by simp) (by simp)]; exact g4
    · rw [words 8#u64 (by simp) (by simp)]; exact g5
  · rw [C.eV] at hv
    exact J.vcSnap.mask v hv x (conv v (by rw [C.eV]; exact hv) x hk)

/-- **The record-edit-#5/#6 fields and the tail but `bufVs` after MakePool** (module docstring). `symL` is Group C's
`SymL` over the grown heap. -/
theorem poolRt_recA (symL : SymL st (PoolH Hd frame 12) Zn.Cs s5) :
    PoolRecOutA st Zn (PoolH Hd frame 12) OSd s5 σ' :=
  { heapWin := poolRec_heapWin C J P
    coresAll := poolRec_coresAll C J P
    ptCapIn := poolRec_ptCapIn C J P
    symL := symL
    fhOK := poolRec_fhOK C J P
    vfh := poolRec_vfh C J P
    zwf := poolRec_zwf C J P
    schedValid := poolRec_schedValid C J P
    utWin := poolRec_utWin C J P
    devWin := poolRec_devWin C J P
    vcBack := poolRec_vcBack C J P
    runBack := poolRec_runBack C J P
    vcOS := fun b hb => J.vcOS b (by rwa [C.eV] at hb)
    userFr := poolRec_userFr C J P
    frTh := poolRec_frTh C J P
    vcSnap := poolRec_vcSnap C J P
    domOK := poolRec_domOK C J P
    ipiZero := poolRec_ipi C J P }

theorem poolRec_fit : frame.val + 4096 ≤ 2 ^ 64 := by
  have h1 := (J.sys.sysl.sys.ur _ P.mem frame 12#u64 fi false P.cap).1.1
  have h12 : (12#u64 : U64).val = 12 := rfl
  rw [h12] at h1
  have hfl : frame.val < 2 ^ 64 := by simpa using frame.hBounds
  simp only [Nat.reducePow] at h1 ⊢
  omega

/-- **`bufVs` after MakePool**: the reachable VSpace set grows by the pool page only (`hgrow`, from A64 P1's end
state), and no tracked buffer word lies in the pool page (buffer words are frame words of `OS` caps; their typed
objects are off the block). -/
theorem poolRt_bufVsA {Tb' : Set U64} {Lv' : U64 → Nat}
    (hgrow : utVsPtA st (insert frame Pp) Tb' Lv' s5 ⊆ utVsPtA st Pp Tb Lv sr ∪ {frame}) :
    ∀ b, Endp.BufW Bf b → ¬ VsR (L.ksb s5) (utVsPtA st (insert frame Pp) Tb' Lv' s5) b := by
  intro b hb hv
  rw [P.w.1] at hv
  rcases hv with ⟨p, hp, o, h1, h2, e⟩ | hv
  · rcases hgrow hp with g | g
    · exact J.bufVs b hb (Or.inl ⟨p, g, o, h1, h2, e⟩)
    · have pe : p = frame := g
      subst pe
      obtain ⟨al, y, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, g1, g2⟩ := J.bufOff.frameWordsA hb
      obtain ⟨b0, len, th, tb1, tb2⟩ := J.frTh y hO ptr size rights x1 x2 x3 x4 bits hc hs
      have jo : JointObjectA Zd Hd b0 len := Or.inr (Or.inr (Or.inl ⟨_, th, rfl⟩))
      have fit := poolRec_fit C J P
      have ev : (wa p o).val = p.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      rw [e] at g1 g2
      have g1' := le_trans (show b0.val ≤ ptr.val by omega) g1
      have g2' := lt_of_lt_of_le g2 (show ptr.val + 2 ^ bits.val ≤ b0.val + len by omega)
      exact (poolRt_clrA J P).inObj jo g1' g2' ⟨by omega, by omega⟩
  · exact J.bufVs b hb (Or.inr hv)

end

end

end Fl4ProofsA64.P3
