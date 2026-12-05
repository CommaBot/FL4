import Fl4ProofsA64.P3.ScBudgetTopA
import Fl4SpecA64.Ext.SchedTail
import Fl4SpecA64.Init
import Fl4ProofsA64.P3.ScChooseA

/-!
Local next-domain writes and silent IPI dispatch. [J] `NdOKA` relates
the concrete array, limit, running index and start index to the spec's
domain schedule, and (record edit F1) the node-count word `NUM_NODES` to the platform's `numNodes`, and (record edit
F4) the `KERNEL_ROOT` word to the spec's global user VSpace (`armUsGlobalVspace`). The
zero-duration marker applies after the bounds
check. [S] The silent tail requires both IPI words to be zero.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

def domIndexWordA (s : S) : U64 :=
  L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOM_SCHED_IDX)

def domStartWordA (s : S) : U64 :=
  L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOM_SCHED_START)

private def domainWriteA (s : S) (off value : U64) : S :=
  L.wr s (core.num.U64.wrapping_add (L.ksb s) off) value

def nextDomainPrefixA (s : S) (index : U64) : S :=
  let s1 := domainWriteA (st := st) s layout.ks.DOM_SCHED_IDX index
  let s2 := L.wr s1 (L.nodeA s1 layout.node.REPROGRAM) 1#u64
  domainWriteA (st := st) s2 layout.ks.WORK_UNITS 0#u64

/-- [J] The finite concrete schedule words match the abstract entries.
The prefix writes preserve the selected domain entry. -/
structure NdOKA (s : S) (σ : State Unit) where
  index : (domIndexWordA (st := st) s).val = σ.domainIndex
  start : (domStartWordA (st := st) s).val = σ.domainStartIndex
  table : ∀ i : U64, i < layout.NUM_DOMAIN_SCHEDULES →
    ∃ (p : Domain × DomainDuration) (d w : U64), σ.domainList[i.val]? = some p ∧
      d.bv = ucast 64 p.1 ∧ w.bv = ucast 64 p.2 ∧
      sched.dom_sched_duration st s i = ok w ∧
      sched.dom_sched_domain st (nextDomainPrefixA (st := st) s i) i = ok d ∧
      sched.dom_sched_duration st (nextDomainPrefixA (st := st) s i) i = ok w
  startBound : domStartWordA (st := st) s < layout.NUM_DOMAIN_SCHEDULES
  /-- The one-domain build's table is initialized at boot and preserved by
  the domain invocations (x86 `DomListOK.dom`). -/
  dom : ∀ e ∈ σ.domainList, e.1 = 0
  /-- The spec table has FL4's number of entries (boot's two-entry list; the spec writes it only by `List.set`). -/
  len : σ.domainList.length = layout.NUM_DOMAIN_SCHEDULES.val
  /-- (record edit F1) The kernel-state block's node-count word `NUM_NODES` (offset 0) is the platform's `numNodes`
  (boot writes it; no step writes it: `DomW` covers it, and the scheduler write set `SKsA` starts at offset 8). -/
  nodes : (L.mem s (core.num.U64.wrapping_add (L.ksb s) 0#u64)).val = fl4A64Platform.numNodes
  /-- (record edit F4) **The `KERNEL_ROOT` word (offset 48, in `DomW`) is the spec's global user VSpace**:
  `vspace::kernel_root` reads it in `set_kernel_vm_root`, so `execIdle` / `execThread`'s `kernelRootWritesA σ` is what
  FL4 installs. Written once at boot, kept by every step off `DomW` and by every spec step (`DomKeepA.gvs`). -/
  kroot : specPtr (L.mem s (krA (L := L) s)) = σ.archState.armUsGlobalVspace

theorem krA_eq48A {s : S} : krA (L := L) s = core.num.U64.wrapping_add (L.ksb s) 48#u64 := by
  unfold krA
  rw [show layout.ks.KERNEL_ROOT = 48#u64 from by unfold layout.ks.KERNEL_ROOT; rfl]

theorem NdOKA.entry_domain_zero {s : S} {σ : State Unit}
    (H : NdOKA (st := st) s σ) {i : Nat} {e : Domain × DomainDuration}
    (entry : σ.domainList[i]? = some e) : e.1 = 0 :=
  H.dom e (List.mem_of_getElem? entry)

/-- The default schedule and its end marker both name domain zero. -/
theorem initial_domain_list_zeroA (e : Domain × DomainDuration)
    (h : e ∈ (initASt (Z := Unit)).domainList) : e.1 = 0 := by
  simpa [initASt] using (show e ∈ ([(0, -1), (0, 0)] : List (Domain × DomainDuration)) → e.1 = 0 from by
    intro h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl <;> rfl) h

/-- Both AArch64 boot views inherit the single-domain schedule. -/
theorem boot_domain_list_zeroA (kb ib : U64) (nc : Nat) (now mt slice : U64)
    (e : Domain × DomainDuration) :
    (e ∈ (bootSA kb ib nc now mt).domainList → e.1 = 0) ∧
    (e ∈ (w1SA kb ib nc now mt slice).domainList → e.1 = 0) :=
  ⟨initial_domain_list_zeroA e, initial_domain_list_zeroA e⟩

/-- `DomainScheduleConfigure` checks the domain argument against
`NUM_DOMAINS`. `DomainScheduleSetStart` changes only the cursors. -/
theorem domain_list_set_zeroA {entries : List (Domain × DomainDuration)}
    (h : ∀ e ∈ entries, e.1 = 0) (i : Nat) (duration : DomainDuration) :
    ∀ e ∈ entries.set i (0, duration), e.1 = 0 := by
  intro e he
  induction entries generalizing i with
  | nil => simp at he
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact h e (List.mem_cons_of_mem _ he)
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at he
      rcases he with rfl | he
      · exact h e (List.mem_cons_self ..)
      · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i he

set_option maxHeartbeats 600000 in
private theorem domainAdvanceA {s : S} {σ : State Unit} (H : NdOKA (st := st) s σ) :
    let i := core.num.U64.wrapping_add (domIndexWordA (st := st) s) 1#u64
    (if i ≥ layout.NUM_DOMAIN_SCHEDULES then ok (domStartWordA (st := st) s) else do
      let dur ← sched.dom_sched_duration st s i
      if dur = 0#u64 then ok (domStartWordA (st := st) s) else ok i) ⦃ k =>
      k < layout.NUM_DOMAIN_SCHEDULES ∧
      k.val = fl4NextDomainIndex layout.NUM_DOMAIN_SCHEDULES.val σ.domainIndex σ.domainStartIndex σ.domainList ⦄ := by
  let i := core.num.U64.wrapping_add (domIndexWordA (st := st) s) 1#u64
  have hi : i.val = (σ.domainIndex + 1) % 2^64 := by
    simp [i, core.num.U64.wrapping_add_val_eq, H.index, U64.size_def, U64.numBits]
  have eq : i ≥ layout.NUM_DOMAIN_SCHEDULES ↔ layout.NUM_DOMAIN_SCHEDULES.val ≤ i.val := Iff.rfl
  change (if i ≥ layout.NUM_DOMAIN_SCHEDULES then _ else _) ⦃ _ ⦄
  unfold fl4NextDomainIndex
  rw [← hi]
  dsimp only
  by_cases b : i ≥ layout.NUM_DOMAIN_SCHEDULES
  · simpa only [if_pos b, if_pos (eq.1 b), WP.spec_ok] using And.intro H.startBound H.start
  · have ib : i < layout.NUM_DOMAIN_SCHEDULES := by
      change ¬layout.NUM_DOMAIN_SCHEDULES.val ≤ i.val at b
      exact Nat.lt_of_not_ge b
    obtain ⟨p, d, w, hp, _, hv, hd, _, _⟩ := H.table i ib
    have z : w = 0#u64 ↔ p.2 = 0 := by
      constructor
      · intro e
        have e' := congrArg BitVec.toNat hv
        rw [e] at e'
        have lt : p.2.toNat < 2 ^ 64 :=
          Nat.lt_of_lt_of_le p.2.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at e'
        change 0 = p.2.toNat % 2^64 at e'
        rw [Nat.mod_eq_of_lt lt] at e'
        exact e'.symm
      · intro e
        apply eq_of_bv
        simpa [e] using hv
    rw [if_neg b, if_neg (fun h => b (eq.2 h)), hd, bind_ok, hp]
    change (if w = 0#u64 then _ else _) ⦃ k => _ ∧ UScalar.val k = (if p.2 = 0 then _ else _) ⦄
    by_cases h0 : w = 0#u64
    · simp only [if_pos h0, if_pos (z.1 h0), WP.spec_ok]
      exact ⟨H.startBound, H.start⟩
    · simp only [if_neg h0, if_neg (fun e => h0 (z.2 e)), WP.spec_ok]
      exact ⟨ib, rfl⟩

/-- The concrete configure decoder's successful one-domain guard fixes its
domain argument before the table write. -/
theorem domain_configure_word_zeroA {d : U64} (valid : d < layout.NUM_DOMAINS) : d = 0#u64 := by
  apply UScalar.eq_of_val_eq
  change d.val < layout.NUM_DOMAINS.val at valid
  have one : layout.NUM_DOMAINS.val = 1 := by
    unfold layout.NUM_DOMAINS fl4_abi.config.NUM_DOMAINS
    rfl
  rw [one] at valid
  have zero : (0#u64 : U64).val = 0 := rfl
  omega

/-- The abstract configure operation produces the domain-list field. -/
theorem domain_schedule_configure_zeroA {σ τ : State Unit} {i : Nat} {w : DomainDuration}
    (h : ∀ e ∈ σ.domainList, e.1 = 0)
    (step : ((), τ) ∈ (domainScheduleConfigure i 0 w σ).1) :
    ∀ e ∈ τ.domainList, e.1 = 0 := by
  change ((), τ) ∈ ({((), {σ with domainList := σ.domainList.set i (0, w)})} :
    Set (Unit × State Unit)) at step
  have eq := (Prod.mk.inj (Set.mem_singleton_iff.1 step)).2
  rw [eq]
  exact domain_list_set_zeroA h i w

set_option maxHeartbeats 600000 in
/-- The five concrete next-domain writes and the matching choice in the
abstract domain list, including the zero-duration sentinel. -/
theorem next_domain_wordsA {s : S} {σ : State Unit} (H : NdOKA (st := st) s σ) :
    sched.next_domain st s ⦃ s' => ∃ k d w : U64,
      let i := fl4NextDomainIndex layout.NUM_DOMAIN_SCHEDULES.val σ.domainIndex σ.domainStartIndex σ.domainList
      k.val = i ∧
      (∃ p, σ.domainList[i]? = some p ∧ p.1 = 0 ∧ d = 0#u64 ∧ w.bv = ucast 64 p.2) ∧
      s' = domainWriteA (st := st) (domainWriteA (st := st) (nextDomainPrefixA (st := st) s k) layout.ks.CUR_DOMAIN d)
        layout.ks.DOMAIN_TIME w ⦄ := by
  unfold sched.next_domain
  rw [eq_of_spec_fd (obj.ks_get.spec s _), bind_ok]
  simp only [lift, bind_ok, eq_of_spec_fd (obj.ks_get.spec s layout.ks.DOM_SCHED_START)]
  refine WP.spec_bind (domainAdvanceA H) ?_
  rintro i ⟨hi, hIndex⟩
  obtain ⟨p, d, w, hp, hd, hw, _, frD, frW⟩ := H.table i hi
  have p0 := H.entry_domain_zero hp
  have d0 : d = 0#u64 := eq_of_bv (by rw [hd, p0]; rfl)
  rw [eq_of_spec_fd (obj.ks_set.spec s _ _), bind_ok, eq_of_spec_fd (sched.set_reprogram.spec _), bind_ok,
    eq_of_spec_fd (obj.ks_set.spec _ _ _), bind_ok]
  change (do
    let d ← sched.dom_sched_domain st (nextDomainPrefixA (st := st) s i) i
    let t ← sched.dom_sched_duration st (nextDomainPrefixA (st := st) s i) i
    let s4 ← obj.ks_set st (nextDomainPrefixA (st := st) s i) layout.ks.CUR_DOMAIN d
    obj.ks_set st s4 layout.ks.DOMAIN_TIME t) ⦃ _ ⦄
  rw [frD, bind_ok, frW, bind_ok, eq_of_spec_fd (obj.ks_set.spec _ _ _), bind_ok,
    eq_of_spec_fd (obj.ks_set.spec _ _ _), WP.spec_ok]
  exact ⟨i, d, w, hIndex, ⟨p, hIndex ▸ hp, p0, d0, hw⟩, rfl⟩

/-- The Unit view has no deterministic work counter. The remaining
changes are the new domain position and time and its timer request. -/
theorem fl4NextDomain_unitA (limit : Nat) (σ : State Unit) :
    let index := fl4NextDomainIndex limit σ.domainIndex σ.domainStartIndex σ.domainList
    let entry := Fl4SpecA64.the σ.domainList[index]?
    fl4NextDomain (Z := Unit) limit σ =
      ({((), { σ with
        domainIndex := index
        curDomain := entry.1
        domainTime := ucast 64 entry.2
        reprogramTimer := true })}, False) := by
  let index := fl4NextDomainIndex limit σ.domainIndex σ.domainStartIndex σ.domainList
  let entry := Fl4SpecA64.the σ.domainList[index]?
  let q : State Unit := { σ with
    domainIndex := index
    curDomain := entry.1
    domainTime := ucast 64 entry.2
    reprogramTimer := true }
  change fl4NextDomain limit σ = ({((), q)}, False)
  unfold fl4NextDomain
  rw [nd_bind_oneSc (show NonDet.modify _ σ = ({((), q)}, False) from rfl)]
  unfold doExtendedOp
  rw [nd_bind_oneSc (show NonDet.get q = ({(q, q)}, False) from rfl)]
  have select : NonDet.selectF (NonDet.mkEf (NonDet.pure () q)) q = ({(((), q), q)}, False) := by
    apply Prod.ext
    · ext ⟨⟨u, s⟩, s'⟩
      simp [NonDet.pure, NonDet.selectF, NonDet.mkEf, Prod.mk.injEq]
    · simp [NonDet.pure, NonDet.selectF, NonDet.mkEf]
  change (NonDet.selectF (NonDet.mkEf (NonDet.pure () q)) >>= _) q = _
  rw [nd_bind_oneSc select]
  rfl

private theorem domainGlobalValA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {k : U64} (hk : k.val < 224) :
    (wa (L.ksb s) k).val = (L.ksb s).val + k.val := by
  have fits := H.ksFit
  have bound : 224 ≤ ksSizeA := by unfold ksSizeA; decide
  rw [wa_valm]
  exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 300000 in
/-- Frame the low global writes in `next_domain`. The current-domain
word remains zero, and the domain time and index reflect the entry. -/
theorem writeDomainGlobalA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {o : U64} (ho : o.val < 224) (hal : o.val % 8 = 0) (v : U64)
    (zero : o = 8#u64 → v = 0#u64) (index : Nat) :
    let s' := domainWriteA (st := st) s o v
    let τ := {σ with
      domainIndex := index
      domainTime := if o = 16#u64 then v.bv else σ.domainTime}
    YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrDA (st := st) Z m s s' σ τ := by
  let addr := wa (L.ksb s) o
  let s' := L.wr s addr v
  let τ := {σ with
    domainIndex := index
    domainTime := if o = 16#u64 then v.bv else σ.domainTime}
  have hold := H.sched.toSchedSRN
  have value : addr.val = (L.ksb s).val + o.val := domainGlobalValA hold ho
  have align : Aligned addr := by unfold Aligned; rw [value]; have := hold.ksb_al; omega
  have inside : (L.ksb s).val ≤ addr.val ∧ addr.val < (L.ksb s).val + ksSizeA := by
    rw [value]
    have : 224 ≤ ksSizeA := by unfold ksSizeA; decide
    omega
  have insideN : SKsA (L.ksb s) addr ∨ DomW (L.ksb s) addr := by
    unfold SKsA DomW; rw [value]; omega
  have W : WritesIn st s s' (MWrDA (st := st) Z m σ s) :=
    (writesIn_wr align).mono fun _ e => by
      subst e
      exact insideN.elim (fun h => Or.inl (Or.inr (Or.inl h))) Or.inr
  have nK (c : U64) (hc : c ∈ Z.Cs) (k : U64) (hk : k.val < 4288) (ha : k.val % 8 = 0) :
      L.mem s' (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := by
    have cl : c.val < 128 := by
      obtain ⟨n, _, hn, cs⟩ := hold.csN
      have := (cs c).1 hc
      omega
    have nval := nodeAt_valSc (s := s) hold.ksFit cl hk
    have na : Aligned (L.nodeAt s c k) := by unfold Aligned; rw [nval]; have := hold.ksb_al; omega
    exact L.mem_wr_ne align na (by rw [value, nval]; omega)
  have tK (t : U64) (ht : t ∈ Z.T) (k : U64) (hk : k.val < 4096) (ha : k.val % 8 = 0) :
      L.mem s' (wa t k) = L.mem s (wa t k) := by
    have tAlign := (hold.core.tcbs t ht).align
    have tFit := (hold.core.tcbs t ht).fits
    have tv : (wa t k).val = t.val + k.val := by rw [wa_valm]; omega
    have ta : Aligned (wa t k) := by unfold Aligned; rw [tv]; omega
    exact L.mem_wr_ne align ta (by rw [value, tv]; have := hold.tcb_ks ht; omega)
  have global (k : U64) (hk : k.val < 224) (ha : k.val % 8 = 0) :
      L.mem s' (wa (L.ksb s) k) = if o = k then v else L.mem s (wa (L.ksb s) k) := by
    by_cases e : o = k
    · subst k
      rw [if_pos rfl]
      exact L.mem_wr_same align
    · rw [if_neg e]
      have kv := domainGlobalValA hold hk
      exact L.mem_wr_ne align (by unfold Aligned; rw [kv]; have := hold.ksb_al; omega)
        (by rw [value, kv]; intro eq; exact e (UScalar.eq_of_val_eq (by omega)))
  have d0 : τ.curDomain = 0 ∧ L.mem s' (wa (L.ksb s) 8#u64) = 0#u64 := by
    refine ⟨hold.rest.curDom.1, ?_⟩
    rw [global _ (by decide) (by decide)]
    split
    · exact zero ‹_›
    · exact hold.rest.curDom.2
  have dt : τ.domainTime = (L.mem s' (wa (L.ksb s) 16#u64)).bv := by
    rw [global _ (by decide) (by decide)]
    change (if o = 16#u64 then v.bv else σ.domainTime) = _
    split
    · rfl
    · exact hold.rest.domTime
  have core : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    hold.core.agree W.1
      (fun t ht => ⟨tK t ht 3480#u64 (by decide) (by decide), tK t ht 3488#u64 (by decide) (by decide)⟩)
      (fun c hc k hk ha _ => nK c hc k hk ha)
      (fun t ht => tK t ht 3592#u64 (by decide) (by decide))
      (fun t ht => tK t ht 3520#u64 (by decide) (by decide))
      (fun t ht => tK t ht 3448#u64 (by decide) (by decide))
  have sc : ScStateRelA st Z.C m s' τ :=
    ⟨(hold.scr.wr_ks hold.scp align inside v).sc⟩
  have scWord (t : U64) (ht : t ∈ Z.T) : L.mem s' (scA t) = L.mem s (scA t) := by
    rw [scA_eq]
    exact tK t ht _ (by decide) (by decide)
  have R : SchedSRN st Z m κ s' τ := by
    refine hold.rebuildNodeDomainTimeA (Q' := Z.Q) (R' := Z.R) W.1 W.2.1
      (fun c hc k hk ha _ _ _ _ => nK c hc k (by omega) ha) d0 dt
      (fun t ht k e => tK t ht k (by rcases e with rfl | rfl | rfl <;> decide)
        (by rcases e with rfl | rfl | rfl <;> decide))
      sc (hold.scp.of_kheap (fun _ _ => rfl)) (fun _ _ x hx => ⟨x, hx, rfl, rfl⟩)
      ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_ hold.actOn (hold.inv.of_kheap rfl rfl) core
      hold.rest.rq hold.rest.rqDom hold.rest.rel hold.run ?_
    · intro t ht
      obtain ⟨x, hx, he⟩ := hold.sch.tcb t ht
      exact ⟨x, hx, (congrArg (optScA m) (scWord t ht)).symm ▸ he⟩
    · intro t ht
      rw [scWord t ht]
      exact hold.rest.scMem t ht
    · rw [nK _ hold.sch.cpuCs _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
      exact hold.sch.time
    · rw [nK _ hold.sch.cpuCs _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]
      exact hold.rest.consumed
    · rw [nK _ hold.sch.cpuCs _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])]
      exact hold.rest.repr
    · rw [nK _ hold.sch.cpuCs _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
      exact hold.sch.act
    · intro c hc
      exact (L.mem_wr_ne align (hold.scCoreFoot hc).1 (fun eq => by
        have outside := hold.scp.ks_out (hold.scCoreFoot hc).2
        change addr.val = (scCoreA c).val at eq
        rcases outside with h | h <;> omega)).trans (hold.scCore c hc)
  obtain ⟨states, mcp, links⟩ := yieldQueueFrameDA (σ' := τ) H.sched H.states H.mcp H.links rfl W
  exact ⟨⟨⟨R, RdA.of_eq H.sched.rd rfl rfl rfl⟩, states, mcp, links⟩, MFrDA.ofParts W (SKeepA.of_kheap rfl) (SSzA.of_kheap rfl)⟩



private theorem domKsValA {k off : U64} (fit : k.val + ksSizeA ≤ 2 ^ 64) (h : off.val < 224) :
    (core.num.U64.wrapping_add k off).val = k.val + off.val := by
  unfold ksSizeA at fit
  rw [wa_valm]
  omega

/-- The domain-advance prefix writes leave the table words alone. -/
private theorem domPrefixTableA {s : S} (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0)
    (cpu : (L.cpu s).val < 128) (i : U64) {b : U64} (ba : b.val % 8 = 0)
    (lo : (L.ksb s).val + 192 ≤ b.val) (hi : b.val < (L.ksb s).val + 224) :
    L.mem (nextDomainPrefixA (st := st) s i) b = L.mem s b := by
  have v24 := domKsValA (off := layout.ks.DOM_SCHED_IDX) fit (by simp [layout.ks.DOM_SCHED_IDX])
  have v40 := domKsValA (off := layout.ks.WORK_UNITS) fit (by simp [layout.ks.WORK_UNITS])
  have e24 : (layout.ks.DOM_SCHED_IDX).val = 24 := by simp [layout.ks.DOM_SCHED_IDX]
  have e40 : (layout.ks.WORK_UNITS).val = 40 := by simp [layout.ks.WORK_UNITS]
  have vn := nodeAt_valSc (s := s) (c := L.cpu s) (o := layout.node.REPROGRAM) fit cpu
    (by simp [layout.node.REPROGRAM])
  have er : (layout.node.REPROGRAM).val = 56 := by simp [layout.node.REPROGRAM]
  unfold nextDomainPrefixA domainWriteA
  dsimp only
  simp only [LawfulStore.nodeA, L.cpu_wr, L.ksb_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  rw [L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne]
  all_goals first
    | (unfold Aligned; omega)
    | omega

private theorem domReadsA {x y : S}
    (h : ∀ off : U64, 192 ≤ off.val → off.val < 224 → off.val % 8 = 0 →
      L.mem x (core.num.U64.wrapping_add (L.ksb x) off) = L.mem y (core.num.U64.wrapping_add (L.ksb y) off))
    {i : U64} (hi : i < layout.NUM_DOMAIN_SCHEDULES) :
    sched.dom_sched_duration st x i = sched.dom_sched_duration st y i ∧
    sched.dom_sched_domain st x i = sched.dom_sched_domain st y i := by
  have two : (layout.NUM_DOMAIN_SCHEDULES).val = 2 := by
    simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
  have : i.val = 0 ∨ i.val = 1 := by
    have : i.val < layout.NUM_DOMAIN_SCHEDULES.val := hi
    omega
  have cases : i = 0#u64 ∨ i = 1#u64 := by
    rcases this with e | e
    · exact Or.inl (UScalar.eq_of_val_eq (by simp [e]))
    · exact Or.inr (UScalar.eq_of_val_eq (by simp [e]))
  have table : layout.ks.DOM_SCHEDULE = ok 192#u64 := by
    unfold layout.ks.DOM_SCHEDULE layout.WORD
    rfl
  have get (z : S) (off : U64) : obj.ks_get st z off = ok (L.mem z (core.num.U64.wrapping_add (L.ksb z) off)) :=
    eq_of_spec_fd (obj.ks_get.spec z off)
  rcases cases with rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    simp only [sched.dom_sched_duration, sched.dom_sched_domain, table, lift, bind_ok, get] <;>
    exact congrArg ok (h _ (by decide) (by decide) (by decide))

/-- `NdOKA` after a move of the schedule position: the spec table and start are kept, the new position word matches,
and the start and table words are as before. -/
theorem NdOKA.moveIdx {s s1 : S} {σ σ1 : State Unit} (H : NdOKA (st := st) s σ)
    (hs : σ1.domainStartIndex = σ.domainStartIndex) (hl : σ1.domainList = σ.domainList)
    (hg : σ1.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace)
    (hk : L.ksb s1 = L.ksb s) (hc : L.cpu s1 = L.cpu s)
    (hi : (domIndexWordA (st := st) s1).val = σ1.domainIndex)
    (hw : ∀ b : U64, Aligned b → (b.val = (L.ksb s).val ∨ b.val = (L.ksb s).val + 32 ∨
      b.val = (L.ksb s).val + 48 ∨ ((L.ksb s).val + 192 ≤ b.val ∧ b.val < (L.ksb s).val + 224)) →
      L.mem s1 b = L.mem s b)
    (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128) :
    NdOKA (st := st) s1 σ1 := by
  have head (off : U64) (lo : off.val = 32 ∨ off.val = 48 ∨ 192 ≤ off.val) (hi : off.val < 224) (a8 : off.val % 8 = 0) :
      L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) off) = L.mem s (core.num.U64.wrapping_add (L.ksb s) off) := by
    rw [hk]
    have v := domKsValA fit hi
    exact hw _ (by unfold Aligned; omega) (by omega)
  have n0 : L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) 0#u64) =
      L.mem s (core.num.U64.wrapping_add (L.ksb s) 0#u64) := by
    rw [hk]
    have z : (0#u64 : U64).val = 0 := rfl
    have v := domKsValA fit (off := 0#u64) (by rw [z]; omega)
    exact hw _ (by unfold Aligned; omega) (by omega)
  have start : domStartWordA (st := st) s1 = domStartWordA (st := st) s :=
    head _ (by simp [layout.ks.DOM_SCHED_START]) (by simp [layout.ks.DOM_SCHED_START]) (by simp [layout.ks.DOM_SCHED_START])
  have kroot : specPtr (L.mem s1 (krA (L := L) s1)) = σ1.archState.armUsGlobalVspace := by
    rw [krA_eq48A, head 48#u64 (Or.inr (Or.inl (by decide))) (by decide) (by decide), hg, ← krA_eq48A]
    exact H.kroot
  refine ⟨hi, by rw [start, hs]; exact H.start, ?_, by rw [start]; exact H.startBound, by rw [hl]; exact H.dom,
    by rw [hl]; exact H.len, by rw [n0]; exact H.nodes, kroot⟩
  intro i hi
  obtain ⟨p, d, w, hp, hd, hw, r1, r2, r3⟩ := H.table i hi
  have fit1 : (L.ksb s1).val + ksSizeA ≤ 2 ^ 64 := by rw [hk]; exact fit
  have al1 : (L.ksb s1).val % 8 = 0 := by rw [hk]; exact al
  have cpu1 : (L.cpu s1).val < 128 := by rw [hc]; exact cpu
  have now := domReadsA (st := st) (x := s1) (y := s) (fun off lo h a => head off (Or.inr (Or.inr lo)) h a) hi
  have pk (z : S) (j : U64) : L.ksb (nextDomainPrefixA (st := st) z j) = L.ksb z := by
    unfold nextDomainPrefixA domainWriteA
    simp only [L.ksb_wr]
  have pre := domReadsA (st := st) (x := nextDomainPrefixA (st := st) s1 i)
    (y := nextDomainPrefixA (st := st) s i) (fun off lo h a => by
      rw [pk, pk]
      have v := domKsValA fit h
      have v1 := domKsValA fit1 h
      rw [domPrefixTableA fit1 al1 cpu1 i (by rw [v1]; omega) (by rw [v1]; omega) (by rw [v1]; omega),
        domPrefixTableA fit al cpu i (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)]
      exact head off (Or.inr (Or.inr lo)) h a) hi
  exact ⟨p, d, w, by rw [hl]; exact hp, hd, hw, now.1.trans r1, pre.2.trans r2, pre.1.trans r3⟩

/-- The header words after the five `next_domain` writes: the position word is the new index; the start and table
words are as before. -/
private theorem nextDomainHeadA {s : S} (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0)
    (cpu : (L.cpu s).val < 128) (k d w : U64) :
    let s' := domainWriteA (st := st) (domainWriteA (st := st) (nextDomainPrefixA (st := st) s k) layout.ks.CUR_DOMAIN d)
      layout.ks.DOMAIN_TIME w
    L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧ domIndexWordA (st := st) s' = k ∧
      ∀ b : U64, Aligned b → (b.val = (L.ksb s).val ∨ b.val = (L.ksb s).val + 32 ∨ b.val = (L.ksb s).val + 48 ∨
        ((L.ksb s).val + 192 ≤ b.val ∧ b.val < (L.ksb s).val + 224)) → L.mem s' b = L.mem s b := by
  have v8 := domKsValA (off := layout.ks.CUR_DOMAIN) fit (by simp [layout.ks.CUR_DOMAIN])
  have v16 := domKsValA (off := layout.ks.DOMAIN_TIME) fit (by simp [layout.ks.DOMAIN_TIME])
  have v24 := domKsValA (off := layout.ks.DOM_SCHED_IDX) fit (by simp [layout.ks.DOM_SCHED_IDX])
  have v40 := domKsValA (off := layout.ks.WORK_UNITS) fit (by simp [layout.ks.WORK_UNITS])
  have e8 : (layout.ks.CUR_DOMAIN).val = 8 := by simp [layout.ks.CUR_DOMAIN]
  have e16 : (layout.ks.DOMAIN_TIME).val = 16 := by simp [layout.ks.DOMAIN_TIME]
  have e24 : (layout.ks.DOM_SCHED_IDX).val = 24 := by simp [layout.ks.DOM_SCHED_IDX]
  have e40 : (layout.ks.WORK_UNITS).val = 40 := by simp [layout.ks.WORK_UNITS]
  have vn := nodeAt_valSc (s := s) (c := L.cpu s) (o := layout.node.REPROGRAM) fit cpu
    (by simp [layout.node.REPROGRAM])
  have er : (layout.node.REPROGRAM).val = 56 := by simp [layout.node.REPROGRAM]
  intro s'
  have kb : L.ksb s' = L.ksb s := by
    unfold s' nextDomainPrefixA domainWriteA; simp only [L.ksb_wr]
  have cp : L.cpu s' = L.cpu s := by
    unfold s' nextDomainPrefixA domainWriteA; simp only [L.cpu_wr]
  refine ⟨kb, cp, ?_, fun b ba hb => ?_⟩
  · unfold domIndexWordA
    rw [kb]
    unfold s' nextDomainPrefixA domainWriteA
    dsimp only
    simp only [LawfulStore.nodeA, L.cpu_wr, L.ksb_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    rw [L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_same]
    all_goals first
      | (unfold Aligned; omega)
      | (intro e; have := congrArg UScalar.val e; omega)
      | omega
  · have ba8 : b.val % 8 = 0 := ba
    unfold s' nextDomainPrefixA domainWriteA
    dsimp only
    simp only [LawfulStore.nodeA, L.cpu_wr, L.ksb_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    rw [L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne]
    all_goals first
      | (unfold Aligned; omega)
      | (intro e; have := congrArg UScalar.val e; omega)
      | omega

set_option maxHeartbeats 500000 in
/-- Relate the full advancement, including its work counter reset,
timer request and the zero-domain selection. -/
theorem next_domain_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (N : NdOKA (st := st) s σ) :
    sched.next_domain st s ⦃ s' => ∃ τ,
      fl4NextDomain (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrDA (st := st) Z m s s' σ τ ∧ NdOKA (st := st) s' τ ⦄ := by
  refine WP.spec_mono (next_domain_wordsA N) ?_
  rintro s' ⟨i, d, w, index, ⟨p, hp, p0, rfl, hw⟩, rfl⟩
  have aIdx : layout.ks.DOM_SCHED_IDX = 24#u64 := by unfold layout.ks.DOM_SCHED_IDX; rfl
  have aWork : layout.ks.WORK_UNITS = 40#u64 := by unfold layout.ks.WORK_UNITS; rfl
  have aDom : layout.ks.CUR_DOMAIN = 8#u64 := by unfold layout.ks.CUR_DOMAIN; rfl
  have aTime : layout.ks.DOMAIN_TIME = 16#u64 := by unfold layout.ks.DOMAIN_TIME; rfl
  obtain ⟨R1, F1⟩ := writeDomainGlobalA H (o := layout.ks.DOM_SCHED_IDX)
    (by rw [aIdx]; decide) (by rw [aIdx]; decide) i (fun e => ((by decide : (24#u64 : U64) ≠ 8#u64) (aIdx.symm.trans e)).elim) i.val
  obtain ⟨R2, F2⟩ := writeSchedulerTimerA R1 (o := layout.node.REPROGRAM) (Or.inl rfl) 1#u64
  obtain ⟨R3, F3⟩ := writeDomainGlobalA R2 (o := layout.ks.WORK_UNITS)
    (by rw [aWork]; decide) (by rw [aWork]; decide) 0#u64 (by intro; rfl) i.val
  obtain ⟨R4, F4⟩ := writeDomainGlobalA R3 (o := layout.ks.CUR_DOMAIN)
    (by rw [aDom]; decide) (by rw [aDom]; decide) 0#u64 (by intro; rfl) i.val
  obtain ⟨R5, F5⟩ := writeDomainGlobalA R4 (o := layout.ks.DOMAIN_TIME)
    (by rw [aTime]; decide) (by rw [aTime]; decide) w (fun e => ((by decide : (16#u64 : U64) ≠ 8#u64) (aTime.symm.trans e)).elim) i.val
  have fit := H.sched.toSchedSRN.ksFit
  have al := H.sched.toSchedSRN.ksb_al
  have cpu : (L.cpu s).val < 128 := by
    obtain ⟨n, -, hn, hcs⟩ := H.sched.toSchedSRN.csN
    exact lt_of_lt_of_le ((hcs _).1 H.sched.toSchedSRN.sch.cpuCs) hn
  have head := nextDomainHeadA (st := st) fit al cpu i 0#u64 w
  refine ⟨_, ?_, R5, (((F1.transA F2 rfl rfl).trans F3 rfl rfl).trans F4 rfl rfl).trans F5 rfl rfl,
    N.moveIdx rfl rfl rfl head.1 head.2.1 (congrArg (fun x : U64 => x.val) head.2.2.1) head.2.2.2 fit al cpu⟩
  rw [fl4NextDomain_unitA]
  dsimp only
  rw [hp, ← index]
  rw [the_someA, ← hw, p0, H.sched.rest.curDom.1]
  simp only [aTime, if_pos rfl, if_true, show decide ((1#u64 : U64) ≠ 0#u64) = true by decide]

/-- [P] Under the one-domain platform agreement the expiration check
has no effect. The separate choose-new branch can still advance a
zero-time domain. -/
theorem checkDomainTime_single_specA (σ : State Unit) (domains : numDomains = 1) :
    checkDomainTime (Z := Unit) σ = ({((), σ)}, False) := by
  unfold checkDomainTime
  rw [nd_gets_bindSc]
  have before : isCurDomainExpired σ = false := by simp [isCurDomainExpired, domains]
  rw [before]
  rfl

/-- Split the concrete choose-new operation once at its domain-time
read. The zero branch supplies all writes and the selected domain table
entry to the choice continuation. -/
theorem choose_new_thread_stepsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (a : A) (P : S × A → Prop)
    (stay : σ.domainTime ≠ 0 → sched.choose_thread st ar s a ⦃ P ⦄)
    (next : σ.domainTime = 0 → NdOKA (st := st) s σ)
    (advance : ∀ s' k d w,
      σ.domainTime = 0 →
      (let i := fl4NextDomainIndex layout.NUM_DOMAIN_SCHEDULES.val σ.domainIndex σ.domainStartIndex σ.domainList
       k.val = i ∧
        (∃ p, σ.domainList[i]? = some p ∧ p.1 = 0 ∧ d = 0#u64 ∧ w.bv = ucast 64 p.2) ∧
        s' = domainWriteA (st := st) (domainWriteA (st := st) (nextDomainPrefixA (st := st) s k) layout.ks.CUR_DOMAIN d)
          layout.ks.DOMAIN_TIME w) →
      sched.choose_thread st ar s' a ⦃ P ⦄) :
    sched.schedule_choose_new_thread st ar s a ⦃ P ⦄ := by
  unfold sched.schedule_choose_new_thread sched.domain_time
  rw [eq_of_spec_fd (obj.ks_get.spec s _), bind_ok]
  rw [show layout.ks.DOMAIN_TIME = 16#u64 from by unfold layout.ks.DOMAIN_TIME; rfl]
  let word := L.mem s (core.num.U64.wrapping_add (L.ksb s) 16#u64)
  change (Std.bind (if word = 0#u64 then sched.next_domain st s else ok s)
    (fun s' => sched.choose_thread st ar s' a)) ⦃ P ⦄
  have eq : word = 0#u64 ↔ σ.domainTime = 0 := by
    rw [H.rest.domTime]
    exact ⟨congrArg UScalar.bv, eq_of_bv⟩
  by_cases zero : word = 0#u64
  · rw [if_pos zero]
    refine WP.spec_bind (next_domain_wordsA (next (eq.1 zero))) ?_
    rintro s' ⟨k, d, w, h⟩
    exact advance s' k d w (eq.1 zero) h
  · rw [if_neg zero, bind_ok]
    exact stay (fun hz => zero (eq.2 hz))


/-- The concrete domain-schedule words (position, start and table, all in the kernel-state header after
`DOMAIN_TIME`) and the node-count word at offset 0 (record edit F1: the range starts at the block base, so it also
covers `CUR_DOMAIN` / `DOMAIN_TIME`) are kept: what the `domain` premises of the selector may also assume. -/
structure DomWordsA (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  word : ∀ b : U64, Aligned b → (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + 224 → L.mem s' b = L.mem s b

theorem DomWordsA.refl (s : S) : DomWordsA (st := st) s s := ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem DomWordsA.trans {s s1 s2 : S} (h1 : DomWordsA (st := st) s s1) (h2 : DomWordsA (st := st) s1 s2) :
    DomWordsA (st := st) s s2 :=
  ⟨h2.ksb.trans h1.ksb, h2.cpu.trans h1.cpu,
    fun b a lo hi => (h2.word b a (by rw [h1.ksb]; exact lo) (by rw [h1.ksb]; exact hi)).trans (h1.word b a lo hi)⟩

/-- `NdOKA.keep` asking only for the words `NdOKA` reads: the schedule position (24), start (32) and table
`[192, 224)`; `WORK_UNITS` (40) and the other global words may change. -/
theorem NdOKA.keepR {s s1 : S} {σ σ1 : State Unit} (H : NdOKA (st := st) s σ)
    (D : DomKeepA σ σ1) (hk : L.ksb s1 = L.ksb s) (hc : L.cpu s1 = L.cpu s)
    (hw : ∀ b : U64, Aligned b → DomW (L.ksb s) b → L.mem s1 b = L.mem s b) (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128) : NdOKA (st := st) s1 σ1 := by
  have head (off : U64) (lo : off.val = 24 ∨ off.val = 32 ∨ off.val = 48 ∨ 192 ≤ off.val) (hi : off.val < 224)
      (a8 : off.val % 8 = 0) :
      L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) off) = L.mem s (core.num.U64.wrapping_add (L.ksb s) off) := by
    rw [hk]
    have v := domKsValA fit hi
    exact hw _ (by unfold Aligned; omega) (by unfold DomW; omega)
  have index : domIndexWordA (st := st) s1 = domIndexWordA (st := st) s :=
    head _ (by simp [layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX])
  have start : domStartWordA (st := st) s1 = domStartWordA (st := st) s :=
    head _ (by simp [layout.ks.DOM_SCHED_START]) (by simp [layout.ks.DOM_SCHED_START]) (by simp [layout.ks.DOM_SCHED_START])
  have n0 : L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) 0#u64) =
      L.mem s (core.num.U64.wrapping_add (L.ksb s) 0#u64) := by
    rw [hk]
    have z : (0#u64 : U64).val = 0 := rfl
    have v := domKsValA fit (off := 0#u64) (by rw [z]; omega)
    exact hw _ (by unfold Aligned; omega) (by unfold DomW; omega)
  have kroot : specPtr (L.mem s1 (krA (L := L) s1)) = σ1.archState.armUsGlobalVspace := by
    rw [krA_eq48A, head 48#u64 (Or.inr (Or.inr (Or.inl (by decide)))) (by decide) (by decide), D.gvs,
      ← krA_eq48A]
    exact H.kroot
  refine ⟨by rw [index, D.index]; exact H.index, by rw [start, D.start]; exact H.start, ?_,
    by rw [start]; exact H.startBound, by rw [D.table]; exact H.dom, by rw [D.table]; exact H.len,
    by rw [n0]; exact H.nodes, kroot⟩
  intro i hi
  obtain ⟨p, d, w, hp, hd, hw, r1, r2, r3⟩ := H.table i hi
  have fit1 : (L.ksb s1).val + ksSizeA ≤ 2 ^ 64 := by rw [hk]; exact fit
  have al1 : (L.ksb s1).val % 8 = 0 := by rw [hk]; exact al
  have cpu1 : (L.cpu s1).val < 128 := by rw [hc]; exact cpu
  have now := domReadsA (st := st) (x := s1) (y := s) (fun off lo h a => head off (Or.inr (Or.inr (Or.inr lo))) h a) hi
  have pk (z : S) (j : U64) : L.ksb (nextDomainPrefixA (st := st) z j) = L.ksb z := by
    unfold nextDomainPrefixA domainWriteA
    simp only [L.ksb_wr]
  have pre := domReadsA (st := st) (x := nextDomainPrefixA (st := st) s1 i)
    (y := nextDomainPrefixA (st := st) s i) (fun off lo h a => by
      rw [pk, pk]
      have v := domKsValA fit h
      have v1 := domKsValA fit1 h
      rw [domPrefixTableA fit1 al1 cpu1 i (by rw [v1]; omega) (by rw [v1]; omega) (by rw [v1]; omega),
        domPrefixTableA fit al cpu i (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)]
      exact head off (Or.inr (Or.inr (Or.inr lo))) h a) hi
  exact ⟨p, d, w, by rw [D.table]; exact hp, hd, hw, now.1.trans r1, pre.2.trans r2, pre.1.trans r3⟩


/-- (record edit #8b-B1) A domain-schedule word is a header word `wa k o` (`o < 224`) of its block. -/
theorem DomW.wa_exists {k b : U64} (fit : k.val + ksSizeA ≤ 2 ^ 64) (h : DomW k b) :
    ∃ o : U64, o.val < 224 ∧ core.num.U64.wrapping_add k o = b := by
  have hksz : ksSizeA = 788736 := rfl
  unfold DomW at h
  have e : (⟨BitVec.ofNat 64 (b.val - k.val)⟩ : U64).val = b.val - k.val := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨BitVec.ofNat 64 (b.val - k.val)⟩, by rw [e]; omega, ?_⟩
  exact UScalar.eq_of_val_eq (by rw [wa_valm, e]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- (record edit #8b-B1) `NdOKA.keepR` from the scheduler relation at the earlier state (its block base is aligned and
fits, its core is a kernel core): what a step off the domain-schedule words (`DomW`) keeps. -/
theorem NdOKA.keepS {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ σ1 : State Unit}
    (H : SchedSRN st Z m κ s σ) (N : NdOKA (st := st) s σ) (D : DomKeepA σ σ1) (hk : L.ksb s1 = L.ksb s)
    (hc : L.cpu s1 = L.cpu s) (hw : ∀ b : U64, Aligned b → DomW (L.ksb s) b → L.mem s1 b = L.mem s b) :
    NdOKA (st := st) s1 σ1 := by
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  exact N.keepR D hk hc hw H.ksFit H.ksb_al (lt_of_lt_of_le ((hcs _).1 H.sch.cpuCs) hn)

/-- `NdOKA` follows from `NdOKA` at an earlier state when the spec position and table and the concrete domain
words are kept. -/
theorem NdOKA.keep {s s1 : S} {σ σ1 : State Unit} (H : NdOKA (st := st) s σ)
    (D : DomKeepA σ σ1) (W : DomWordsA (st := st) s s1) (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128) : NdOKA (st := st) s1 σ1 :=
  H.keepR D W.ksb W.cpu (fun b a h => W.word b a (by unfold DomW at h; omega) (by unfold DomW at h; omega)) fit al cpu

/-- (record edit F1) **The kernel's node count read from the record**: `ks_get` of `NUM_NODES` (offset 0) is the
platform's `numNodes` at any state with `NdOKA`. -/
theorem NdOKA.nodesGet {s : S} {σ : State Unit} (N : NdOKA (st := st) s σ) {nodes : U64}
    (h : obj.ks_get st s layout.ks.NUM_NODES = ok nodes) : nodes.val = fl4A64Platform.numNodes := by
  have e : layout.ks.NUM_NODES = 0#u64 := by unfold layout.ks.NUM_NODES; rfl
  rw [e, eq_of_spec_fd (obj.ks_get.spec s 0#u64)] at h
  rw [← ok_inj_ff h]
  exact N.nodes

/-- (record edit #8b-B) **`NdOKA` from the boot schedule words**: position and start `0`, entry 0 =
`(0, 2^56 - 1)`, entry 1 = `(0, 0)`, the spec at `initASt`'s schedule. -/
theorem NdOKA.of_bootWordsA {s : S} {σ : State Unit}
    (hi : σ.domainIndex = 0) (hst : σ.domainStartIndex = 0) (hl : σ.domainList = [(0, -1), (0, 0)])
    (w24 : L.mem s (core.num.U64.wrapping_add (L.ksb s) 24#u64) = 0#u64)
    (w32 : L.mem s (core.num.U64.wrapping_add (L.ksb s) 32#u64) = 0#u64)
    (w192 : L.mem s (core.num.U64.wrapping_add (L.ksb s) 192#u64) = 0#u64)
    (w200 : L.mem s (core.num.U64.wrapping_add (L.ksb s) 200#u64) = 72057594037927935#u64)
    (w208 : L.mem s (core.num.U64.wrapping_add (L.ksb s) 208#u64) = 0#u64)
    (w216 : L.mem s (core.num.U64.wrapping_add (L.ksb s) 216#u64) = 0#u64)
    (w0 : (L.mem s (core.num.U64.wrapping_add (L.ksb s) 0#u64)).val = fl4A64Platform.numNodes)
    (w48 : specPtr (L.mem s (core.num.U64.wrapping_add (L.ksb s) 48#u64)) = σ.archState.armUsGlobalVspace)
    (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128) :
    NdOKA (st := st) s σ := by
  have a24 : layout.ks.DOM_SCHED_IDX = 24#u64 := by unfold layout.ks.DOM_SCHED_IDX; rfl
  have a32 : layout.ks.DOM_SCHED_START = 32#u64 := by unfold layout.ks.DOM_SCHED_START; rfl
  have idx : domIndexWordA (st := st) s = 0#u64 := by unfold domIndexWordA; rw [a24]; exact w24
  have start : domStartWordA (st := st) s = 0#u64 := by unfold domStartWordA; rw [a32]; exact w32
  have two : (layout.NUM_DOMAIN_SCHEDULES).val = 2 := by
    simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
  refine ⟨by rw [idx, hi]; rfl, by rw [start, hst]; rfl, ?_, ?_, ?_, by
    rw [hl]; simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES], w0, by
    rw [krA_eq48A]; exact w48⟩
  rotate_left
  · rw [start]
    show (0#u64 : U64).val < layout.NUM_DOMAIN_SCHEDULES.val
    rw [two]; decide
  · intro e he
    rw [hl] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  intro i hlt
  have table : layout.ks.DOM_SCHEDULE = ok 192#u64 := by
    unfold layout.ks.DOM_SCHEDULE layout.WORD
    rfl
  have get (z : S) (off : U64) : obj.ks_get st z off = ok (L.mem z (core.num.U64.wrapping_add (L.ksb z) off)) :=
    eq_of_spec_fd (obj.ks_get.spec z off)
  have pk (j : U64) : L.ksb (nextDomainPrefixA (st := st) s j) = L.ksb s := by
    unfold nextDomainPrefixA domainWriteA
    simp only [L.ksb_wr]
  have pre (j : U64) (off : U64) (lo : 192 ≤ off.val) (h : off.val < 224) (a8 : off.val % 8 = 0) :
      L.mem (nextDomainPrefixA (st := st) s j)
        (core.num.U64.wrapping_add (L.ksb (nextDomainPrefixA (st := st) s j)) off) =
      L.mem s (core.num.U64.wrapping_add (L.ksb s) off) := by
    rw [pk]
    have v := domKsValA fit h
    exact domPrefixTableA fit al cpu j (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)
  have : i.val = 0 ∨ i.val = 1 := by
    have : i.val < layout.NUM_DOMAIN_SCHEDULES.val := hlt
    omega
  have cases : i = 0#u64 ∨ i = 1#u64 := by
    rcases this with e | e
    · exact Or.inl (UScalar.eq_of_val_eq (by simp [e]))
    · exact Or.inr (UScalar.eq_of_val_eq (by simp [e]))
  have o00 : core.num.U64.wrapping_add 192#u64 (core.num.U64.wrapping_mul 0#u64 16#u64) = 192#u64 := by decide
  have o01 : core.num.U64.wrapping_add (192#u64 : U64) 8#u64 = 200#u64 := by decide
  have o10 : core.num.U64.wrapping_add 192#u64 (core.num.U64.wrapping_mul 1#u64 16#u64) = 208#u64 := by decide
  have o11 : core.num.U64.wrapping_add (208#u64 : U64) 8#u64 = 216#u64 := by decide
  rcases cases with rfl | rfl
  · refine ⟨(0, -1), 0#u64, 72057594037927935#u64, by rw [hl]; rfl, by decide, by decide, ?_, ?_, ?_⟩
    · simp only [sched.dom_sched_duration, table, lift, bind_ok, get, o00, o01, w200]
    · simp only [sched.dom_sched_domain, table, lift, bind_ok, get, o00]
      rw [pre _ 192#u64 (by decide) (by decide) (by decide), w192]
    · simp only [sched.dom_sched_duration, table, lift, bind_ok, get, o00, o01]
      rw [pre _ 200#u64 (by decide) (by decide) (by decide), w200]
  · refine ⟨(0, 0), 0#u64, 0#u64, by rw [hl]; rfl, by decide, by decide, ?_, ?_, ?_⟩
    · simp only [sched.dom_sched_duration, table, lift, bind_ok, get, o10, o11, w216]
    · simp only [sched.dom_sched_domain, table, lift, bind_ok, get, o10]
      rw [pre _ 208#u64 (by decide) (by decide) (by decide), w208]
    · simp only [sched.dom_sched_duration, table, lift, bind_ok, get, o10, o11]
      rw [pre _ 216#u64 (by decide) (by decide) (by decide), w216]

theorem send_pending_silentA (s : S) (a : A)
    (lo : L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING) = 0#u64)
    (hi : L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI) = 0#u64) :
    smp.send_pending st ar s a = ok (s, a) := by
  unfold smp.send_pending
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok,
    eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok, lo, hi]
  simp only [lift, bind_ok, show (0#u64 ||| 0#u64) = 0#u64 from by decide, show (0#u64 != 0#u64) = false from by decide, Bool.false_eq_true, ↓reduceIte]

end

end Fl4ProofsA64.P3.Sched
