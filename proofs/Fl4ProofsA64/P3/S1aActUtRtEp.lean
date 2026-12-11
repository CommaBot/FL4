import Fl4ProofsA64.P3.S1aActUtRtAsm
import Fl4ProofsA64.P1.S1aActUtEp2

/-!
P3 (aarch64, W36, c3, step 9): **the main line's Retype of an Endpoint** (`ep_retype`), with the exits steps 10–11 read (`handoff/w36-ep2-waitsend-stmt.md`).

The instance of `rt_step` at `nt = 2` (size `2^4`), plus `S1aRtEnd.freshEp` / `.epOff`. Slot index `cf.d` of the root CNode `cn` and the object address `t` are parameters.
Exits at `y`: the slot's Endpoint cap; `epHeadA t = 0` and the `TAIL_STATE` word `0`; the object is aligned, outside every TCB window and `Ω`; `CONSUMED = 0`; the words of every other TCB above its cap slots (state, ready-queue words) and the two cap words of each of its slots unchanged.
The configuration record `Tcb3Cfg` (`tcbSrc`, `tcbExt`) is shared with the TCB step; the name is historical (rename at wave close).
The word `+3584` (`DEBUG_PREV`, the debug TCB list) of other TCBs is excluded from the unchanged words because the generic frame `RFw'` lists it.
Premises: hypotheses only (`EpGeom`: geometry of the entry state). No [S]/[J]/[W]/[V?]. Not covered: a joint witness of the premises (checked only when the main line is assembled). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **`RtGeom` and the new endpoint's words off the core node.** -/
structure EpGeom (s : BS) (H : Heap) (c sc cn nx t : U64) : Prop extends RtGeom s H c sc cn nx where
  ne : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < t.val ∨ t.val + 16 ≤ (bL.nodeAt s (bL.cpu s) o).val
  tcbCn : ∀ u : U64, H u = some .tcb → u.val + 4096 ≤ cn.val ∨ cn.val + 2 ^ 18 ≤ u.val

/-- **Main-line step 9: `Untyped_Retype` of an Endpoint** (module docstring). -/
theorem ep_retype {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a : WA} {c sc cn ib UT nfi t hi amt : U64} {cf : Tcb3Cfg}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : RtMsg (rcPre s c) c cn ib UT nfi 2#u64 0#u64 cf) (G : RtTgt (rcPre s c) cn UT nfi t 4#u64 cf)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    (KT : KTab AR1 Kt KLv) (hCur : CurScRun (rcPre s c) c sc)
    (Gm : EpGeom (rcPre s c) g.H c sc cn (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t)
    (hex : extra = rcExtra (tcbExt cn cf)) (hsl : slot = tcbSrc cn cf) :
    ∃ (g' : S1aG BS) (y : BS) (a' : WA),
      S1aStepG bst AR1 Kt Re KLv n ia ie K extra slot g s g' y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      RunCtx bst g.H.tcbs c sc cn ib y ∧
      -- the write set of the whole entry
      WritesIn bst s y (fun b => b = Endp.regA c layout.reg.FAULT_IP ∨ b = stA c ∨
        RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA 2#u64) (tcbSrc cn cf)
          (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t 4#u64 (djA cn cf.d) 1 b ∨
        SchedResW (rcPre s c) b) ∧
      SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS y extra slot ∧
      -- the heap
      g'.H t = some .ep ∧ g.H t = none ∧ g'.H.tcbs = g.H.tcbs ∧ g'.Cs = g.Cs ∧
      -- the exits of steps 10–11
      capA bst y (djA cn cf.d 0) = .Endpoint t 0#u64 true true true true ∧
      bL.mem y (epHeadA t) = 0#u64 ∧ bL.mem y (wa t layout.ep.TAIL_STATE) = 0#u64 ∧
      Aligned t ∧ (∀ b, Aligned b → InObj t .ep b → OutsideObjs bst g.H.tcbs g.Cs y b ∧ b ∉ g'.H.omega) ∧
      bL.mem y (bL.nodeA (rcPre s c) layout.node.CONSUMED) = 0#u64 ∧
      (∀ u F : U64, g.H u = some .tcb → u ≠ c → (224 ≤ F.val ∨ F.val % 32 = 0 ∨ F.val % 32 = 8) → F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3584 →
        bL.mem y (wa u F) = bL.mem (rcPre s c) (wa u F)) ∧
      -- the source Untyped
      (∃ nfi' : U64, nfi'.val = t.val + 16 - UT.val ∧ capA bst y (tcbSrc cn cf) = .Untyped UT cf.sb nfi' false) ∧
      -- the heap off the new object
      (∀ x, x ≠ t → g'.H x = g.H x) ∧
      -- the exit record, with `q` pinned by the decode
      (∃ (H' : Heap) (q : BS) (a1 ad : WA),
        g' = { g with H := H', OS := s1aRtSlots g.OS false 2#u64 0#u64 t 1#u64,
                      Hr := HvRt bst (s1aRtSlots g.OS false 2#u64 0#u64 t 1#u64) q, U := rtUserSet g.U t 2#u64 0#u64 1#u64 } ∧
        syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
        untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
          (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad)) := by
  have two : (2#u64 : U64).val = 2 := rfl
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  have hwk : ¬ WKA 2#u64 := by unfold WKA; rw [two]; omega
  have ers : untyped.retype_size 2#u64 0#u64 = ok (core.result.Result.Ok 4#u64) := by
    unfold untyped.retype_size
    rw [if_neg (by simp [fl4_abi.consts.object.Count]), object_size_eqA 2#u64 0#u64 (by norm_num), bind_ok]
    dsimp only
    rw [if_neg (by simp)]
    simp_all [fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped, fl4_abi.consts.object.SchedContext,
      fl4_abi.consts.bits.MAX_UNTYPED, fl4_abi.consts.bits.MIN_UNTYPED, fl4_abi.consts.bits.MIN_SCHED_CONTEXT, zA]
  obtain ⟨y, q, a', H', Ac1, Ub1, Ac', lo, hi', step, esys, Rg, pl, wW, E1, tail, ⟨nfi', hnfi, capS⟩, a1x, adx, hbr, hdec⟩ :=
    rt_step E R hcn M G (by simp [fl4_abi.consts.object.ArmVcpu]) (by simp [fl4_abi.consts.object.ArmStage2VSpace]) ers (by simp)
      hwk clk hhd ha hbud KT hCur Gm.toRtGeom hex hsl (fun q => (RtEN.fam (Or.inl two)))
  have hj : (0 : Nat) < (1#u64 : U64).val := by simp
  have b0 : bjA t (zA (2#u64 : U64).val 0#u64) 0 = t :=
    UScalar.eq_of_val_eq ((bj_facts (j := 0) (win := 1) (by omega) (E1.rt.creation.A.aw.trans E1.rt.creation.A.pf)).1.trans (by simp))
  have fr := E1.freshEp two hj
  rw [b0] at fr
  obtain ⟨obj, -, capq, zeroq⟩ := fr
  -- the heap
  have none0 : g.H t = none := by
    cases hH : g.H t with
    | none => rfl
    | some k =>
      exfalso
      have U := E1.rt.creation
      have h1 := U.hole t k hH
      have h2 := U.whR rfl
      have one : (1#u64 : U64).val = 1 := rfl
      have := Nat.two_pow_pos k.bits
      have := Nat.two_pow_pos (zA (2#u64 : U64).val 0#u64).val
      rw [one] at h2
      omega
  have same : ∀ x, x ≠ t → H' x = g.H x := fun x hx => by
    have U := E1.rt.creation
    cases hH : g.H x with
    | some k => exact U.grow x k hH
    | none =>
      cases hH' : H' x with
      | none => rfl
      | some k' =>
        exfalso
        rcases U.ex x k' hH' with h | ⟨-, j, hj', rfl, -⟩
        · exact absurd (h.symm.trans hH) (by simp)
        · have one : (1#u64 : U64).val = 1 := rfl
          have : j = 0 := by omega
          subst this
          exact hx b0
  have htcbs : H'.tcbs = g.H.tcbs := by
    ext u
    simp only [Heap.tcbs, Set.mem_setOf_eq]
    by_cases h : u = t
    · rw [h, obj, none0]; simp
    · rw [same u h]
  -- the object's alignment
  have talign : t.val % 8 = 0 := by
    obtain ⟨⟨Q, Rr, sq⟩, -⟩ := E1.blk
    obtain ⟨Es, EQ, w1, -, -, -, -, ty⟩ := sq.eps
    obtain ⟨hE, -, -⟩ := w1 _ ((ty.2.2.1 _).2 (Or.inl obj))
    exact hE.align
  have tfit : t.val + 16 ≤ 2 ^ 64 := by
    have h1 := G.fits
    have h2 := G.win.2
    rw [layout.PPTR_BASE.val_eq] at h2
    have e4 : (4#u64 : U64).val = 4 := rfl
    rw [e4] at h1
    omega
  have hstA : Aligned (stA c) := by rw [stA_eq]; exact field_aligned R.taddr (by simp) (by simp)
  -- every object word is outside the TCBs and the nodes
  have bits : HKind.ep.bits = 4 := by simp [HKind.bits]
  have off : ∀ b, Aligned b → InObj t .ep b → OutsideObjs bst H'.tcbs g.Cs q b ∧ b ∉ H'.omega := fun b al inside => by
    have h := E1.epOff two hj b al
    rw [b0] at h
    exact h inside
  have tailObj : ∀ b, Aligned b → InObj t .ep b → bL.mem y b = bL.mem q b := fun b al inside => by
    have o := (off b al inside).1.2.1 c (by rw [htcbs]; exact R.inT)
    have inb := inside
    unfold InObj at inb
    rw [bits] at inb
    refine tail.2.2 b al ?_
    rintro (e | e)
    · rw [e, vStA R.taddr] at o; omega
    · unfold SchedResW at e
      have node : ∀ k : U64, k.val < 4288 → b = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) k → False := fun k hk ek => by
        have := Gm.ne k hk
        rw [← ek] at this
        omega
      rcases e with e | e | e | e | e <;>
        exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
          layout.node.IPI_PENDING_HI]) e
  have zeroY : ∀ b, Aligned b → InObj t .ep b → bL.mem y b = 0#u64 := fun b al inside =>
    (tailObj b al inside).trans (zeroq b al inside)
  have ehead : epHeadA t = t := by
    apply UScalar.eq_of_val_eq
    unfold epHeadA layout.ep.HEAD
    rw [waV (by simp; omega)]; simp
  have ets : (wa t layout.ep.TAIL_STATE).val = t.val + 8 := by
    unfold layout.ep.TAIL_STATE
    rw [waV (by simp; omega)]; simp
  have alt : Aligned t := by unfold Aligned; omega
  -- the root CNode's words pass the tail
  have cnKeep : ∀ b : U64, Aligned b → cn.val ≤ b.val → b.val < cn.val + 2 ^ 18 → bL.mem y b = bL.mem q b := fun b al l1 l2 => by
    refine tail.2.2 b al ?_
    rintro (e | e)
    · have := Gm.cnc
      rw [e, vStA R.taddr] at l1 l2
      omega
    · unfold SchedResW at e
      have node : ∀ k : U64, k.val < 4288 → b = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) k → False := fun k hk ek => by
        have := Gm.ncn k hk
        rw [← ek] at this
        omega
      rcases e with e | e | e | e | e <;>
        exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
          layout.node.IPI_PENDING_HI]) e
  have capKeep : ∀ x : U64, cn.val ≤ x.val → x.val + 16 ≤ cn.val + 2 ^ 18 → x.val % 8 = 0 → capA bst y x = capA bst q x :=
    fun x l1 l2 l3 => by
      have x8 : (wa x 8#u64).val = x.val + 8 := waV (by have := Gm.cnFit; simp; omega)
      unfold capA
      rw [cnKeep x (by unfold Aligned; omega) (by omega) (by omega),
        cnKeep (wa x 8#u64) (by unfold Aligned; omega) (by omega) (by omega)]
  have cnA := Gm.cnAl
  have cnF := Gm.cnFit
  have vslot : ∀ k : U64, k.val < 2 ^ 13 → (slotIdx cn k).val = cn.val + 32 * k.val := fun k hk => by
    rw [slotIdx_valG (by omega)]
  have e0 : wa cf.d (⟨BitVec.ofNat 64 0⟩ : U64) = cf.d := by
    apply UScalar.eq_of_val_eq
    have h := cf.dlt
    have v0 : (⟨BitVec.ofNat 64 0⟩ : U64).val = 0 := rfl
    rw [core.num.U64.wrapping_add_val_eq, v0]
    simp [U64.size_def, U64.numBits]
  have vdst : (djA cn cf.d 0).val = cn.val + 32 * cf.d.val := by
    have h : djA cn cf.d 0 = slotIdx cn cf.d := by unfold djA; rw [e0]
    rw [h]; exact vslot _ (by have := cf.dlt; omega)
  have vsrc : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    have k := cf.klt
    have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
      rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
    unfold tcbSrc; rw [waV (by rw [mk]; omega), mk]
  -- `CONSUMED` and the other TCBs' words
  have consY : bL.mem y (bL.nodeA (rcPre s c) layout.node.CONSUMED) = 0#u64 := by
    have lt : (layout.node.CONSUMED).val < 4288 := by simp [layout.node.CONSUMED]
    have al : Aligned (bL.nodeA (rcPre s c) layout.node.CONSUMED) :=
      nodeAt_aligned R1.placed lt (by simp [layout.node.CONSUMED])
    refine (wW.2.2 _ al ?_).trans hCur.cons
    have cne : bL.nodeA (rcPre s c) layout.node.CONSUMED ≠ stA c := fun e => by
      have h1 := Gm.nc _ lt
      have h2 := congrArg UScalar.val e
      rw [vStA R.taddr] at h2
      change (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED).val = _ at h2
      omega
    rintro ((e | e) | (e | e))
    · exact cne e
    · exact (rt_foot_out Gm.toRtGeom hwk _ e).2.2 rfl
    · exact cne e
    · unfold SchedResW at e
      rcases e with e | e | e | e | e <;>
        exact Gm.ninj _ _ lt (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) (by simp [layout.node.CONSUMED, layout.node.SCHED_ACTION,
          layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) e
  have tcbKeep : ∀ u F : U64, g.H u = some .tcb → u ≠ c → (224 ≤ F.val ∨ F.val % 32 = 0 ∨ F.val % 32 = 8) → F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3584 →
      bL.mem y (wa u F) = bL.mem (rcPre s c) (wa u F) := fun u F hu hne l1 l2 l3 l4 => by
    have ta := Gm.tcbs u hu
    have ua : u.val % 4096 = 0 := by simpa using ta.align
    have uf := ta.fits
    have vF : (wa u F).val = u.val + F.val := waV (by omega)
    have ca : c.val % 4096 = 0 := by simpa using Gm.tc.align
    have uc : u.val ≠ c.val := fun h => hne (UScalar.eq_of_val_eq h)
    have uK := Gm.tcbCn u hu
    have notSt : wa u F ≠ stA c := fun e => by
      have h := congrArg UScalar.val e
      rw [vF, vStA R.taddr] at h
      omega
    have notNode : ∀ k : U64, k.val < 4288 → wa u F = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) k → False := fun k hk e => by
      have h := Gm.tcbN u hu k hk
      rw [← e, vF] at h
      omega
    refine wW.2.2 _ (by unfold Aligned; omega) ?_
    rintro ((e | e) | (e | e))
    · exact notSt e
    · have inCn : ∀ x : U64, cn.val ≤ x.val → x.val < cn.val + 2 ^ 18 → wa u F = x → False := fun x x1 x2 ex => by
        rw [← ex, vF] at x1 x2; omega
      have k := cf.klt
      have d := cf.dlt
      have s8 : ∀ (x : U64) (o : U64), x.val + 32 ≤ cn.val + 2 ^ 18 → o.val < 32 → (wa x o).val = x.val + o.val :=
        fun x o h1 h2 => waV (by omega)
      rcases e with h | h | h | ⟨hn0, h⟩ | ⟨i, hi, h⟩ | ⟨h, -, -⟩ | h | ⟨u', hu', h⟩
      · exact inCn _ (by omega) (by omega) h
      · have v := s8 (tcbSrc cn cf) 8#u64 (by omega) (by simp)
        have e8 : (8#u64 : U64).val = 8 := rfl
        exact inCn _ (by omega) (by omega) h
      · have v := s8 (tcbSrc cn cf) 24#u64 (by omega) (by simp)
        have e8 : (24#u64 : U64).val = 24 := rfl
        exact inCn _ (by omega) (by omega) h
      · rcases Gm.nxOk with ex | ⟨x1, x2⟩ | ⟨v, i, hv, hi, hx⟩
        · exact hn0 ex
        · have v := waV (u := nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) (k := 16#u64) (by simp; omega)
          have e8 : (16#u64 : U64).val = 16 := rfl
          exact inCn _ (by omega) (by omega) h
        · have tv := Gm.tcbs v hv
          have va : v.val % 4096 = 0 := by simpa using tv.align
          have vf := tv.fits
          have w := waV (u := nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) (k := 16#u64) (by simp; omega)
          have e8 : (16#u64 : U64).val = 16 := rfl
          have h' := congrArg UScalar.val h
          rw [vF, w] at h'
          omega
      · have i0 : i = 0 := by
          have one : (1 : Nat) = 1 := rfl
          omega
        subst i0
        rcases h with h | h | h | h
        · exact inCn _ (by omega) (by omega) h
        · have v := s8 (djA cn cf.d 0) 8#u64 (by omega) (by simp)
          have e8 : (8#u64 : U64).val = 8 := rfl
          exact inCn _ (by omega) (by omega) h
        · have v := s8 (djA cn cf.d 0) 16#u64 (by omega) (by simp)
          have e8 : (16#u64 : U64).val = 16 := rfl
          exact inCn _ (by omega) (by omega) h
        · have v := s8 (djA cn cf.d 0) 24#u64 (by omega) (by simp)
          have e8 : (24#u64 : U64).val = 24 := rfl
          exact inCn _ (by omega) (by omega) h
      · exact hwk h
      · refine notNode layout.node.DEBUG_TCBS (by simp [layout.node.DEBUG_TCBS]) ?_
        rw [h]
        unfold nwA
        rw [nodeAt_of_ksb (LawfulStore.ksb_wr ..), Gm.cpu0]
      · have tv := Gm.tcbs u' hu'
        have va : u'.val % 4096 = 0 := by simpa using tv.align
        have vf := tv.fits
        have vd : (dpA u').val = u'.val + 3584 := by unfold dpA; rw [waV (by simp; omega)]; simp
        have h' := congrArg UScalar.val h
        rw [vF, vd] at h'
        omega
    · exact notSt e
    · unfold SchedResW at e
      rcases e with e | e | e | e | e <;>
        exact notNode _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
          layout.node.IPI_PENDING_HI]) e
  have capY : capA bst y (djA cn cf.d 0) = .Endpoint t 0#u64 true true true true := by
    have d := cf.dlt
    exact (capKeep _ (by omega) (by omega) (by omega)).trans capq
  have srcY : capA bst y (tcbSrc cn cf) = .Untyped UT cf.sb nfi' false := by
    have k := cf.klt
    exact (capKeep _ (by omega) (by omega) (by omega)).trans capS
  have outY : ∀ b, Aligned b → InObj t .ep b → OutsideObjs bst g.H.tcbs g.Cs y b ∧ b ∉ H'.omega := fun b al inside => by
    obtain ⟨o, om⟩ := off b al inside
    rw [htcbs] at o
    exact ⟨o.ksb tail.1, om⟩
  have e4 : (2 : Nat) ^ (4#u64 : U64).val = 16 := rfl
  rw [e4] at hnfi
  have alF : Aligned (Endp.regA c layout.reg.FAULT_IP) := by
    have va := Endp.regA_val R.taddr (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have := R.taddr.align
    unfold Aligned
    omega
  have wS : WritesIn bst s y _ := WritesIn.trans (writesIn_wr alF) wW
  have wr : WritesIn bst s y (fun b => b = Endp.regA c layout.reg.FAULT_IP ∨ b = stA c ∨
      RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA 2#u64) (tcbSrc cn cf)
        (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t 4#u64 (djA cn cf.d) 1 b ∨
      SchedResW (rcPre s c) b) := wS.mono (fun b hb => by
    rcases hb with e | ((e | e) | (e | e))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e)))
  refine ⟨_, y, a', step, esys, Rg, wr, pl, obj, none0, htcbs, rfl, capY, ?_, ?_, alt, outY, consY, tcbKeep, ⟨nfi', hnfi, srcY⟩, same, H', q, a1x, adx, rfl, hbr, hdec⟩ -- audit:anon-ok ∃/∧, no structure
  · rw [ehead]
    exact zeroY t alt (by unfold InObj; rw [bits]; omega)
  · refine zeroY _ (by unfold Aligned; rw [ets]; omega) (by unfold InObj; rw [bits, ets]; omega)

end

end Fl4ProofsA64.P3
