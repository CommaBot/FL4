import Fl4ProofsA64.P3.S1aActUtPreRet
import Fl4ProofsA64.P3.S1aActUtPlaceG
import Fl4ProofsA64.P3.S1aActUtKeep
import Fl4ProofsA64.P3.S1aMainTcbSys
import Fl4ProofsA64.P3.S1aMainTcbPost
import Fl4ProofsA64.P3.S1aMainQ

/-!
P3 (aarch64, Wave 36 slot 1): **main-line step 3, the Retype of a Thread: the leaf `Step3Stmt` proved** (`step3_leaf`).

The assembly of the pieces: `tcb_pre`/`tcb_ret` (A, with the `DOMAIN`/`CUR_DOMAIN` facts of `untyped.retype.domNR`), `rc_syscall_tcb` (B: the whole `syscall`, `RunCtx` at `y`, the dispatch and `finish` halves), `tcb_foot_out`/`tcb_post_y` (C), `utRetype_placeG` (`SysPlace` over `g'`),
`step3_keep_W3`, and `S1aStepG.utRetype`. New here: `NodePlaced.insertT` (the core node stays placed when a TCB disjoint from its words joins the set).
Premises: hypotheses of `Step3Stmt` only. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **A TCB disjoint from the core node's words joins the placed set** (module docstring). -/
theorem NodePlaced.insertT {T : Set U64} {s : BS} {cpu t : U64} (h : NodePlaced bst T s cpu)
    (ht : ∀ o : U64, o.val < 4288 → (bL.nodeAt s cpu o).val < t.val ∨ t.val + 4096 ≤ (bL.nodeAt s cpu o).val) :
    NodePlaced bst (insert t T) s cpu := by
  refine ⟨h.align, h.fits, ?_⟩
  intro u hu
  rcases hu with rfl | hu
  · have f := h.fits
    have h0 := ht 0#u64 (by simp)
    rw [nodeAt_val h (by simp)] at h0
    have z0 : (0#u64 : U64).val = 0 := by first | rfl | decide | simp
    rw [z0] at h0
    by_cases hb : bL.nodeBase s cpu + 4288 ≤ u.val
    · exact Or.inr hb
    · left
      rcases h0 with h0 | h0
      · exfalso
        have d : (⟨BitVec.ofNat 64 (u.val - bL.nodeBase s cpu)⟩ : U64).val = u.val - bL.nodeBase s cpu := by
          show (BitVec.ofNat 64 (u.val - bL.nodeBase s cpu)).toNat = _
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have h1 := ht ⟨BitVec.ofNat 64 (u.val - bL.nodeBase s cpu)⟩ (by rw [d]; omega)
        rw [nodeAt_val h (by rw [d]; omega), d] at h1
        omega
      · omega
  · exact h.disj u hu

/-- **The quantities after step 3** (module docstring): the heap `H'` of the creation, the slot set `s1aRtSlots g.OS false 1 0 t 1` (no existential), `HvRt` at the retype's end state `q`, and the grown user-frame set. -/
def tcbG (g : S1aG BS) (H' : Heap) (q : BS) (t : U64) : S1aG BS :=
  { g with
    H := H', OS := s1aRtSlots g.OS false 1#u64 0#u64 t 1#u64,
    Hr := HvRt bst (s1aRtSlots g.OS false 1#u64 0#u64 t 1#u64) q, U := rtUserSet g.U t 1#u64 0#u64 1#u64 }

/-- **`Step3Post` with the explicit form of `g'`**: `q` is the end state of the retype's `untyped.decode` after `budget_ok` (arch `a1`), `H'` the creation's heap (`Post3.heap`). -/
def Step3PostG (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) (g g' : S1aG BS)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot c sc cn ib UT nfi t : U64) (cf : Tcb3Cfg) (s y : BS) (a a' : WA)
    (q : BS) (H' : Heap) (a1 ad : WA) : Prop :=
  Step3Post Kt Re KLv n ia ie K g g' extra slot c sc cn ib UT nfi t cf s y a a' ∧
  syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
  untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
    (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
  g' = tcbG g H' q t

/-- **`Step3Stmt` with the explicit form of `g'`** (`Step3PostG`). -/
def Step3StmtG (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) : Prop :=
  ∀ {cf : Tcb3Cfg} {g : S1aG BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {T : Set U64}
    {c sc cn ib UT nfi t hi amt : U64} {s : BS} {a : WA},
    S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s →
    RunCtx bst T c sc cn ib s → T = g.H.tcbs → cn.val + 32 * 8192 ≤ 2 ^ 64 →
    TcbMsg (rcPre s c) c cn ib UT nfi cf → TcbTgt (rcPre s c) cn UT nfi t cf →
    ClockStill (st := bst) AR1 a (rcPre s c) → bL.rhead (rcPre s c) sc = hi →
    bL.mem (rcPre s c) (raA sc hi) = amt →
    BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val) →
    KTab AR1 Kt KLv → CurScRun (rcPre s c) c sc →
    TcbGeom (rcPre s c) g.H c sc cn t (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) →
    extra = rcExtra (tcbExt cn cf) → slot = tcbSrc cn cf →
    bL.mem (rcPre s c) (wa (bL.ksb (rcPre s c)) 8#u64) = 0#u64 →
    ∃ (g' : S1aG BS) (y : BS) (a' : WA) (q : BS) (H' : Heap) (a1 ad : WA),
      Step3PostG Kt Re KLv n ia ie K g g' extra slot c sc cn ib UT nfi t cf s y a a' q H' a1 ad

/-- **Main-line step 3, the Retype of a Thread, with `g' = tcbG g H' q t`** (module docstring). -/
theorem step3_leaf_g (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) :
    Step3StmtG Kt Re KLv n ia ie K := by
  unfold Step3StmtG
  intro cf g extra slot T c sc cn ib UT nfi t hi amt s a E R hT hcn M G clk hhd ha hbud KT hCur Gm hex hsl hks0
  subst hT
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨a1, Ac1, Ub1, hb, -, D2, hal, Pz2, Dp, masks, pools, hU, hC, hRV⟩ :=
    tcb_pre E R hcn M clk hhd ha hbud
  obtain ⟨a1r, H', q, ad, hbr, hdec, wr, stq, ht, hn, hother, htcbs, cdst, mdst, win, zero, capSrc, domT, domK, nxOS,
    hook, hpre⟩ := tcb_ret E R hcn M G clk hhd ha hbud KT hex hsl Gm hks0
  have ea : a1r = a1 := by
    have := ok_inj_ff (hbr.symm.trans hb)
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  subst ea
  have hOut := tcb_foot_out (cf := cf) Gm
  obtain ⟨a1', q', ad', y, a', hb', dec', esys, tail, hrun, Rg, X, a2, hdisp, hfin, -⟩ :=
    rc_syscall_tcb R hcn M G hCur clk hhd ha hbud
      (Wq := fun b => RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA 1#u64) (tcbSrc cn cf)
        (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t 12#u64 (djA cn cf.d) 1 b)
      (fun a1x hx => by
        have e1 := ok_inj_ff (hx.symm.trans hbr)
        simp only [Prod.mk.injEq] at e1
        obtain ⟨-, -, rfl⟩ := e1
        exact ⟨q, ad, hdec, wr, stq⟩)
      hOut
  have e1 := ok_inj_ff (hb'.symm.trans hbr)
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl⟩ := e1
  have eq' := ok_inj_ff (dec'.symm.trans hdec)
  simp only [Prod.mk.injEq] at eq'
  obtain ⟨-, rfl, -⟩ := eq'
  subst hex hsl
  have wW : WritesIn bst (rcPre s c) y (W3 s c cn t cf g.H) := by
    refine (WritesIn.trans wr tail).mono (fun b hb => ?_)
    rcases hb with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have step := S1aStepG.utRetype (g := g) (K := K) (n := n) (Re := Re) (KLv := KLv) (Kt := Kt) (ia := ia) (ie := ie) KT (Or.inl ⟨rfl, rfl⟩)
    (by rw [R.cur, R.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]) hpre hook esys
  -- the geometry of the node
  have hbase : bL.nodeBase (rcPre s c) 0#u64 = (bL.ksb (rcPre s c)).val + 223488 := by
    unfold LawfulStore.nodeBase
    simp
  have nodeV : ∀ o : U64, o.val < 4288 →
      (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o).val = (bL.ksb (rcPre s c)).val + 223488 + o.val := by
    intro o ho
    rw [nodeAt_val R1.placed ho, Gm.cpu0, hbase]
  -- the tail writes only `stA c` and node words
  have hSR : ∀ b, SchedResW (rcPre s c) b → ∃ o : U64, o.val < 4288 ∧ b = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o := by
    intro b h
    rcases h with h | h | h | h | h <;>
      exact ⟨_, by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
        layout.node.IPI_PENDING_HI], h⟩
  have cT := Gm.tc
  have vc := vStA R1.taddr
  -- the new thread's `DOMAIN` word and the `CUR_DOMAIN` word survive the tail
  have hkey : bL.ksb y = bL.ksb (rcPre s c) := (wW.1)
  have kb8 : (bL.ksb (rcPre s c)).val % 8 = 0 := by
    have h := R1.placed.align
    rw [Gm.cpu0, hbase] at h
    omega
  have kbf : (bL.ksb (rcPre s c)).val + 223488 + 4288 ≤ 2 ^ 64 := by
    have h := R1.placed.fits
    rw [Gm.cpu0, hbase] at h
    exact h
  have v8 : (wa (bL.ksb (rcPre s c)) 8#u64).val = (bL.ksb (rcPre s c)).val + 8 := by
    rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have al8 : Aligned (wa (bL.ksb (rcPre s c)) 8#u64) := by unfold Aligned; rw [v8]; omega
  have hksO : HeapKsOff g.H (bL.ksb (rcPre s c)) := D2.ch.hks
  have hcH : g.H c = some .tcb := R1.inT
  have h3 := hksO.1 c .tcb hcH (fun z h => by cases h)
  simp only [HKind.bits] at h3
  have keepK : bL.mem y (wa (bL.ksb (rcPre s c)) 8#u64) = bL.mem q' (wa (bL.ksb (rcPre s c)) 8#u64) := by
    refine tail.2.2 _ al8 (fun h => ?_)
    rcases h with h | h
    · have h1 := congrArg UScalar.val h
      rw [v8, vc] at h1
      omega
    · obtain ⟨o, ho, e⟩ := hSR _ h
      have h1 := congrArg UScalar.val e
      rw [v8, nodeV o ho] at h1
      omega
  have t4 : t.val % 4096 = 0 := by simpa using Gm.tt.align
  have tf := Gm.tt.fits
  have v3432 : (wa t 3432#u64).val = t.val + 3432 := tcb_wadd_val Gm.tt (by decide)
  have al3 : Aligned (wa t 3432#u64) := by unfold Aligned; rw [v3432]; omega
  have keepT : bL.mem y (wa t 3432#u64) = bL.mem q' (wa t 3432#u64) := by
    refine tail.2.2 _ al3 (fun h => ?_)
    have hct := Gm.tct
    rcases h with h | h
    · have h1 := congrArg UScalar.val h
      rw [v3432, vc] at h1
      omega
    · obtain ⟨o, ho, e⟩ := hSR _ h
      have h1 := congrArg UScalar.val e
      rw [v3432] at h1
      have := Gm.nt o ho
      omega
  obtain ⟨winY, zeroY, srcY, capY⟩ := tcb_post_y (nfi := nfi) Gm win zero capSrc cdst tail
  have kp := step3_keep_W3 wW
  -- the nodes stay placed
  have np : NodePlaced bst (insert t g.H.tcbs) y (bL.cpu y) := by
    have h0 := Rg.placed
    refine NodePlaced.insertT h0 (fun o ho => ?_)
    have e1 : bL.nodeAt y (bL.cpu y) o = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o := by
      rw [wW.2.1, nodeAt_of_ksb hkey]
    rw [e1]
    exact Gm.nt o ho
  have Rg' : RunCtx bst g.H.tcbs c sc cn ib y := Rg
  have RG : RunCtx bst (insert t g.H.tcbs) c sc cn ib y :=
    Rg'.grow (Set.subset_insert _ _) np
  have hsub : (insert t g.H.tcbs) = H'.tcbs := htcbs.symm
  refine ⟨_, y, a', q', H', _, _, ⟨step, esys, wW, ?_, ?_⟩, hb, hdec, rfl⟩ -- audit:anon-ok ∃/∧, no structure
  · show RunCtx bst H'.tcbs c sc cn ib y
    rw [← hsub]; exact RG
  · have pl := utRetype_placeG KT D2 hal Pz2 hU hC hRV hook (cptr := cf.k) ⟨rfl, rfl⟩ rfl
      (by rw [R1.cur, tcb_reg_eqA, M.cptr]) hdisp hfin
    exact
      { cap := capY
        heap := ⟨ht, htcbs, hother⟩
        os := mdst
        addr := ⟨Gm.tt, G.lo, G.fits⟩
        win := winY
        zero := zeroY
        dom := by
          rw [keepT, domT, hkey, keepK, domK]
        src := srcY
        place := pl
        keep := kp
        nxOS := nxOS }

/-- **Main-line step 3, the Retype of a Thread** (module docstring): `step3_leaf_g` without the explicit form of `g'`. -/
theorem step3_leaf (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) :
    Step3Stmt Kt Re KLv n ia ie K := by
  unfold Step3Stmt
  intro cf g extra slot T c sc cn ib UT nfi t hi amt s a E R hT hcn M G clk hhd ha hbud KT hCur Gm hex hsl hks0
  obtain ⟨g', y, a', -, -, -, -, h, -⟩ :=
    step3_leaf_g Kt Re KLv n ia ie K E R hT hcn M G clk hhd ha hbud KT hCur Gm hex hsl hks0
  exact ⟨g', y, a', h⟩

end

end Fl4ProofsA64.P3
