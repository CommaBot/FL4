import Fl4ProofsA64.P3.S1aActUtPreRet
import Fl4ProofsA64.P3.S1aActUtRtSys
import Fl4ProofsA64.P3.S1aActUtStep3

/-!
P3 (aarch64, W36, c3): **the shared assembly of a Retype of one window-less object** (`RtGeom`, `rt_foot_out`, `rt_step`).

* `rt_foot_out`: generalised from `tcb_foot_out` (`S1aMainTcbPost`) by dropping the new-object window (`¬ WKA nt`); the TCB version is to become an instance at wave close.
* `rt_step`: one `Send` of `Untyped_Retype` from a `RunCtx` state as an `S1aStepG.utRetype` step, calling only `rt_pre`, `rt_ret`, `rc_syscall_rt` and `utRetype_placeG`; the assembly follows `step3_leaf_g`.
Premises: hypotheses only (`RtGeom` is geometry of the entry state, as `TcbGeom`). No [S]/[J]/[W]/[V?]. Not covered: objects that need the kernel-window fact (`¬ WKA nt`), windows above one object. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The geometry of the entry state** (generalised from `TcbGeom`: the facts that do not mention the new object). -/
structure RtGeom (s : BS) (H : Heap) (c sc cn nx : U64) : Prop where
  tc : TcbAddr c
  cnFit : cn.val + 2 ^ 18 ≤ 2 ^ 64
  cnAl : cn.val % 8 = 0
  cnc : cn.val + 2 ^ 18 ≤ c.val ∨ c.val + 4096 ≤ cn.val
  cnsc : cn.val + 2 ^ 18 ≤ sc.val ∨ sc.val + 128 ≤ cn.val
  scFit : sc.val + 128 ≤ 2 ^ 64
  scAl : sc.val % 8 = 0
  cpu0 : bL.cpu s = 0#u64
  nc : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < c.val ∨ c.val + 4096 ≤ (bL.nodeAt s (bL.cpu s) o).val
  nsc : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < sc.val ∨ sc.val + 128 ≤ (bL.nodeAt s (bL.cpu s) o).val
  ncn : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < cn.val ∨ cn.val + 2 ^ 18 ≤ (bL.nodeAt s (bL.cpu s) o).val
  ninj : ∀ o o' : U64, o.val < 4288 → o'.val < 4288 → o ≠ o' → bL.nodeAt s (bL.cpu s) o ≠ bL.nodeAt s (bL.cpu s) o'
  tcbs : ∀ u : U64, H u = some .tcb → TcbAddr u
  tcbSc : ∀ u : U64, H u = some .tcb → u.val + 4096 ≤ sc.val ∨ sc.val + 128 ≤ u.val
  tcbN : ∀ u : U64, H u = some .tcb → ∀ o : U64, o.val < 4288 →
    (bL.nodeAt s (bL.cpu s) o).val < u.val ∨ u.val + 4096 ≤ (bL.nodeAt s (bL.cpu s) o).val
  nxOk : nx = 0#u64 ∨ (cn.val ≤ nx.val ∧ nx.val + 32 ≤ cn.val + 2 ^ 18) ∨
    ∃ (u : U64) (i : Nat), H u = some .tcb ∧ i < 7 ∧ nx.val = u.val + 32 * i

/-- **A window-less Retype's footprint avoids the words the run reads** (generalised from `tcb_foot_out`). -/
theorem rt_foot_out {s : BS} {H : Heap} {c sc cn t nx z nt : U64} {cf : Tcb3Cfg} (G : RtGeom s H c sc cn nx) (hwk : ¬ WKA nt) :
    ∀ b, RFw' bst H (bL.wr s (stA c) sched.TS_RESTART) (WKA nt) (tcbSrc cn cf) nx t z (djA cn cf.d) 1 b →
      ¬ RcFoot bst c s b ∧ b ≠ maxA sc ∧ b ≠ bL.nodeA s layout.node.CONSUMED := by
  intro b hR
  have hc := G.tc
  have hcf := hc.fits
  have hca' : c.val % 4096 = 0 := by simpa using hc.align
  have cnF := G.cnFit
  have scF := G.scFit
  have hk8 := cf.klt
  have hd8 := cf.dlt
  have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have vs : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    unfold tcbSrc; rw [waV (by rw [mk]; omega), mk]
  have vs8 : (wa (tcbSrc cn cf) 8#u64).val = cn.val + 32 * cf.k.val + 8 := by
    rw [waV (by rw [vs]; simp; omega), vs]; simp
  have vs24 : (wa (tcbSrc cn cf) 24#u64).val = cn.val + 32 * cf.k.val + 24 := by
    rw [waV (by rw [vs]; simp; omega), vs]; simp
  have e0 : wa cf.d ⟨BitVec.ofNat 64 0⟩ = cf.d := by
    apply UScalar.eq_of_val_eq
    rw [wa_valP]
    have : (⟨BitVec.ofNat 64 0⟩ : U64).val = 0 := rfl
    rw [this, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hd0 : djA cn cf.d 0 = slotIdx cn cf.d := by
    unfold djA; rw [e0]
  have vd : (slotIdx cn cf.d).val = cn.val + 32 * cf.d.val := by
    rw [slotIdx_valG (by omega)]
  have vd8 : (wa (slotIdx cn cf.d) 8#u64).val = cn.val + 32 * cf.d.val + 8 := by
    rw [waV (by rw [vd]; simp; omega), vd]; simp
  have vd16 : (wa (slotIdx cn cf.d) 16#u64).val = cn.val + 32 * cf.d.val + 16 := by
    rw [waV (by rw [vd]; simp; omega), vd]; simp
  have vd24 : (wa (slotIdx cn cf.d) 24#u64).val = cn.val + 32 * cf.d.val + 24 := by
    rw [waV (by rw [vd]; simp; omega), vd]; simp
  have vmax : (maxA sc).val = sc.val + 72 := by
    unfold maxA; rw [waV (by simp [layout.sc.REFILL_MAX]; omega)]; simp [layout.sc.REFILL_MAX]
  have cons_lt : (layout.node.CONSUMED).val < 4288 := by simp [layout.node.CONSUMED]
  have dbg_lt : (layout.node.DEBUG_TCBS).val < 4288 := by simp [layout.node.DEBUG_TCBS]
  have dbg_ne : layout.node.DEBUG_TCBS ≠ layout.node.CONSUMED := by simp [layout.node.DEBUG_TCBS, layout.node.CONSUMED]
  -- a word of a region: the three goals from "off `c`'s window, off every node word, off `sc`"
  have fin : ∀ b' : U64,
      (∀ K : Nat, (K = 0 ∨ K = 8 ∨ K = 64 ∨ K = 72 ∨ K = 3328 ∨ K = 3456 ∨ K = 3464 ∨ K = 3472 ∨ K = 3512 ∨ K = 3592) → b'.val ≠ c.val + K) →
      (∀ o : U64, o.val < 4288 → b' ≠ bL.nodeAt s (bL.cpu s) o) →
      b'.val ≠ sc.val + 72 → ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := by
    intro b' h1 h2 h3
    refine ⟨fun h => ?_, fun e => h3 (by rw [e, vmax]), fun e => h2 _ cons_lt e⟩
    rcases rcFoot_val' hc h with ⟨K, hK, hl⟩ | ⟨o, ho, -, hb⟩
    · exact h1 K hl hK
    · exact h2 o ho hb
  have cnReg : ∀ b' : U64, cn.val ≤ b'.val → b'.val < cn.val + 2 ^ 18 →
      ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := fun b' l1 l2 => by
    refine fin b' (fun K hl e => ?_) (fun o ho e => ?_) (fun e => ?_)
    · have := G.cnc; omega
    · have := G.ncn o ho; rw [← e] at this; omega
    · have := G.cnsc; omega
  have uReg : ∀ u b' : U64, H u = some .tcb → u.val ≤ b'.val → b'.val < u.val + 4096 →
      (∀ K : Nat, (K = 0 ∨ K = 8 ∨ K = 64 ∨ K = 72 ∨ K = 3328 ∨ K = 3456 ∨ K = 3464 ∨ K = 3472 ∨ K = 3512 ∨ K = 3592) → b'.val ≠ c.val + K) →
      ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := fun u b' hu l1 l2 hK => by
    refine fin b' hK (fun o ho e => ?_) (fun e => ?_)
    · have := G.tcbN u hu o ho; rw [← e] at this; omega
    · have := G.tcbSc u hu; omega
  rcases hR with h | h | h | ⟨hn0, h⟩ | ⟨i, hi, h⟩ | ⟨h1w, -, -⟩ | h | ⟨u, hu, h⟩
  · exact cnReg b (by rw [h, vs]; omega) (by rw [h, vs]; omega)
  · exact cnReg b (by rw [h, vs8]; omega) (by rw [h, vs8]; omega)
  · exact cnReg b (by rw [h, vs24]; omega) (by rw [h, vs24]; omega)
  · rcases G.nxOk with e | ⟨l1, l2⟩ | ⟨u, i, hu, hi, hv⟩
    · exact absurd e hn0
    · have v16 : (wa nx 16#u64).val = nx.val + 16 := waV (by simp; omega)
      exact cnReg b (by rw [h, v16]; omega) (by rw [h, v16]; omega)
    · have ua : u.val % 4096 = 0 := by simpa using (G.tcbs u hu).align
      have v16 : (wa nx 16#u64).val = nx.val + 16 := waV (by have := (G.tcbs u hu).fits; simp; omega)
      refine uReg u b hu (by rw [h, v16]; omega) (by rw [h, v16]; omega) (fun K hl e => ?_)
      rw [h, v16] at e
      omega
  · have i0 : i = 0 := by omega
    subst i0
    rw [hd0] at h
    rcases h with h | h | h | h
    · exact cnReg b (by rw [h, vd]; omega) (by rw [h, vd]; omega)
    · exact cnReg b (by rw [h, vd8]; omega) (by rw [h, vd8]; omega)
    · exact cnReg b (by rw [h, vd16]; omega) (by rw [h, vd16]; omega)
    · exact cnReg b (by rw [h, vd24]; omega) (by rw [h, vd24]; omega)
  · exact absurd h1w hwk
  · -- the debug node word
    have hnw : b = bL.nodeAt s (bL.cpu s) layout.node.DEBUG_TCBS := by
      rw [h]
      unfold nwA
      rw [nodeAt_of_ksb (LawfulStore.ksb_wr ..), G.cpu0]
    refine ⟨fun hF => ?_, fun e => ?_, fun e => ?_⟩
    · rcases rcFoot_val' hc hF with ⟨K, hK, hl⟩ | ⟨o, ho, hne, hb⟩
      · have := G.nc _ dbg_lt; rw [← hnw] at this; omega
      · exact G.ninj _ _ dbg_lt ho (fun e' => hne e'.symm) (hnw.symm.trans hb)
    · have := G.nsc _ dbg_lt; rw [← hnw] at this; rw [e, vmax] at this; omega
    · exact G.ninj _ _ dbg_lt cons_lt dbg_ne (hnw.symm.trans e)
  · have ua : u.val % 4096 = 0 := by simpa using (G.tcbs u hu).align
    have vdp : (dpA u).val = u.val + 3584 := by
      unfold dpA; rw [waV (by have := (G.tcbs u hu).fits; simp; omega)]; simp
    refine uReg u b hu (by rw [h, vdp]; omega) (by rw [h, vdp]; omega) (fun K hl e => ?_)
    rw [h, vdp] at e
    omega

/-- **One `Send` of `Untyped_Retype` of a window-less object, as a step of the run** (module docstring). -/
theorem rt_step {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a : WA} {c sc cn ib UT nfi t nt us sz hi amt : U64} {cf : Tcb3Cfg}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : RtMsg (rcPre s c) c cn ib UT nfi nt us cf) (G : RtTgt (rcPre s c) cn UT nfi t sz cf)
    (hnv : nt ≠ fl4_abi.consts.object.ArmVcpu) (hns : nt ≠ fl4_abi.consts.object.ArmStage2VSpace)
    (ers : untyped.retype_size nt us = ok (core.result.Result.Ok sz)) (hsz : sz.val < 64) (hwk : ¬ WKA nt)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    (KT : KTab AR1 Kt KLv) (hCur : CurScRun (rcPre s c) c sc)
    (Gm : RtGeom (rcPre s c) g.H c sc cn (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)))
    (hex : extra = rcExtra (tcbExt cn cf)) (hsl : slot = tcbSrc cn cf)
    (hfam : ∀ q : BS, RtFam bst q t nt us 1#u64 UT cf.sb) :
    ∃ (y q : BS) (a' : WA) (H' : Heap) (Ac1 Ub1 Ac' : Set U64) (lo hi' : Nat),
      let g' : S1aG BS := { g with
        H := H', OS := s1aRtSlots g.OS false nt us t 1#u64, Hr := HvRt bst (s1aRtSlots g.OS false nt us t 1#u64) q,
        U := rtUserSet g.U t nt us 1#u64 }
      S1aStepG bst AR1 Kt Re KLv n ia ie K extra slot g s g' y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      RunCtx bst g.H.tcbs c sc cn ib y ∧
      SysPlace bst H' g.Cs H'.frame H'.replies H'.ntfns g'.OS y extra slot ∧
      -- the write set of the whole entry
      WritesIn bst (rcPre s c) y (fun b => (b = stA c ∨ RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA nt)
        (tcbSrc cn cf) (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t sz (djA cn cf.d) 1 b) ∨
        (b = stA c ∨ SchedResW (rcPre s c) b)) ∧
      -- the decode's end `q`: the creation record, and the tail `q → y`
      S1aRtEnd bst g.H g.Cs g.OS g.Vc Ub1 g.U Ac1 (rcPre s c) ia ie (tcbSrc cn cf) UT cf.sb nfi false
        (rcExtra (tcbExt cn cf)) H' g.OS Ac' (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) q lo hi' t nt us cn cf.d 1#u64 ∧
      WritesIn bst q y (fun b => b = stA c ∨ SchedResW (rcPre s c) b) ∧
      (∃ nfi' : U64, nfi'.val = t.val + 2 ^ sz.val - UT.val ∧ capA bst q (tcbSrc cn cf) = .Untyped UT cf.sb nfi' false) ∧
      -- `q` is where the decode ends
      (∃ a1 ad : WA, syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
        untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
          (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad)) := by
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨a1, Ac, Ub1, hb, -, D2, hal, Pz2, -, -, -, hU, hC, hRV⟩ := rt_pre E R hcn M clk hhd ha hbud
  have hfoot := rt_foot_out (cf := cf) (t := t) (z := sz) Gm hwk
  obtain ⟨a1r, Ac1, H', q, ad, Ac', lo, hi', hbr, hdec, wr, stq, src, hE, hhook, hpre⟩ :=
    rt_ret E R hcn M G hnv hns ers hsz clk hhd ha hbud KT hex hsl (fun b h => (hfoot b h).1)
  have ea : a1r = a1 := by
    have := ok_inj_ff (hbr.symm.trans hb)
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  subst ea
  have E1 := hE Ub1 hal D2.ch.kc D2.ch.col
  obtain ⟨a1', q', ad', y, a', hb', dec', esys, tail, -, Rg, X, a2, hdisp, hfin, -⟩ :=
    rc_syscall_rt R hcn M hCur clk hhd ha hbud
      (Wq := fun b => RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA nt) (tcbSrc cn cf)
        (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t sz (djA cn cf.d) 1 b)
      (fun a1x hx => by
        have e1 := ok_inj_ff (hx.symm.trans hbr)
        simp only [Prod.mk.injEq] at e1
        obtain ⟨-, -, rfl⟩ := e1
        exact ⟨q, ad, hdec, wr, stq⟩)
      hfoot
  have e1 := ok_inj_ff (hb'.symm.trans hbr)
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl⟩ := e1
  have eq' := ok_inj_ff (dec'.symm.trans hdec)
  simp only [Prod.mk.injEq] at eq'
  obtain ⟨-, rfl, -⟩ := eq'
  subst hex hsl
  have step := S1aStepG.utRetype (g := g) (K := K) (n := n) (Re := Re) (KLv := KLv) (Kt := Kt) (ia := ia) (ie := ie) KT (Or.inl ⟨rfl, rfl⟩)
    (by rw [R.cur, R.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]) hpre (hhook (hfam q')) esys
  have pl := utRetype_placeG KT D2 hal Pz2 hU hC hRV (hhook (hfam q')) (cptr := cf.k) ⟨rfl, rfl⟩ rfl
    (by rw [R1.cur, tcb_reg_eqA, M.cptr]) hdisp hfin
  exact ⟨y, q', a', H', Ac1, Ub1, Ac', lo, hi', step, esys, Rg, pl, WritesIn.trans wr tail, E1, tail, src, _, _, hbr, hdec⟩ -- audit:anon-ok ∃/∧, no structure

end

end Fl4ProofsA64.P3
