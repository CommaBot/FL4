import Fl4ProofsA64.P3.S1aActUtPreA
import Fl4ProofsA64.P3.S1aActUtPreDecTcb
import Fl4ProofsA64.P3.S1aActUtPreFacts
import Fl4ProofsA64.P3.S1aActUtPreFactsNR
import Fl4ProofsA64.P3.S1aMainTcbPost
import Fl4ProofsA64.P3.S1aActUtEp3Lk
import Fl4ProofsA64.P3.UtRtDecSiteA
import Fl4ProofsA64.P1.S1aRtTopK
import Fl4ProofsA64.P1.S1aActUtEntD
import Fl4ProofsA64.P3.S1aActUtTcbDomNR

/-!
P3 (aarch64, Wave 36 slot 3, block A2 of slot 1's main-line step 3): **the Retype of one fixed-size object at the state after the entry prefix** (`untyped.retype.writesG`, `rt_ret`; the Thread instance `tcb_ret`).

* `tcb_sts`: at a `RunCtx` state of the chain, `set_thread_state` of the current thread to `Restart` is the write of its `STATE` word (the current SC is active and nonzero by the chain).
* `S1aRtEnd.ofArgs`: the creation record of a Retype without a reset **at the creation's own parameters** (`S1aRtEnd.ofExec` gives it at unknown ones): from `UtArgs` and the retype run, one heap `H'` and one record for every user-frame set the state's cap and arm columns hold of (the old slots are kept: `OS1 = OS`).
* `rt_ret` (any object type; the type facts and the family fact `RtFam` come from the instance; `hfoot`: the write set avoids the words `RunCtx` reads), and its Thread instance `tcb_ret`: from the entry state `S1aEntryState` and `RunCtx`, with the message, target and geometry facts: the budget answers, the decode returns `Ok` at `q`, the write set, `STATE = Restart` at `q`, the creation's facts, the hook of `utRetype.entD` and its entry prefix `S1aPre`.
Premises: hypotheses only (`TcbGeom` for `STATE = Restart` at `q`; the source Untyped's kernel window is `TcbTgt.win`). No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P3

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt U Ac0 : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The creation record at the creation's own parameters** (module docstring). -/
theorem S1aRtEnd.ofArgs (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv) {s s2 q : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac0 s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi false)) (pools : PoolNamed st OS s) (hal : ∀ b ∈ Ub, Aligned b)
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64} (hU : UtArgs st s extra slot p sb fi false false aligned nt us dest off win)
    {a a' : A} (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a')) :
    ∃ (H' : Heap) (Ac' : Set U64) (lo hi : Nat), ∀ Ub2 : Set U64, (∀ b ∈ Ub2, Aligned b) → S1aCapCol st H OS Ub2 s →
      S1aArmCol st H Cs OS Vc Ub2 s →
      S1aRtEnd st H Cs OS Vc Ub2 U Ac0 s ia ie slot p sb fi false extra H' OS Ac' s2 q lo hi aligned nt us dest off win := by
  have B := D0.ch.sys
  have R := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
  obtain ⟨-, -, -, -, -, -, -, H', hNew, hHH', hHn, hEx⟩ :
      UtAr H p sb fi false aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hUe := utEnd_noResetA (ar := ar) hA R B.ly e a hU hHH' hEx hHn
  have top := fun (Ub2 : Set U64) (al : ∀ b ∈ Ub2, Aligned b) (K2 : S1aCapCol st H OS Ub2 s)
      (C2 : S1aArmCol st H Cs OS Vc Ub2 s) =>
    untyped.retype.s1aTopRam D P B source e hU hA D0.ch.sym D0.ch.del.vr pools C2 K2 al D0.ch.vcc D0.ch.r2 D0.ch.sep KT a
      hNew hHH' hEx hHn hUe
  have h1 := top Ub hal D0.ch.kc D0.ch.col
  rw [run, WP.spec_ok] at h1
  obtain ⟨_, _, lo, hi, rt, arm, -⟩ := h1
  obtain ⟨Ac', blk⟩ := arm.2.2.1
  refine ⟨H', Ac', lo, hi, fun Ub2 al K2 C2 => ?_⟩
  have h2 := top Ub2 al K2 C2
  rw [run, WP.spec_ok] at h2
  obtain ⟨_, _, _, _, _, _, _, _, _, col2, kc2, -⟩ := h2
  exact
    { rt := rt
      sys := arm.1
      sym := arm.2.1
      blk := blk
      col := { col2 with vh := fun v hv => rt.creation.grow v _ (D0.ch.col.vh v hv) }
      kc := kc2 }

/-- **The write frame and the new free index of a one-object Retype out of a source with a CDT child** (generalised from `untyped.retype.factsNR`'s `WritesIn` and `nfi` conjuncts). -/
theorem untyped.retype.writesG (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb fi false false aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a')) :
    WritesIn st s2 q (RFw' st H s2 (WKA nt) slot (nxA st s2 slot) aligned (zA nt.val us) (djA dest off) win.val) ∧
    ∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
      capA st q slot = .Untyped p sb nfi false := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have C := CrtP.of0 R e args
  have pos : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R args).pa
  have h := untyped.retype.liveRF hA C pos a
  rw [run, WP.spec_ok] at h
  obtain ⟨-, -, -, -, hW, hN⟩ := h
  exact ⟨hW, hN⟩

end

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **`set_thread_state` of the current thread to `Restart` at a `RunCtx` state of the chain is one write** (module docstring). -/
theorem tcb_sts {H : Heap} {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
    {K : capability.Cap → Prop} {Ty : BS → Prop} {s : BS} {c sc cn ib : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : S1aChainD bst AR1 H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (R : RunCtx bst H.tcbs c sc cn ib s) (Pz : SysPlace bst H Cs H.frame H.replies H.ntfns OS s extra slot) :
    sched.set_thread_state bst s c sched.TS_RESTART = ok (bL.wr s (stA c) sched.TS_RESTART) := by
  have q0 := D.ch.blk.1.choose_spec.choose_spec
  have scEq : bL.mem s (scA (bL.curW s)) = bL.cscW s := by rw [R.cur, R.scw, R.csc]
  have hAc := (cur_ac D.ch.blk.2.1 q0.curT R.act (fun _ => scEq.symm)).2
  have F := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi D.ch.blk) hAc scEq (ut_io s _ _)
  have max0 := F.act
  have amax := F.q.2.2.2.2
  have inmax := F.q.2.1 _ amax F.q.2.2.2.1
  rw [R.csc] at max0 amax inmax
  have nmax : maxA sc ≠ stA c := fun e => by
    rw [stA_eq] at e
    exact out_ne_field (q0.omega _ inmax) R.inT R.taddr (by simp) (congrArg UScalar.val e.symm)
  -- the SC's words are in the kernel window, so its address is not `0`
  have sc0 : sc ≠ 0#u64 := fun e => by
    have h := (Pz.win.omega _ inmax).1
    have small : (maxA 0#u64).val < 128 := by
      unfold maxA
      rw [core.num.U64.wrapping_add_val_eq]
      simp [layout.sc.REFILL_MAX, U64.size_def, U64.numBits]
    rw [e, layout.PPTR_BASE.val_eq] at h
    omega
  obtain ⟨r1, e1, h1⟩ := spec_ex_rr (sts_cur (st := bst) (s := s) (c := c) (sc := sc) R.placed R.inT R.taddr R.cur R.act R.scw R.inq
    sc0 max0 nmax amax (Or.inr rfl))
  rw [e1, h1]

/-- **The root CNode of the invoked source slot is not at address `0`**: the slot is a kernel-window slot. -/
theorem src_cn_pos {H : Heap} {Cs OS : Set U64} {s : BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot cn : U64}
    {cf : Tcb3Cfg} (Pz : SysPlace bst H Cs H.frame H.replies H.ntfns OS s extra slot) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (hsl : slot = tcbSrc cn cf) : 0 < cn.val := by
  have w := (Pz.os.slot _ Pz.src).2 0#u64 (by simp) (by simp)
  have z : wa slot 0#u64 = slot := by
    apply UScalar.eq_of_val_eq
    have := slot.hBounds
    rw [core.num.U64.wrapping_add_val_eq]
    simp [U64.size_def, U64.numBits] at this ⊢
  rw [z] at w
  have top : layout.PPTR_TOP.val < 2 ^ 64 := by rw [layout.PPTR_TOP.val_eq]; norm_num
  have lo : layout.PPTR_BASE.val ≤ slot.val := by
    rcases w with ⟨u, hu, k, hk, e⟩ | ⟨hb, -⟩
    · have f := Pz.win.tcb u hu
      have ev : (wa u k).val = u.val + k.val := by
        rw [core.num.U64.wrapping_add_val_eq]
        simp [U64.size_def, U64.numBits]
        omega
      rw [e, ev]; omega
    · exact (Pz.win.omega _ hb).1
  have v : slot.val = cn.val + 32 * cf.k.val := by
    have k := cf.klt
    have m : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
      rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
    rw [hsl]
    show (wa cn (core.num.U64.wrapping_mul cf.k 32#u64)).val = _
    rw [core.num.U64.wrapping_add_val_eq, m]
    simp [U64.size_def, U64.numBits]; omega
  have k := cf.klt
  rw [layout.PPTR_BASE.val_eq] at lo
  omega

/-- **The Retype of one fixed-size object at the state after the prefix, for any type** (`tcb_ret` is its TCB instance). -/
theorem rt_ret {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a : WA} {c sc cn ib UT nfi t nt us sz hi amt : U64} {cf : Tcb3Cfg}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : RtMsg (rcPre s c) c cn ib UT nfi nt us cf) (G : RtTgt (rcPre s c) cn UT nfi t sz cf)
    (hnv : nt ≠ fl4_abi.consts.object.ArmVcpu) (hns : nt ≠ fl4_abi.consts.object.ArmStage2VSpace)
    (ers : untyped.retype_size nt us = ok (core.result.Result.Ok sz)) (hsz : sz.val < 64)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    (KT : KTab AR1 Kt KLv) (hex : extra = rcExtra (tcbExt cn cf))
    (hsl : slot = tcbSrc cn cf)
    (hfoot : ∀ b, RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA nt) (tcbSrc cn cf)
      (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t sz (djA cn cf.d) 1 b → ¬ RcFoot bst c (rcPre s c) b) :
    ∃ (a1 : WA) (Ac1 : Set U64) (H' : Heap) (q : BS) (ad : WA) (Ac' : Set U64) (lo hi' : Nat),
      syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
      untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
        (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
      WritesIn bst (rcPre s c) q (fun b => b = stA c ∨ RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA nt)
        (tcbSrc cn cf) (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t sz (djA cn cf.d) 1 b) ∧
      bL.mem q (stA c) = sched.TS_RESTART ∧
      (∃ nfi' : U64, nfi'.val = t.val + 2 ^ sz.val - UT.val ∧ capA bst q (tcbSrc cn cf) = .Untyped UT cf.sb nfi' false) ∧
      -- the creation record at the end state `q`, for every user set
      (∀ Ub2 : Set U64, (∀ b ∈ Ub2, Aligned b) → S1aCapCol bst g.H g.OS Ub2 (rcPre s c) →
        S1aArmCol bst g.H g.Cs g.OS g.Vc Ub2 (rcPre s c) →
        S1aRtEnd bst g.H g.Cs g.OS g.Vc Ub2 g.U Ac1 (rcPre s c) ia ie (tcbSrc cn cf) UT cf.sb nfi false
          (rcExtra (tcbExt cn cf)) H' g.OS Ac' (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) q lo hi' t nt us cn cf.d 1#u64) ∧
      -- the hook of `utRetype.entD`, given the family fact of the instance
      (RtFam bst q t nt us 1#u64 UT cf.sb →
        UtRetHook bst AR1 g.H g.Cs g.OS g.Vc g.Uq ia ie g.U extra slot true
          (fun s' c' => s' = rcPre s c ∧ c' = cf.k) (· = a1) H' g.OS q t nt us 1#u64) ∧
      -- the entry prefix, with the same arm
      S1aPre bst AR1 s a (fun s2 a2 => S1aCapArm bst (fun s' c' => s' = rcPre s c ∧ c' = cf.k) s2 a2 ∧ a2 = a1) := by
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨a1, Ac1, Ub1, hb, harm, D2, hal, Pz2, Dp, masks, pools, -, -, -⟩ := rt_pre E R hcn M clk hhd ha hbud
  have hcn0 : 0 < cn.val := src_cn_pos Pz2 hcn hsl
  obtain ⟨s2, q, a', hst, hrt, hdec, hargs⟩ :=
    untyped.decode.rtOk Wit2.ar1_total a1 R hcn hcn0 M G hnv hns ers hsz
  have es2 : s2 = bL.wr (rcPre s c) (stA c) sched.TS_RESTART := ok_inj_ff (hst.symm.trans (tcb_sts D2 R1 Pz2))
  have e : sched.set_thread_state bst (rcPre s c) (bL.curW (rcPre s c)) sched.TS_RESTART = ok s2 := by
    rw [R1.cur]; exact hst
  subst hex hsl
  subst es2
  have source : obj.Slot.cap bst (tcbSrc cn cf) (rcPre s c) = ok (.Untyped UT cf.sb nfi false) :=
    (capA_eq _ _).trans (congrArg ok M.capUT)
  obtain ⟨H', Ac', lo, hi', hE⟩ := S1aRtEnd.ofArgs Wit2.ar1_total KT D2 Dp Pz2 source pools hal e hargs hrt
  obtain ⟨wr, nfi', hnfi, capS⟩ := untyped.retype.writesG Wit2.ar1_total Dp Pz2 D2.ch.sys source e hargs hrt
  have one : (1#u64 : U64).val = 1 := rfl
  have hz : zA nt.val us = sz := ((untyped.retype_size.okA ers).2.2).symm
  rw [hz, one] at wr
  have hstA : Aligned (stA c) := by rw [stA_eq]; exact field_aligned R1.taddr (by simp) (by simp)
  have wrAll : WritesIn bst (rcPre s c) q (fun b => b = stA c ∨ RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART)
      (WKA nt) (tcbSrc cn cf) (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t sz (djA cn cf.d) 1 b) :=
    WritesIn.trans (writesIn_wr hstA) wr
  have stq : bL.mem q (stA c) = sched.TS_RESTART := by
    rw [wr.mem_eq hstA (fun h => hfoot _ h (by unfold RcFoot; simp))]
    exact bL.mem_wr_same hstA
  refine ⟨a1, Ac1, H', q, a', Ac', lo, hi', hb, hdec, wrAll, stq, ⟨nfi', ?_, capS⟩, fun Ub2 al K2 C2 => hE Ub2 al K2 C2, fun fam => ?_, harm⟩
  · rw [hnfi, hz, one]; omega
  rintro s' a2 cptr ⟨rfl, rfl⟩ rfl
  obtain ⟨-, e_slot, e_cap, e_info, e_buf, e_ex⟩ := rt_lookups R1 M hcn
  have hlbl : fl4_abi.label.UntypedRetype = 1#u64 := by simp [fl4_abi.label.UntypedRetype]
  have elen : (if (6#u64 : U64) > msg.N_MSG_REGISTERS then
      if ib = 0#u64 then ok msg.N_MSG_REGISTERS else ok 6#u64 else ok 6#u64) = ok 6#u64 := by
    have long : (6#u64 : U64) > msg.N_MSG_REGISTERS := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp [msg.N_MSG_REGISTERS]
    rw [ite_eq_left long, ite_eq_right M.ibne]
  refine ⟨{ slot := tcbSrc cn cf, bits_left := 0#u64 }, UT, cf.sb, nfi,
    { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 }, ib, 6#u64, cn, cf.d, a', lo, hi',
    Ac1, Ac', _, rfl, by rw [R1.cur]; exact e_slot, source, by rw [R1.cur]; exact e_info, by rw [R1.cur]; exact e_buf,
    by rw [R1.cur]; exact e_ex, elen, Dp, masks, fun h => absurd h (G.child ()), ?_,
    fun Ub2 al2 K2 C2 _ => hE Ub2 al2 K2 C2, fam⟩
  rw [syscall.decode_invocation.untyped_eq, ← hlbl]
  exact hdec

/-- **A2: the Retype of a Thread at the state after the prefix** (module docstring). -/
theorem tcb_ret {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a : WA} {c sc cn ib UT nfi t hi amt : U64} {cf : Tcb3Cfg}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : TcbMsg (rcPre s c) c cn ib UT nfi cf) (G : TcbTgt (rcPre s c) cn UT nfi t cf)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    (KT : KTab AR1 Kt KLv) (hex : extra = rcExtra (tcbExt cn cf))
    (hsl : slot = tcbSrc cn cf)
    (Gm : TcbGeom (rcPre s c) g.H c sc cn t (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)))
    (hks0 : bL.mem (rcPre s c) (wa (bL.ksb (rcPre s c)) 8#u64) = 0#u64) :
    ∃ (a1 : WA) (H' : Heap) (q : BS) (ad : WA),
      syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
      untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
        (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
      WritesIn bst (rcPre s c) q (fun b => b = stA c ∨ RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA 1#u64)
        (tcbSrc cn cf) (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t 12#u64 (djA cn cf.d) 1 b) ∧
      bL.mem q (stA c) = sched.TS_RESTART ∧
      -- the creation's facts at the end state `q`
      H' t = some .tcb ∧ g.H t = none ∧ (∀ x, x ≠ t → H' x = g.H x) ∧ H'.tcbs = insert t g.H.tcbs ∧
      capA bst q (tcbDst cn cf) = .Thread t ∧ tcbDst cn cf ∈ s1aRtSlots g.OS false 1#u64 0#u64 t 1#u64 ∧
      WinT bst q t 12#u64 1 ∧ TcbInit0 bst q t ∧
      capA bst q (tcbSrc cn cf) = .Untyped UT cf.sb (core.num.U64.wrapping_sub (wa t 4096#u64) UT) false ∧
      -- the new TCB's `DOMAIN` word and the `CUR_DOMAIN` word at `q` (`untyped.retype.domNR`), and the old CDT successor is a slot of `OS`
      bL.mem q (wa t 3432#u64) = 0#u64 ∧ bL.mem q (wa (bL.ksb (rcPre s c)) 8#u64) = 0#u64 ∧
      (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf) ≠ 0#u64 →
        nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf) ∈ g.OS) ∧
      -- the hook of `utRetype.entD` (arm: the prefix's result state, cptr `cf.k`; arch: `a1`)
      UtRetHook bst AR1 g.H g.Cs g.OS g.Vc g.Uq ia ie g.U extra slot true
        (fun s' c' => s' = rcPre s c ∧ c' = cf.k) (· = a1) H' g.OS q t 1#u64 0#u64 1#u64 ∧
      -- the entry prefix, with the same arm
      S1aPre bst AR1 s a (fun s2 a2 => S1aCapArm bst (fun s' c' => s' = rcPre s c ∧ c' = cf.k) s2 a2 ∧ a2 = a1) := by
  obtain ⟨a1, Ac1, H', q, a', Ac', lo, hi', hb, hdec, wrAll, stq, ⟨nfi', hnfi, capS⟩, hE, hook, harm⟩ :=
    rt_ret (nt := 1#u64) (us := 0#u64) (sz := 12#u64) E R hcn M G (by simp [fl4_abi.consts.object.ArmVcpu])
      (by simp [fl4_abi.consts.object.ArmStage2VSpace]) untyped.retype_size.tcb (by simp) clk hhd ha hbud KT hex hsl
      (fun b h => (tcb_foot_out Gm _ h).1)
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨_, Ac2, Ub1, -, -, D2, hal, Pz2, Dp, -, pools, -, -, -⟩ := tcb_pre E R hcn M clk hhd ha hbud
  -- the retype run behind `hdec`: `untyped.decode.tcbOk` ends in the same state (`decode` is a function)
  obtain ⟨s2, q', a'', hst, hrt, hdec', hargs⟩ :=
    untyped.decode.tcbOk Wit2.ar1_total a1 R hcn (src_cn_pos Pz2 hcn hsl) M G
  have same := ok_inj_ff (hdec'.symm.trans hdec)
  simp only [Prod.mk.injEq, true_and] at same
  rw [same.1, same.2] at hrt
  have es2 : s2 = bL.wr (rcPre s c) (stA c) sched.TS_RESTART := ok_inj_ff (hst.symm.trans (tcb_sts D2 R1 Pz2))
  have e : sched.set_thread_state bst (rcPre s c) (bL.curW (rcPre s c)) sched.TS_RESTART = ok s2 := by
    rw [R1.cur]; exact hst
  subst hex hsl
  have source : obj.Slot.cap bst (tcbSrc cn cf) (rcPre s c) = ok (.Untyped UT cf.sb nfi false) :=
    (capA_eq _ _).trans (congrArg ok M.capUT)
  have E1 := hE Ub1 hal D2.ch.kc D2.ch.col
  have one : (1#u64 : U64).val = 1 := rfl
  obtain ⟨win, zero, -⟩ := untyped.retype.factsNR Wit2.ar1_total Dp Pz2 D2.ch.sys source e hargs hrt one one
  obtain ⟨cdst, mdst, ht, hn, hother, htcbs, taddr, hlo, -⟩ := S1aRtEnd.tcbFacts E1 one one G.child
  have edst : djA cn cf.d 0 = tcbDst cn cf := by
    have z : wa cf.d (⟨BitVec.ofNat 64 0⟩ : U64) = cf.d := by
      apply UScalar.eq_of_val_eq
      have h := cf.dlt
      have v0 : (⟨BitVec.ofNat 64 0⟩ : U64).val = 0 := rfl
      rw [core.num.U64.wrapping_add_val_eq, v0]
      simp [U64.size_def, U64.numBits]
    unfold djA
    rw [z]
    rfl
  rw [edst] at cdst mdst
  have hstA : Aligned (stA c) := by rw [stA_eq]; exact field_aligned R1.taddr (by simp) (by simp)
  have capSrc : capA bst q (tcbSrc cn cf) = .Untyped UT cf.sb (core.num.U64.wrapping_sub (wa t 4096#u64) UT) false := by
    have ev : nfi' = core.num.U64.wrapping_sub (wa t 4096#u64) UT := by
      apply UScalar.eq_of_val_eq
      have e12 : 2 ^ (12#u64 : U64).val = 4096 := rfl
      rw [hnfi, e12]
      -- the object ends below `2^64`: it lies in the source Untyped, which lies in the kernel window
      have fit64 : t.val + 4096 < 2 ^ 64 := by
        have h1 : t.val + 4096 ≤ UT.val + 2 ^ cf.sb.val := G.fits
        have h2 := G.win.2
        rw [layout.PPTR_BASE.val_eq] at h2
        omega
      have l := hlo
      have e4 : (4096#u64 : U64).val = 4096 := rfl
      have ew : (wa t 4096#u64).val = t.val + 4096 := by
        rw [core.num.U64.wrapping_add_val_eq, e4]
        simp [U64.size_def, U64.numBits]
        omega
      rw [core.num.U64.wrapping_sub_val_eq, ew]
      simp [U64.size_def, U64.numBits]
      omega
    rw [← ev]; exact capS
  have fam : RtFam bst q t 1#u64 0#u64 1#u64 UT cf.sb := by
    refine RtTCB.fam ⟨one, G.win, fun j hj => ?_⟩
    have j0 : j = 0 := by rw [one] at hj; omega
    have b0 : bjA t (zA (1#u64 : U64).val 0#u64) j = t :=
      UScalar.eq_of_val_eq ((bjA_val (by rw [j0]; simp; exact t.hBounds)).trans (by rw [j0]; simp))
    rw [b0]
    exact ⟨zero 3664#u64 (Or.inl rfl), zero 3672#u64 (Or.inr (Or.inl rfl))⟩
  have hksO : HeapKsOff g.H (bL.ksb (rcPre s c)) := D2.ch.hks
  have hcH : g.H c = some .tcb := R1.inT
  have hbase : bL.nodeBase (rcPre s c) 0#u64 = (bL.ksb (rcPre s c)).val + 223488 := by
    unfold LawfulStore.nodeBase
    simp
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
  have hne : wa (bL.ksb (rcPre s c)) 8#u64 ≠ stA c := fun h => by
    have h1 := congrArg UScalar.val h
    have h2 := vStA R1.taddr
    have h3 := hksO.1 c .tcb hcH (fun z h => by cases h)
    simp only [HKind.bits] at h3
    rw [v8, h2] at h1
    omega
  have hks0' : bL.mem s2 (wa (bL.ksb s2) 8#u64) = 0#u64 := by
    rw [es2, LawfulStore.ksb_wr, mem_wr_ne' hstA al8 hne.symm]
    exact hks0
  obtain ⟨domT, domK, nxOS⟩ := untyped.retype.domNR Wit2.ar1_total Dp Pz2 D2.ch.sys source e hargs hrt one one hksO hks0'
  rw [es2] at domK nxOS
  rw [LawfulStore.ksb_wr] at domK
  exact ⟨a1, H', q, a', hb, hdec, wrAll, stq, ht, hn, hother, htcbs, cdst, mdst, win, zero, capSrc, domT, domK, nxOS,
    hook fam, harm⟩

end

end Fl4ProofsA64.P3
