import Fl4ProofsA64.P3.S1aActUtRtDec
import Fl4ProofsA64.P3.S1aActUtPreRet

/-!
P3 (aarch64, W36, c3): **the Retype of one fixed-size object at the state after the entry prefix, for any object type** (`rt_pre`, `untyped.retype.writesG`, `rt_ret`).

Generalised from `tcb_pre` (`S1aActUtPreA`), `untyped.retype.factsNR` (`S1aActUtPreFactsNR`) and `tcb_ret` (`S1aActUtPreRet`); the TCB versions are to become instances of these at wave close (dedup item).
`tcb_sts` and `S1aRtEnd.ofArgs` are already type-agnostic and are used as they are.
* `rt_pre`: the entry facts at `rcPre s c` (as `tcb_pre`, with `RtMsg`).
* `untyped.retype.writesG`: the word-level write frame `RFw'` of the retype (with the window flag `WKA nt`) and the new free index (`liveRF`'s conclusions).
* `rt_ret`: the budget answers, the decode returns `Ok` at `q`, the write set, `STATE = Restart` at `q`, the source cap's new free index, the creation record `S1aRtEnd` for every user set, the hook of `utRetype.entD` (given the family fact `RtFam`), and the entry prefix.
Type facts are not in the conclusion: the object's heap kind, its new cap, its words (`S1aRtEnd.tcbFacts` / `freshEp`), the TCB's `DOMAIN` word (`domNR`) and the family fact `RtFam` come from the instance.
Premises: hypotheses only; `hfoot` (the retype's write set avoids the words `RunCtx` reads: a geometry fact of the instance, `tcb_foot_out` for a TCB). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P3

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {H : Heap}
  {OS Cs Rp Nt : Set U64} {ia ie : Nat}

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

end

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The entry facts at `rcPre s c`, for any type** (generalised from `tcb_pre`, `S1aActUtPreA`; the TCB version is to become this lemma's instance). -/
theorem rt_pre {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a : WA} {c sc cn ib UT nfi nt us hi amt : U64} {cf : Tcb3Cfg}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : RtMsg (rcPre s c) c cn ib UT nfi nt us cf) (clk : ClockStill (st := bst) AR1 a (rcPre s c))
    (hhd : bL.rhead (rcPre s c) sc = hi) (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val)) :
    ∃ (a1 : WA) (Ac1 Ub1 : Set U64),
      syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
      S1aPre bst AR1 s a (fun s2 a2 => S1aCapArm bst (fun s' cptr => s' = rcPre s c ∧ cptr = cf.k) s2 a2 ∧ a2 = a1) ∧
      S1aChainD bst AR1 g.H g.Cs g.OS g.Vc g.Uq Ub1 g.Pt g.Pp g.Tb g.Hr g.Te Kt g.Lv Re g.bits KLv n ia ie Ac1 K g.Ty (rcPre s c) ∧
      (∀ b ∈ Ub1, Aligned b) ∧
      SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS (rcPre s c) extra slot ∧
      DecPre bst g.H.tcbs g.Cs g.H.omega g.H g.H.frame g.H.replies g.H.scs g.H.ntfns g.H.scBits g.U Ac1 (rcPre s c)
        (.Untyped UT cf.sb nfi false) (rcExtra (tcbExt cn cf)) ∧
      A64FrameMasks bst (rcPre s c) ∧ PoolNamed bst g.OS (rcPre s c) ∧ UserOK bst g.H.tcbs g.Cs g.H.omega g.H g.U (rcPre s c) ∧
      CurRun bst (rcPre s c) ∧ RunVcpuInv bst g.H.tcbs (rcPre s c) := by
  obtain ⟨⟨Ac, Ub, D0⟩, Pz, hU, hC, ni, rv⟩ := E
  have D : S1aChainD bst AR1 g.H g.Cs g.OS g.Vc g.Uq {b | b ∈ Ub ∧ Aligned b} g.Pt g.Pp g.Tb g.Hr g.Te Kt g.Lv Re g.bits KLv n ia ie
      Ac K g.Ty s := D0.subUb fun _ h => h.1
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨a1, hnow⟩ := clk
  obtain ⟨mb, hmb, -⟩ := spec_ex_rr (Fl4ProofsA64.P0.sporadic.min_budget.p0 AR1 a1 Wit2.ar1_total)
  have hw := hbud a1 hnow mb hmb
  have hb : syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) :=
    budget_ok_true_of_words R1.placed hnow rfl R1.csc hhd ha hmb hw.1 hw.2
  have ec : bL.cpu (rcPre s c) = bL.cpu s := LawfulStore.cpu_wr _ _ _
  have ek : bL.ksb (rcPre s c) = bL.ksb s := LawfulStore.ksb_wr _ _ _
  have en : ∀ o, bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o = bL.nodeAt s (bL.cpu s) o := fun o => by
    rw [ec, nodeAt_of_ksb ek]
  have pre : ∀ Q : BS → WA → Prop, Q (rcPre s c) a1 → S1aPre bst AR1 s a Q := fun Q hQ =>
    rc_prefix (n := bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CUR_TIME)) (h := hi) (amt := amt) (mb := mb) R hnow
      (by rw [← en]; rfl) hhd ha hmb (by rw [← en]; exact hw.1) (by rw [← en]; exact hw.2) Q hQ
  have arm : S1aPre bst AR1 s a (fun s2 a2 => S1aCapArm bst (fun s' cptr => s' = rcPre s c ∧ cptr = cf.k) s2 a2 ∧ a2 = a1) :=
    pre _ ⟨fun cptr h => by
      rw [R1.cur, tcb_reg_eqA, M.cptr] at h
      exact ⟨rfl, (ok_inj_ff h).symm⟩, rfl⟩
  have h2 := syscall.prefix.addRv Wit2.ar1_total a D Pz hU rv
    (Q := fun s2 a2 => s2 = rcPre s c ∧ a2 = a1)
    (Q' := fun s2 a2 => RunVcpuInv bst g.H.tcbs s2 ∧ s2 = rcPre s c ∧ a2 = a1)
    (fun _ _ _ _ _ rv2 hq => ⟨rv2, hq⟩) (pre _ ⟨rfl, rfl⟩)
  have h3 := syscall.prefix.addKeep Wit2.ar1_total a D Pz hU
    (Q' := fun s2 _ => (∃ Ub', Ub' ⊆ {b | b ∈ Ub ∧ Aligned b} ∧
        S1aChainD bst AR1 g.H g.Cs g.OS g.Vc g.Uq Ub' g.Pt g.Pp g.Tb g.Hr g.Te Kt g.Lv Re g.bits KLv n ia ie Ac K g.Ty s2) ∧
      SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s2 extra slot ∧
      UserOK bst g.H.tcbs g.Cs g.H.omega g.H g.U s2 ∧ CurKeep bst s s2 ∧ RunVcpuInv bst g.H.tcbs s2)
    (fun _ _ d p u k hq => ⟨d, p, u, k, hq.1⟩) h2
  obtain ⟨⟨Ub1, hsub, D2⟩, Pz2, hU2, keep, rv2⟩ := S1aPre.extract R hnow h3
  have C2 : CurRun bst (rcPre s c) := hC.of_keep keep
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [R.cur, R.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have full := SnDecMinX.toFull D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL (G := fun _ _ => True)
    (X := fun _ _ _ => True) (cptr := cf.k) C2 (keep.ni ni) (keep.nvm nvm) rv2 (fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)))
  obtain ⟨-, e_slot, e_cap, e_info, e_buf, e_ex⟩ := rt_lookups R1 M hcn
  obtain ⟨-, Dp, -, -⟩ := full { slot := tcbSrc cn cf, bits_left := 0#u64 }
    (.Untyped UT cf.sb nfi false) ib { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 }
    (rcExtra (tcbExt cn cf))
    (by rw [R1.cur]; exact e_slot) e_cap (by rw [R1.cur]; exact e_info) (by rw [R1.cur]; exact e_buf) (by rw [R1.cur]; exact e_ex)
  exact ⟨a1, Ac, Ub1, hb, arm, D2, fun b h => (hsub h).2, Pz2, Dp, rfl, poolNamed_ofCaps D2.ch.r2.poolCaps, hU2, C2, rv2⟩


/-- **The Retype of one fixed-size object at the state after the prefix, for any type** (module docstring; generalised from `tcb_ret`). -/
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
  -- the source slot is a kernel-window slot, so the root CNode's address is not `0`
  have hcn0 : 0 < cn.val := by
    have w := (Pz2.os.slot _ Pz2.src).2 0#u64 (by simp) (by simp)
    have z : wa slot 0#u64 = slot := by
      apply UScalar.eq_of_val_eq
      have := slot.hBounds
      rw [core.num.U64.wrapping_add_val_eq]
      simp [U64.size_def, U64.numBits] at this ⊢
    rw [z] at w
    have top : layout.PPTR_TOP.val < 2 ^ 64 := by rw [layout.PPTR_TOP.val_eq]; norm_num
    have lo : layout.PPTR_BASE.val ≤ slot.val := by
      rcases w with ⟨u, hu, k, hk, e⟩ | ⟨hb, -⟩
      · have f := Pz2.win.tcb u hu
        have ev : (wa u k).val = u.val + k.val := by
          rw [core.num.U64.wrapping_add_val_eq]
          simp [U64.size_def, U64.numBits]
          omega
        rw [e, ev]; omega
      · exact (Pz2.win.omega _ hb).1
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

end

end Fl4ProofsA64.P3
