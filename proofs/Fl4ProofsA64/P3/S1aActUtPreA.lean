import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aActUtPreLk
import Fl4ProofsA64.P3.S1aRunPre

/-!
P3 (aarch64, Wave 36 slot 3, block A2a of slot 1's main-line step 3): **the entry facts at the state after the entry prefix** (`tcb_pre`).

From the entry state `s` (`S1aEntryState`, `RunCtx`) with the message words, the arch clock and the budget words at `rcPre s c` (the state after the prefix's `FAULT_IP` write; `update_timestamp` is the identity):
there is the arch state `a1` the budget returns, the per-run prefix premise `S1aPre` (its arm: the decode state is `rcPre s c`, the invoked cptr is `cf.k`), and at `rcPre s c` the chain (over a word-aligned user set), `SysPlace`, the decode's `DecPre` for the source Untyped and the extra cap,
`A64FrameMasks`, `PoolNamed` (from the chain's `poolCaps`, `poolNamed_ofCaps`), `UserOK`, `CurRun` and [J] `RunVcpuInv`.
The prefix's facts come from `syscall.prefix.addRv` / `addKeep`, read at the concrete state (`S1aPre.extract`).

Premises: hypotheses only. No [S]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The chain's pool capabilities name every ASID pool of the table** (`PoolNamed`). -/
theorem poolNamed_ofCaps {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {OS Pt Pp : Set U64} {s : S}
    (C : S1aPoolCaps st H OS Pt Pp s) : PoolNamed st OS s := fun i => by
  rw [vspace.asid_table.eq]
  refine (WP.spec_ok _).2 fun hne => ?_
  have lt : (i &&& 127#u64).val < 128 := by
    have : (i &&& 127#u64).val ≤ 127 := by
      rw [UScalar.val_and]; exact Nat.and_le_right
    omega
  have e : AtOff (i &&& 127#u64) = AtOff i := by
    have : (i &&& 127#u64) &&& 127#u64 = i &&& 127#u64 := by
      apply UScalar.eq_of_val_eq
      simp [UScalar.val_and, Nat.and_assoc]
    unfold AtOff; rw [this]
  obtain ⟨-, -, -, x, hx, base, hc, -⟩ := C.present _ lt _ (by rw [e]) hne
  exact ⟨x, hx, base, hc⟩

/-- **The state the entry prefix decodes at, read off `S1aPre`**: the prefix at a `RunCtx` state is the `FAULT_IP` write and an identity `update_timestamp`. -/
theorem S1aPre.extract {T : Set U64} {s : BS} {a a1 : WA} {c sc cn ib : U64} (R : RunCtx bst T c sc cn ib s)
    (hn : AR1.now a = ok (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CUR_TIME), a1)) {Q : BS → WA → Prop}
    (h : S1aPre bst AR1 s a Q) : Q (rcPre s c) a1 := by
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  unfold S1aPre at h
  rw [R.cur, tcb_reg_eqA, WP.spec_ok, ut_set_regA, WP.spec_ok, flags_ok, WP.spec_ok] at h
  have h2 := h.2
  change sched.update_timestamp bst AR1 (rcPre s c) a ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ∧ Q s2 a2 ⦄ at h2
  rw [rc_updTs_id R1.placed hn rfl, WP.spec_ok] at h2
  exact h2.2

/-- **The entry facts at `rcPre s c`, for any type** (`tcb_pre` is its TCB instance). -/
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

/-- **A2a: the entry facts at `rcPre s c`** (module docstring). -/
theorem tcb_pre {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a : WA} {c sc cn ib UT nfi hi amt : U64} {cf : Tcb3Cfg}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : TcbMsg (rcPre s c) c cn ib UT nfi cf) (clk : ClockStill (st := bst) AR1 a (rcPre s c))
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
      CurRun bst (rcPre s c) ∧ RunVcpuInv bst g.H.tcbs (rcPre s c) :=
  rt_pre E R hcn M clk hhd ha hbud

end

end Fl4ProofsA64.P3
