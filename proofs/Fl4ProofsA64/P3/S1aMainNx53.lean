import Fl4ProofsA64.P3.S1aActUtStep3
import Fl4ProofsA64.P3.UtRtDecSiteA

/-!
P3 (aarch64, W36, c3): **the CDT successor of the source slot after a Retype of one object** (`untyped.retype.nxSrc`, `step3_nx53`).

`LoopV.stepX` gives `NxA src = dest` for each insert, but `loopVF` drops it. The explicit MDB ghost of `utRetype_treeCrtA` (`utGA`: each destination inserted right after the source) keeps it, so no new loop lemma is needed.
* `untyped.retype.nxSrc`: a non-device Retype with window `1`: the source's `NEXT` is the destination slot at the end state.
* `step3_nx53`: at the exit `y` of main-line step 3 the source slot's `NEXT` is the destination (`tcbDst`); the tail after the decode writes `STATE` and node words only.
Premises: hypotheses only (those of `step3_leaf_g`). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P3

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {H : Heap}
  {OS Cs Rp Nt : Set U64} {ia ie : Nat}

/-- **After a one-object Retype the source's CDT successor is the new cap's slot** (module docstring). -/
theorem untyped.retype.nxSrc (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb fi false false aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a'))
    (hwin : win.val = 1) :
    nxA st q slot = djA dest off 0 := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have C := CrtP.of0 R e args
  obtain ⟨hSA, -, -⟩ := C.stz
  obtain ⟨hS1, -, -, -, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, -, -, hTr1, hUi1⟩ := id hS1
  have hT : TreeA st OS G1 par1 s2 := ⟨hM1, hTr1, hUi1⟩
  have h := utRetype_treeCrtA (ar := ar) hA C hT a
  rw [run, WP.spec_ok] at h
  obtain ⟨-, T', -⟩ := h
  have ML := T'.lk
  rw [hwin] at ML
  have hs0 : capA st s2 slot ≠ .Null := by rw [C.cap]; exact fun h => by cases h
  have hsG : slot ∈ G1.flatten := (hM1.members slot).2 ⟨C.src, hs0⟩
  obtain ⟨c, hc, hsc⟩ := List.mem_flatten.1 hsG
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hsc
  have nd : c.Nodup := (List.nodup_flatten.1 hM1.nodup).1 c hc
  have hmem : insA slot (djA dest off 0) c ∈ utGA slot (djA dest off) G1 1 := List.mem_map_of_mem hc
  have h0 : (insA slot (djA dest off 0) c)[i]? = some slot := by
    rw [insA_idx nd hi i, if_pos (le_refl _)]; exact hi
  have h1 : (insA slot (djA dest off 0) c)[i + 1]? = some (djA dest off 0) := by
    rw [insA_idx nd hi (i + 1), if_neg (by omega), if_pos rfl]
  exact (ML.chain _ hmem i _ _ h0 h1).1

end

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **At the exit of main-line step 3 the source slot's CDT successor is the new TCB's cap slot** (module docstring). -/
theorem step3_nx53 {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g g' : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s y q : BS} {a a' a1 ad : WA} {c sc cn ib UT nfi t hi amt : U64} {cf : Tcb3Cfg}
    {H' : Heap}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (R : RunCtx bst g.H.tcbs c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : TcbMsg (rcPre s c) c cn ib UT nfi cf) (G : TcbTgt (rcPre s c) cn UT nfi t cf)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    (KT : KTab AR1 Kt KLv) (hCur : CurScRun (rcPre s c) c sc)
    (Gm : TcbGeom (rcPre s c) g.H c sc cn t (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)))
    (hex : extra = rcExtra (tcbExt cn cf)) (hsl : slot = tcbSrc cn cf)
    (hks0 : bL.mem (rcPre s c) (wa (bL.ksb (rcPre s c)) 8#u64) = 0#u64)
    (P : Step3PostG Kt Re KLv n ia ie K g g' extra slot c sc cn ib UT nfi t cf s y a a' q H' a1 ad) :
    nxA bst y (tcbSrc cn cf) = tcbDst cn cf := by
  have R1 : RunCtx bst g.H.tcbs c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨a1x, Ac1, Ub1, hb, -, D2, hal, Pz2, Dp, -⟩ := tcb_pre E R hcn M clk hhd ha hbud
  obtain ⟨P0, hbP, decP, -⟩ := P
  obtain ⟨-, esys, -⟩ := id P0
  have ea : a1x = a1 := by
    have := ok_inj_ff (hb.symm.trans hbP)
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  subst ea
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
  obtain ⟨s2, q2, a2, hst, hrt, hdec, hargs⟩ := untyped.decode.tcbOk Wit2.ar1_total a1x R hcn hcn0 M G
  have es2 : s2 = bL.wr (rcPre s c) (stA c) sched.TS_RESTART := ok_inj_ff (hst.symm.trans (tcb_sts D2 R1 Pz2))
  have eq2 : q2 = q := by
    have := ok_inj_ff (hdec.symm.trans decP)
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  subst eq2 hex hsl
  have e : sched.set_thread_state bst (rcPre s c) (bL.curW (rcPre s c)) sched.TS_RESTART = ok s2 := by
    rw [R1.cur]; exact hst
  have source : obj.Slot.cap bst (tcbSrc cn cf) (rcPre s c) = ok (.Untyped UT cf.sb nfi false) :=
    (capA_eq _ _).trans (congrArg ok M.capUT)
  have nx := untyped.retype.nxSrc Wit2.ar1_total Dp Pz2 D2.ch.sys source e hargs hrt rfl
  obtain ⟨a1r, H1, q1, ad1, hbr, hdec1, wr, stq, -⟩ := tcb_ret E R hcn M G clk hhd ha hbud KT rfl rfl Gm hks0
  have q1q : q1 = q2 := by
    have := ok_inj_ff (hdec1.symm.trans (by
      have e1 := ok_inj_ff (hbr.symm.trans hbP)
      simp only [Prod.mk.injEq] at e1
      rw [e1.2.2]; exact decP))
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  subst q1q
  obtain ⟨a1', q', ad', y', a'', hb', dec', esys', tail, -⟩ :=
    rc_syscall_tcb R hcn M G hCur clk hhd ha hbud
      (Wq := fun b => RFw' bst g.H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA 1#u64) (tcbSrc cn cf)
        (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t 12#u64 (djA cn cf.d) 1 b)
      (fun a1y hy => by
        have e1 := ok_inj_ff (hy.symm.trans hbr)
        simp only [Prod.mk.injEq] at e1
        obtain ⟨-, -, rfl⟩ := e1
        exact ⟨q1, ad1, hdec1, wr, stq⟩)
      (tcb_foot_out (cf := cf) Gm)
  have yy : y' = y := by
    have := ok_inj_ff (esys'.symm.trans esys)
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  have qq : q' = q1 := by
    have e1 := ok_inj_ff (hb'.symm.trans hbr)
    simp only [Prod.mk.injEq] at e1
    have := ok_inj_ff (dec'.symm.trans (by rw [e1.2.2]; exact hdec1))
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  rw [yy, qq] at tail
  -- the source's `NEXT` word passes the tail
  have k := cf.klt
  have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have cnF := Gm.cnFit
  have cnA := Gm.cnAl
  have vs : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    unfold tcbSrc; rw [waV (by rw [mk]; omega), mk]
  have v24 : (wa (tcbSrc cn cf) 24#u64).val = cn.val + 32 * cf.k.val + 24 := by
    rw [waV (by rw [vs]; simp; omega), vs]; simp
  have keep : bL.mem y (wa (tcbSrc cn cf) 24#u64) = bL.mem q1 (wa (tcbSrc cn cf) 24#u64) := by
    refine tail.2.2 _ (by unfold Aligned; omega) ?_
    rintro (e | e)
    · have := Gm.cnc
      have h := congrArg UScalar.val e
      rw [v24, vStA R1.taddr] at h
      omega
    · unfold SchedResW at e
      have node : ∀ o : U64, o.val < 4288 → wa (tcbSrc cn cf) 24#u64 = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o → False :=
        fun o ho eo => by
          have := Gm.ncn o ho
          rw [← eo, v24] at this
          omega
      rcases e with e | e | e | e | e <;>
        exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
          layout.node.IPI_PENDING_HI]) e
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
  show sxF (bL.mem y (wa (tcbSrc cn cf) 24#u64)) = tcbDst cn cf
  rw [keep, ← edst]
  exact nx

end

end Fl4ProofsA64.P3
