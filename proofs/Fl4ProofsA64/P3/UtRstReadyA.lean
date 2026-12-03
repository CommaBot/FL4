/-
P3 (aarch64, A64-P3 Untyped): **the reset's inputs after the caller's restart** (`UtRstReadyA`, the premise
`hready` of `utRetype_resetA`), from the same facts at the decode's start and `JStage3A.of_restartCurA`.

* `utNoChild_congrA`: `ensure_no_children` reads the slot's words and its successor's.
* **`utRstReady_restartA`**: FL4's and the spec's `set_thread_state Restart`, and `UtRstReadyA` at the post-state.
  The extra caps of the new `DecPre` / `SysPlace` are all null.

Named premises:
* [J] `symL`, `sal`, `zb`, `vs` (as `UtRstReadyA`; `vs` is discharged by record edit D1b).
* [S] `othT`, `othC` (B), at the post-restart state.
* [J] `hvs`, `hvc`, `hrun`, `hcur`: `of_restartCurA`'s restart-site facts.
-/
import Fl4ProofsA64.P3.UtRtResetA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P1.FastRREnt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

theorem utNextWord_eqA (s : S) (x : U64) : obj.Slot.next_word st x s = ok (L.mem s (wa x 24#u64)) := by
  unfold obj.Slot.next_word
  simp only [lift, bind_ok, cte_next, L.read_eq]

/-- **`ensure_no_children` reads the slot's words and its successor's.** -/
theorem utNoChild_congrA {s s' : S} {x : U64}
    (e : ∀ y, y = x ∨ y = NxA st s x → y ≠ 0#u64 →
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
        L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64))
    (hx : x ≠ 0#u64) :
    cdt.ensure_no_children st s' x = cdt.ensure_no_children st s x := by
  obtain ⟨-, -, x24⟩ := e x (Or.inl rfl) hx
  have en : NxA st s' x = NxA st s x := by unfold NxA; rw [x24]
  unfold cdt.ensure_no_children
  rw [next_eq, next_eq, en, bind_ok, bind_ok]
  unfold obj.Slot.is_null
  simp only [bind_ok]
  by_cases h0 : NxA st s x = 0#u64
  · simp only [h0, decide_true, ↓reduceIte]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨n0, n8, n24⟩ := e (NxA st s x) (Or.inr rfl) h0
  obtain ⟨x0, x8, -⟩ := e x (Or.inl rfl) hx
  have cx : obj.Slot.cap st x s' = obj.Slot.cap st x s := by
    rw [capA_eq, capA_eq]; unfold capA; rw [x0, x8]
  have cn : obj.Slot.cap st (NxA st s x) s' = obj.Slot.cap st (NxA st s x) s := by
    rw [capA_eq, capA_eq]; unfold capA; rw [n0, n8]
  have rx : obj.Slot.revocable st x s' = obj.Slot.revocable st x s := by
    unfold obj.Slot.revocable; rw [utNextWord_eqA, utNextWord_eqA, x24]
  have fn : obj.Slot.first_badged st (NxA st s x) s' = obj.Slot.first_badged st (NxA st s x) s := by
    unfold obj.Slot.first_badged; rw [utNextWord_eqA, utNextWord_eqA, n24]
  unfold cdt.is_mdb_parent_of
  rw [rx, cx, cn, fn]

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {Ud Acd Rq Nt : Set U64}
  {ex : Aeneas.Std.Array obj.Slot 3#usize} {x p sb fi : U64}

set_option maxHeartbeats 1000000 in
/-- **`UtRstReadyA` after the caller's restart** (module docstring). -/
theorem utRstReady_restartA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (sal : ∀ t ∈ Z.T, ∀ y, σ.kheap (specPtr t) = some (.tcb y) → y.tcbIpcBuffer.toNat % 1024 = 0)
    (zb : UtZombieA st OS s)
    (vs : ∀ b, VsR (L.ksb s) (dropSetA (utDA p sb.val) Pp ∪ Tb) b → Aligned b ∧ b ≠ x ∧ b ≠ wa x 8#u64) :
    ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread y .restart)}, False) ∧
      UtRstReadyA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m U Ac Rq Nt (Array.repeat 3#usize 0#u64)
        x p sb fi (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread y .restart) := by
  obtain ⟨y, hk, hst, hsp, J2, Y2, hOS, -⟩ := JStage3A.of_restartCurA J P symL hrun hcur hvs hvc
  refine ⟨y, hk, hst, hsp, ?_⟩
  set t := L.curW s with ht
  set s2 := L.wr s (stA t) sched.TS_RESTART with hs2
  have hct : t ∈ H.tcbs := J.sq.curT
  have hta : TcbAddr t := J.sq.tcbs t hct
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have O := J.toJEntA.stOffA hvc
  have htZ : ∀ u ∈ H.tcbs, u ∈ Z.T := fun u hu => by rw [← J.tcbs]; exact hu
  -- a TCB field other than the current thread's `STATE` is kept
  have fld : ∀ u ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u ≠ t ∨ K.val ≠ 3328) →
      L.mem s2 (wa u K) = L.mem s (wa u K) := by
    intro u hu K h1 h2 h3
    exact mem_wr_ne' sA (field_aligned (J.sq.tcbs u hu) h1 h2)
      (O.fld u (htZ u hu) K h1 (fun e => h3.resolve_left (fun g => g e))).symm
  have kksb : L.ksb s2 = L.ksb s := by rw [hs2, L.ksb_wr]
  have ecpu : L.cpu s2 = L.cpu s := by rw [hs2, L.cpu_wr]
  have nodeK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s2 c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o h1 h2
    have e : L.nodeAt s2 c o = L.nodeAt s c o := by
      unfold LawfulStore.nodeAt
      rw [kksb]
    rw [e]
    exact mem_wr_ne' sA (nodeAt_aligned (J.sq.nodes c hc) h1 h2) (O.node c hc o h1).symm
  have hcpu : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have kc : L.curW s2 = t := by
    rw [ht]
    unfold LawfulStore.curW
    rw [ecpu]
    exact nodeK _ hcpu _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have kidle : L.idleW s2 = L.idleW s := by
    unfold LawfulStore.idleW
    rw [ecpu]
    exact nodeK _ hcpu _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
  have kact : L.actionW s2 = L.actionW s := by
    unfold LawfulStore.actionW
    rw [ecpu]
    exact nodeK _ hcpu _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
  have kcsc : L.cscW s2 = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [ecpu]
    exact nodeK _ hcpu _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have ksc : L.mem s2 (scA t) = L.mem s (scA t) :=
    fld t hct 3464#u64 (by simp) (by simp) (Or.inr (by simp))
  have kinq : L.mem s2 (inqA t) = L.mem s (inqA t) :=
    fld t hct 3592#u64 (by simp) (by simp) (Or.inr (by simp))
  have kst : L.mem s2 (stA t) = sched.TS_RESTART := L.mem_wr_same sA
  have hcscA : L.cscW s ∈ Ac := by
    rw [Dp.hcsc hcur.2.1]
    exact hcur.2.2
  have rvz : L.mem s (runVcpuA t) = 0#u64 := Dp.rv.zero hct Dp.nvm
  have rv2 : RunVcpuInv st H.tcbs s2 := by
    intro u hu h0
    have e : L.mem s2 (runVcpuA u) = L.mem s (runVcpuA u) :=
      fld u hu 3672#u64 (by simp) (by simp) (Or.inr (by simp))
    rw [e] at h0
    by_cases eu : u = t
    · rw [eu] at h0
      exact absurd rvz h0
    · have es : L.mem s2 (stA u) = L.mem s (stA u) := by
        rw [stA_eq]
        exact fld u hu 3328#u64 (by simp) (by simp) (Or.inl eu)
      rw [es]
      exact Dp.rv u hu h0
  have run2 : Runnable (L.mem s2 (stA (L.curW s2))) := by
    rw [kc, kst]
    exact restart_runnable
  have Dp2 : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s2
      (.Untyped p sb fi false) (Array.repeat 3#usize 0#u64) :=
    { bxi := J2.sys.ent.bxi
      csc := by rw [kcsc]; exact hcscA
      cap := ⟨⟨(fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩,
        (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      extra := fun _ _ sl hsl h0 => by
        simp [Array.repeat] at hsl
        exact absurd hsl h0
      run := run2
      act := by rw [kact]; exact Dp.act
      hcsc := by
        rw [kc, ksc, kcsc]
        exact Dp.hcsc
      cb :=
        { mem := by rw [kc]; exact hct
          nb := by
            rw [kc, kst]
            exact fun h => not_runnable_of_blocked h restart_runnable
          nrp := by
            rw [kc, kst]
            intro h
            have := congrArg UScalar.val h
            simp [sched.TS_RESTART, sched.TS_BLOCKED_ON_REPLY] at this
          nq := by rw [kc, kinq]; exact Dp.cb.nq
          nr := by rw [kc, kinq]; exact Dp.cb.nr
          na := by rw [kc, kact]; exact Dp.cb.na
          ni := by rw [kc, kidle]; exact Dp.cb.ni
          ac := by
            rw [kc, ksc]
            exact fun _ => hcur.2.2 }
      user := J2.sys.ent.user
      rv := rv2
      nvm := by
        rw [kc, kst]
        intro h
        have := congrArg UScalar.val h
        simp [sched.TS_RESTART, sched.TS_RUNNING_VM] at this }
  have hx : x ∈ OS := P.src
  have P2 : SysPlace st H Z.Cs H.frame Rq Nt OS s2 (Array.repeat 3#usize 0#u64) x :=
    { heap := P.heap
      os := P.os
      win := P.win
      ty := SlotTy.keep P.ty hOS
      core0 := P.core0
      ext := fun z hz h0 => by
        simp [Array.repeat] at hz
        exact absurd hz h0
      src := hx
      slotw := P.slotw
      wu := by rw [kksb]; exact P.wu }
  have cap2 : obj.Slot.cap st x s2 = ok (.Untyped p sb fi false) := by
    rw [capA_eq, OSKeep.capA hOS hx, ← capA_eq (st := st), hcap]
  have noch2 : cdt.ensure_no_children st s2 x = ok (.Ok ()) := by
    rw [utNoChild_congrA (s := s) ?_ (P.os.nz x hx)]
    · exact he
    intro z hz h0
    have hz' : z ∈ OS := by
      rcases hz with rfl | rfl
      · exact hx
      · have h := (P.ty x hx).2.2 _ (sext48_eq _)
        exact h.resolve_left h0
    obtain ⟨k0, k8, -, k24⟩ := hOS z hz'
    exact ⟨k0, k8, k24⟩
  have sal2 : ∀ u ∈ Z.T, ∀ z, (stUpdA σ σ.curThread y .restart).kheap (specPtr u) = some (.tcb z) →
      z.tcbIpcBuffer.toNat % 1024 = 0 := by
    intro u hu z hz
    by_cases e : specPtr u = σ.curThread
    · rw [e] at hz
      simp [stUpdA, setObjA] at hz
      rw [← hz]
      exact sal u hu y (by rw [e]; exact hk)
    · simp [stUpdA, setObjA, Function.update_of_ne e] at hz
      exact sal u hu z hz
  have zb2 : UtZombieA st OS s2 := fun z hz q tt k h =>
    zb z hz q tt k ((OSKeep.capA hOS hz).symm.trans h)
  exact
    { rec_ := J2
      dec := Dp2
      place := P2
      cap := cap2
      noch := noch2
      symL := Y2
      othT := fun c hc ne => othT c hc (by rwa [ecpu] at ne)
      othC := fun c hc ne => othC c hc (by rwa [ecpu] at ne)
      sal := sal2
      zb := zb2
      vs := fun b hb => vs b (by rwa [kksb] at hb) }

end

end

end Fl4ProofsA64.P3
