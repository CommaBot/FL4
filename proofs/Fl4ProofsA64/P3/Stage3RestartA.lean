/-
P3 (aarch64, A64-P3 Stage-3 integration, D8 / Untyped `hready`): **`JStage3A` across the caller's `set_thread_state
Restart`**.

`JEntA.restartA` (`P3/RestartA`) is the one concrete write `L.wr s (stA cur) TS_RESTART` (FL4) against `stUpdA σ cur x
.restart` (the spec). **`JStage3A.of_restartCurA`** carries the whole unified record across it, through
`JStage3A.of_schedWr` (the write is a `TcbStepWA` word): the scheduler relation by `sc_set_runnable_stateA`, the
endpoint / notification relations by `restart_ipc_viewsA` (a runnable caller is in no queue), the reply stacks,
buffer coverage, `mcp`, yield and idle-fault relations by the words and objects the write does not touch
(`StOffA.fld`), `J5A` by `MdbInvA.keepO` and the frame lemmas of `OSKeep`, `J7A` with `S1aR2.keep`.

Hypotheses: those of `JEntA.restartA` (the caller's `SysPlace`, `SymL`, runnable current thread with its SC, `hvs` / `hvc`).
No named premise.
-/
import Fl4ProofsA64.P3.InvokeRestartJointA
import Fl4ProofsA64.P3.Stage3SchedWrA
import Fl4ProofsA64.P3.Stage3ReplyWA
import Fl4ProofsA64.P3.Stage3J5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Sched Fl4ProofsA64.P3.Endp

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- (record edit #8) A thread-state write keeps the queue invariants' ingredients. -/
theorem QKeepA.of_stUpdA {σ : Fl4SpecA64.State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState}
    (hk : σ.kheap t = some (.tcb x)) : QKeepA σ (stUpdA σ t x ts) := by
  refine ⟨fun p y hy => ?_, fun p y hp => ⟨y, stUpd_back hp (fun _ e => by cases e), List.Sublist.refl _⟩,
    fun p y hp => ⟨y, stUpd_back hp (fun _ e => by cases e), List.Sublist.refl _⟩,
    fun p y k hp => ⟨y, k, stUpd_back hp (fun _ e => by cases e), fun r => ⟨r, id⟩⟩,
    fun p y hp => ⟨y, stUpd_back hp (fun _ e => by cases e), id⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  by_cases e : p = t
  · subst e
    have h2 : (stUpdA σ p x ts).kheap p = some (.tcb { x with tcbState := ts }) := by simp [setObjA]
    rw [h2] at hy
    cases hy
    exact ⟨x, hk, rfl⟩
  · exact ⟨y, by simpa [setObjA, Function.update_of_ne e] using hy, rfl⟩

/-- **F3–F6 across one thread-state write** to a thread that is no core's idle thread. -/
theorem SIdleA.stUpdA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n)
    {t : ObjRef} {x : Tcb} {ts : ThreadState} (hk : σ.kheap t = some (.tcb x))
    (hne : ∀ c < n, m.idleThreadOf c ≠ t) : SIdleA (stUpdA σ t x ts) m n where
  f3 := fun c hc => by
    obtain ⟨y, hy, hs⟩ := h.f3 c hc
    exact ⟨y, by simp [stUpdA, setObjA, Function.update_of_ne (hne c hc), hy], hs⟩
  f4 := fun y k hy => h.f4 y k (stUpd_back hy (fun _ e => by cases e))
  f5 := fun p y k hy he => h.f5 p y k (stUpd_back hy (fun _ e => by cases e)) he
  f6 := h.f6.of_eq fun sl => by
    unfold specCapAtA
    by_cases e : sl.1 = t
    · rw [e]
      simp only [stUpdA, setObjA, Function.update_self]
      rw [hk]
      try rfl
    · simp only [stUpdA, setObjA, Function.update_of_ne e]
  f7 := fun y k hy => h.f7 y k (stUpd_back hy (fun _ e => by cases e))
  idleSlot := fun c hc => (idleVtSameA (by simp [stUpdA, setObjA, Function.update_of_ne (hne c hc)])
    (h.idleSlot c hc) (h.idleBound c hc)).1
  idleBound := fun c hc => (idleVtSameA (by simp [stUpdA, setObjA, Function.update_of_ne (hne c hc)])
    (h.idleSlot c hc) (h.idleBound c hc)).2

/-- **`of_restartCurA`'s `hnvm` at a kernel entry** (no [J]): `SActA.f2` (the current thread is running, restarting,
inactive or idle) and `EpStateRel`'s state code. -/
theorem JStage3EntryA.curNotVmA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := by
  obtain ⟨x, hx, hs⟩ := J.sact.f2
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have code := (J.ep.at_tcb J.sr.curT (ct ▸ hx)).st
  intro e
  rw [e] at code
  have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
  rw [h8] at code
  rcases hs with h | h | h | h <;> rw [h] at code <;> exact absurd code (by decide)

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across a Restart write of the current thread, from `JEntA.restartCoreA`'s outcome**. -/
theorem JStage3A.of_restartCoreA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hres : ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread x .restart) m ∧
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y) ∧
      (∀ n, SInvXA σ m n → SInvXA (stUpdA σ σ.curThread x .restart) m n)) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) m ∧
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y) := by
  have Je := J.toJEntA
  obtain ⟨x, hk, heq, hset, E1, Y1, hOS1, hcap, hinv⟩ := hres
  refine ⟨x, hk, heq, hset, ?_, Y1, hOS1, hcap⟩
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hta : TcbAddr (L.curW s) := J.sr.core.tcbs _ htZ
  have O := Je.stOffA hvc
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x) := ct ▸ hk
  have states : StEqA Z.T (L.mem s) σ := fun u hu y hy => (J.ep.at_tcb hu hy).st
  have hr : runnable x.tcbState = true := (runnable_iffA (states _ htZ x hx)).1 hrun
  have code : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  have result := sc_set_runnable_stateA J.sr states htZ hx hr (ts := .restart) rfl code
  rw [heq, WP.spec_ok] at result
  obtain ⟨τ, schedStep, SR1, states1, -, -⟩ := result
  have eqτ : τ = stUpdA σ σ.curThread x .restart := by
    rw [← ct, hset] at schedStep
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst schedStep))).2.symm
  subst eqτ
  -- the spec states
  have kT : ∀ p y, σ.kheap p = some (.tcb y) → ∃ q, (stUpdA σ σ.curThread x .restart).kheap p =
      some (.tcb { y with tcbState := q }) := by
    intro p y hy
    by_cases e : p = σ.curThread
    · subst e; rw [hk] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      exact ⟨.restart, by simp [stUpdA, setObjA]⟩
    · exact ⟨y.tcbState, by simp [stUpdA, setObjA, Function.update_of_ne e, hy]⟩
  have kB : ∀ p y1, (stUpdA σ σ.curThread x .restart).kheap p = some (.tcb y1) →
      ∃ y q, σ.kheap p = some (.tcb y) ∧ y1 = { y with tcbState := q } := by
    intro p y1 hy
    by_cases e : p = σ.curThread
    · subst e
      simp [stUpdA, setObjA] at hy
      exact ⟨x, .restart, hk, hy.symm⟩
    · simp [stUpdA, setObjA, Function.update_of_ne e] at hy
      exact ⟨y1, y1.tcbState, hy, by cases y1; rfl⟩
  have HS : SpecSchedA σ (stUpdA σ σ.curThread x .restart) :=
    { kh := fun p => by
        by_cases e : p = σ.curThread
        · right; left
          subst e
          exact ⟨x, { x with tcbState := .restart }, hk, by simp [stUpdA, setObjA], ⟨rfl, rfl, rfl⟩⟩
        · left; simp [stUpdA, setObjA, Function.update_of_ne e]
      irqS := rfl
      irqN := rfl
      asid := rfl
      vcur := rfl
      cdt := rfl
      orig := rfl }
  have SSz : SSzA σ (stUpdA σ σ.curThread x .restart) := fun p y n h =>
    ⟨y, stUpd_back h (fun _ e => by cases e)⟩
  have scCov : ScCovA Z.C m (stUpdA σ σ.curThread x .restart) := fun p y n h =>
    J.scCov p y n (stUpd_back h (fun _ e => by cases e))
  have idleNoFault : IdleNoFaultA m (stUpdA σ σ.curThread x .restart) := fun c hc => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc
    obtain ⟨q, hq⟩ := kT _ y hy
    exact ⟨_, hq, hf⟩
  have views : EpStateRel Z.T E Rp Bf (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
        (stUpdA σ σ.curThread x .restart) ∧
      Notif.NtfnStateRel N Z.T (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (stUpdA σ σ.curThread x .restart) := by
    rw [ct]
    exact restart_ipc_viewsA J.ep J.iplaced.e J.ntfn J.iplaced.n htZ hx hr
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa u K) = L.mem s (wa u K) := by
    intro u hu K h1 h2 h3
    exact mem_wr_ne' sA (field_aligned (J.sr.core.tcbs u hu) h1 h2) (O.fld u hu K h1 (fun _ => h3)).symm
  have mcp : McpRelA Z.T m (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (stUpdA σ σ.curThread x .restart) :=
    fun u hu => by
      obtain ⟨y, hy, e, hf⟩ := J.mcp u hu
      obtain ⟨q, hq⟩ := kT _ y hy
      refine ⟨_, hq, ?_, fun g => (hf g).keep ?_ rfl⟩
      · unfold mcpA at e ⊢
        rw [tw u hu _ (by simp) (by simp) (by simp)]
        exact e
      · unfold flagsA
        exact tw u hu _ (by simp) (by simp) (by simp)
  have ye : ∀ u ∈ Z.T, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (yieldA u) = L.mem s (yieldA u) :=
    fun u hu => by unfold yieldA; exact tw u hu _ (by simp) (by simp) (by simp)
  have yieldRel : YieldRelA Z.T Z.C m (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (stUpdA σ σ.curThread x .restart) := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := J.yieldRel.tcb u hu
      obtain ⟨q, hq⟩ := kT _ y hy
      exact ⟨_, hq, by rw [ye u hu]; exact e⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc u hu h
      exact ⟨hC, y, k, stUpd_keep hk hy (fun _ e => by cases e), e⟩
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc y k (stUpd_back h (fun _ e => by cases e)) p hp
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have reply : ReplyStackRelA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) Rp Z.C
      (stUpdA σ σ.curThread x .restart) (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ y k h => ⟨y, k, stUpd_keep hk h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', stUpd_back h (fun _ e => by cases e), rfl⟩)
    have hr3 := J.iplaced.e.rep r hr
    have hdis := J.iplaced.e.rt r hr (L.curW s) htZ
    have key : ∀ o : U64, o.val = 8 ∨ o.val = 16 →
        L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa r o) = L.mem s (wa r o) := by
      intro o ho
      have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine mem_wr_ne' sA (by unfold Aligned; rw [hv]; omega) ?_
      intro e
      have ev := congrArg UScalar.val e
      rw [stA_eq, Notif.tfield_val hta (by decide : (3328#u64 : U64).val < 4096), hv] at ev
      simp at ev
      omega
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have bufCover : BufCover st Z.T Bf (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread x .restart) := by
    intro u hu y b sb v hy hb hl
    obtain ⟨y0, q, hy0, rfl⟩ := kB _ y hy
    have hib : IbSame (L := L) s (L.wr s (stA (L.curW s)) sched.TS_RESTART) u := by
      refine ⟨tw u hu _ (by simp) (by simp) (by simp), ?_, ?_⟩
      · rw [sbWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu y0 b sb v hy0 hb hl
  have osk : OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) := hOS1
  have kb : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5 : J5A st Z H OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x .restart) m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        have hv := irqWordA_val J.sr.ksFit hi
        have hal : Aligned (irqWordA (L.ksb s) i) := by
          have := J.sr.toSchedSRN.ksb_al
          show _ % 8 = 0
          omega
        rw [eI]
        exact mem_wr_ne' sA hal (O.om _ (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))).symm)⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  have w : WritesIn st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) (SchedStepWA (st := st) Z m σ s) :=
    (writesIn_wr sA (v := sched.TS_RESTART)).mono fun b hb => by
      subst hb; exact Or.inr (stA_tcbStepWA (fun t ht => J.sr.core.tcbs t ht) htZ)
  have j7 : J7A st (J7R2A st ar nA) Z H OS (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread x .restart) m := by
    obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, fu, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut,
      KLv, ktK, hik⟩ := J.j7
    have vsr : VsKeep st (L.ksb s) Pt s (L.wr s (stA (L.curW s)) sched.TS_RESTART) := fun b hb => by
      refine w.mem_eq (vr.al _ hb) ?_
      by_cases h : AsW (L.ksb s) b
      · obtain ⟨o, o1, o2, -, e⟩ := h
        have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
        have ev : b.val = (L.ksb s).val + o.val := by
          rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact J.asid_offStepA (by omega) (by omega)
      · exact J.vsr_offStepA vr hb h
    have tab : TabKeep st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
      ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
      S1aCapCol.ofOSK osk cc, CapInv.keepO vcc osk, CapInv.keepO dfa osk,
      HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p ?_,
      by rw [kb]; exact vcw, FrUb.keepO fu osk, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
      R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk, KLv, ktK,
      S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 vsr, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
    · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
      exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)
    · unfold SchedPageA at hp ⊢
      rcases hp with hp | hp | hp | hp | hp | hp | hp | ⟨u, hu, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      · rw [osk.capA hu] at hp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, hp⟩))))))
  have sidle : SIdleA (stUpdA σ σ.curThread x .restart) m n := by
    refine J.sidle.stUpdA hk (fun c hc e => ?_)
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc
    rw [e, hk] at hy
    have hxy := KernelObject.tcb.inj (Option.some.inj hy)
    subst hxy
    rw [hs] at hr
    exact absurd hr (by decide)
  have bufAl : UtBufAlA Z.T (stUpdA σ σ.curThread x .restart) := fun t ht y hy => by
    obtain ⟨y0, q, hy0, rfl⟩ := kB _ y hy
    exact J.bufAl t ht y0 hy0
  have rv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64 := J.runVcpu.zero htZ hnvm
  have rvw : ∀ u ∈ Z.T, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (runVcpuA u) = L.mem s (runVcpuA u) :=
    fun u hu => tw u hu 3672#u64 (by simp) (by simp) (by simp)
  have runVcpu : RunVcpuInv st Z.T (L.wr s (stA (L.curW s)) sched.TS_RESTART) := fun u hu h0 => by
    rw [rvw u hu] at h0
    have ne : u ≠ L.curW s := fun e => h0 (e ▸ rv0)
    have hs : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stA u) = L.mem s (stA u) := by
      refine mem_wr_ne' sA (by rw [stA_eq]; exact field_aligned (J.sr.core.tcbs u hu) (by simp) (by simp)) ?_
      intro e
      have ev := congrArg UScalar.val e
      rw [stA_eq, stA_eq, Notif.tfield_val hta (by decide : (3328#u64 : U64).val < 4096),
        Notif.tfield_val (J.sr.core.tcbs u hu) (by decide : (3328#u64 : U64).val < 4096)] at ev
      exact ne (UScalar.eq_of_val_eq (by omega))
    rw [hs]
    exact J.runVcpu u hu h0
  have blkQ : BlkQueuedA Z.T E N (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (stUpdA σ σ.curThread x .restart) :=
    J.blkQ.keepA (fun u hu => tw u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u _ x' h => by
        by_cases e : specPtr u = σ.curThread
        · left
          rw [e] at h
          simp [stUpdA, setObjA] at h
          rw [← h]
        · exact Or.inr ⟨x', by simpa [stUpdA, setObjA, Function.update_of_ne e] using h, rfl⟩)
      (fun p y h => stUpd_keep hk h (fun _ e => by cases e)) (fun p y h => stUpd_keep hk h (fun _ e => by cases e))
  have sv' : SchedValidA (stUpdA σ σ.curThread x .restart) := by
    have same : ∀ p, p ≠ σ.curThread → (stUpdA σ σ.curThread x .restart).kheap p = σ.kheap p := fun p e => by
      simp [stUpdA, setObjA, Function.update_of_ne e]
    have atct : (stUpdA σ σ.curThread x .restart).kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by
      simp [stUpdA, setObjA]
    have sc : ∀ p, ScActiveAtA σ p → ScActiveAtA (stUpdA σ σ.curThread x .restart) p := fun p ⟨y, k, e, act⟩ =>
      ⟨y, k, by rw [same p fun h => (by rw [h, hk] at e; cases e)]; exact e, act⟩
    have tcbAct : ∀ t, (∃ y c, σ.kheap t = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ c) →
        ∃ y c, (stUpdA σ σ.curThread x .restart).kheap t = some (.tcb y) ∧ y.tcbSchedContext = some c ∧
          ScActiveAtA (stUpdA σ σ.curThread x .restart) c := fun t ⟨y, c, e, es, act⟩ => by
      by_cases h : t = σ.curThread
      · subst h
        rw [hk] at e
        obtain rfl := KernelObject.tcb.inj (Option.some.inj e)
        exact ⟨_, c, atct, es, sc _ act⟩
      · exact ⟨y, c, by rw [same t h]; exact e, es, sc _ act⟩
    refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x' c e1 e2 e3 => ?_, fun t ht => ?_⟩
    · obtain ⟨a, nr⟩ := J.schedValid.rq d p t hm
      exact ⟨tcbAct t a, nr⟩
    · obtain ⟨act, nr⟩ := J.schedValid.act e1 e2
      exact ⟨tcbAct _ act, nr⟩
    rotate_left
    · exact tcbAct t (J.schedValid.rls t ht)
    · by_cases h : t = σ.curThread
      · subst h
        rw [atct] at e1
        obtain rfl := KernelObject.tcb.inj (Option.some.inj e1)
        simp [BlockedTsA] at e2
      · rw [same t h] at e1
        exact sc _ (J.schedValid.blk t x' c e1 e2 e3)
  exact JStage3A.of_schedWr (symL := Y1) (schedValid := sv') J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) w HS SSz (QKeepA.of_stUpdA hk) rfl
    J.j.1.ar (fun _ _ => rfl) bufAl E1.sys E1.sq E1.poolOff SR1 scCov views.1 views.2 reply bufCover idleNoFault mcp
    yieldRel (hinv n J.sinv) sidle runVcpu blkQ j5 j7

/-- **`JStage3A` across the caller's Restart write** (module docstring). -/
theorem JStage3A.of_restartCurA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Rq Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) m ∧
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y) :=
  J.of_restartCoreA hrun hnvm hvc (J.toJEntA.restartA P Y hrun hcur hvs hvc)

end

end

end Fl4ProofsA64.P3
