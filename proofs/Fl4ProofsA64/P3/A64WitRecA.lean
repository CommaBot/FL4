/-
P3 (aarch64, A64-P3 non-vacuity witness, part 3): **`wit_syscallA`: `JSyscallA` is inhabited.**

The syscall-entry record at the post-`schedule` state `witS` (`P3/A64WitStA`) against `witSA` and `witZA`
(`P3/A64WitJA`), with J5 / J7 concrete (`J5A`, `J7A` at `J7R2A`), the heap `KtH (w1H …) {kt}` and the arch `w1Ar ar`
(as `w1_stage3_conc`). The record is carried from `w1_stage3_conc` across the nine changed words by
`JStage3A.of_stepFinA`; A64 P1's `BXI`, `SysL` / `SymL` (`P3/A64WitJA`) and `J7A` are carried by their frame lemmas.

Hypotheses (those of `w1_stage3_conc`): `AR a bootHwA`, the platform's node count is 128, `sl ≥ MIN_BUDGET`; `ar` is
an arbitrary arch. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 128 r now mt sl uw
local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 128
local notation "σ1" => w1SUA KB IB 128 now mt sl uw
local notation "σ2" => witSA now mt sl uw
local notation "M1" => w1MA IB 128
local notation "KTH" => KtH (w1H KB IB 128) {bwv KTb}
local notation "OS1" => w1OS KB IB 128

theorem curOf0 : witZA.curOf 0 = specPtr (bwv RTb) := by simp [witZA]
theorem curScOf0 : witZA.curScOf 0 = specPtr (bwv SCb) := by simp [witZA]
theorem curOfNe {k : Fl4SpecA64.CoreId} (h : k ≠ 0) : witZA.curOf k = (w1ZA KB IB 128).curOf k := by
  simp [witZA, Function.update_of_ne h]
theorem curScOfNe {k : Fl4SpecA64.CoreId} (h : k ≠ 0) : witZA.curScOf k = (w1ZA KB IB 128).curScOf k := by
  simp [witZA, Function.update_of_ne h]

/-! ## Generic frames of J7 -/

section generic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {n : U64}
  {Z : XSetsA} {H : Heap} {OS : Set U64} {ia ie : Nat} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **J7 across a step writing no `Ω` word and no ASID-table word, keeping every `OS` slot word.** -/
theorem J7A_keepStepA {W : U64 → Prop} {Ac : Set U64}
    (h : J7A st (J7R2A st ar n) Z H OS s σ m) (w : WritesIn st s s' W) (hk : L.ksb s' = L.ksb s)
    (hΩ : ∀ b, W b → b ∉ H.omega) (hAs : ∀ b, W b → ¬ AsW (L.ksb s) b)
    (hAt : ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)))
    (osk : OSKeep st OS s s') (sy : SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s')
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    J7A st (J7R2A st ar n) Z H OS s' σ' m := by
  obtain ⟨Pt, Ub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits, KLv, X⟩ := J7A.unp h
  have armK : ArmVsK st H OS Z.V s s' :=
    ⟨hk, fun Ub' Pt' vr _ b hb => w.mem_eq (vr.al _ hb) fun c => hΩ b c (vr.om b hb)⟩
  have armQ : ArmQIAt st H Z.Cs OS Z.V ia ie s s' := ArmQIAt.ofW X.vr w hAs osk sy blk armK.toVs
  have tab : TabKeepOrZero st s s' := ⟨hk, fun j => Or.inl (hAt j)⟩
  have Fx := S1aStepFix.ofKeep (Kt := Kt) (KLv := KLv) ⟨armQ, tab, armK, osk⟩ X.vr X.fu X.vcc X.col X.df X.r2 X.sep
    X.hiK
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := Fx
    exact schedPage_ptA R' X.sp
  have pn : PoolNamed st OS s' := armQ.2.2.2.2.2.1 X.pn
  exact J7A.of_stepFixedA Fx X.vr hk X.al X.vu pn hsp (fun b hb o ho => by rw [hk]; exact X.ks b hb o ho)
    (J7R2K.of_stepFixedA (σ' := σ') (m := m) Fx X.ktK)

end generic

section rec
variable {A : Type} {AR : A → HwRootA → Prop} {ar : machine.Arch A} {a : A} {n : U64}

variable
  (J : JStage3EntryA bst AR (w1ZA KB IB 128) (KtH (w1H KB IB 128) {bwv KTb}) (w1OS KB IB 128) w1U
    (w1H KB IB 128).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 128 r now mt sl uw) w1Tb w1Lv
    (IB : U64).val ((IB : U64).val + 128 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
    (w1SchedScCoreA IB) 128 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (w1S KB IB 128 r now mt sl uw) a
    (w1SUA KB IB 128 now mt sl uw) (w1MA IB 128))
include J

theorem wstep : WritesIn bst S1 S2 (SchedStepNWA (st := bst) ∅ ∅ ∅ (w1ZA KB IB 128) M1 σ1 S1) := by
  refine writes12.mono fun b w => Or.inl ?_
  have ks : (b.val = KBn + 223488 ∨ b.val = KBn + 223504 ∨ b.val = KBn + 223512) →
      SchedStepWA (st := bst) (w1ZA KB IB 128) M1 σ1 S1 b := fun h =>
    Or.inl (Or.inr (Or.inl (by unfold SKsA; rw [ksb1, kbv]; omega)))
  rcases w with w | w | w | ⟨w1, w2⟩
  · exact ks (Or.inl w)
  · exact ks (Or.inr (Or.inl w))
  · exact ks (Or.inr (Or.inr w))
  · have rt : bwv RTb ∈ (w1ZA KB IB 128).T := rtMem1
    refine Or.inr ⟨bwv RTb, rt, by rw [vRT]; omega, by rw [vRT]; omega, fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e
      rw [fldV rtMem1 (by simp), vRT] at this
      simp at this; omega
    · unfold runVcpuA at e
      have := congrArg UScalar.val e
      rw [fldV rtMem1 (by simp), vRT] at this
      simp at this; omega

theorem osk2 : OSKeep bst OS1 S1 S2 := J.toJStage3A.osKeep_stepNA (wstep J)

theorem j72 : J7A bst (J7R2A bst (w1Ar ar) n) (w1ZA KB IB 128) KTH OS1 S2 σ2 M1 := by
  have hk : bL.ksb S2 = bL.ksb S1 := rfl
  have bx := bxi2 AR ar n J
  have hΩ : ∀ b, WitW b → b ∉ (KTH).omega := fun b w hb => omega_keep AR ar n J hb w
  have hAs : ∀ b, WitW b → ¬ AsW (bL.ksb S1) b := fun b w h => by
    obtain ⟨o, o1, o2, -, e⟩ := h
    have ev : b.val = KBn + o.val := by
      rw [e, wa_valm, ksb1, kbv]; exact Nat.mod_eq_of_lt (by omega)
    unfold WitW at w
    omega
  have hAt : ∀ j, bL.mem S2 (wa (bL.ksb S2) (AtOff j)) = bL.mem S1 (wa (bL.ksb S1) (AtOff j)) := fun j => by
    have v := AtOff.v j
    refine ks_keep (Or.inr (Or.inl ?_))
    have e : (wa (bL.ksb S2) (AtOff j)).val = KBn + (AtOff j).val := by
      rw [wa_valm, ksb2, kbv]; exact Nat.mod_eq_of_lt (by omega)
    omega
  exact J7A_keepStepA (Z := w1ZA KB IB 128) (σ' := σ2) J.j7 writes12 hk hΩ hAs hAt (osk2 J) (sys2 AR ar n J)
    bx.blk

theorem sr2 : SchedSRA bst witZA M1 (w1SchedScCoreA IB) S2 σ2 := by
  have R := J.sr
  have h := R.sch
  have TT : (w1ZA KB IB 128).T = (H1).tcbs := rfl
  have tT : ∀ t ∈ witZA.T, t ∈ (H1).tcbs := fun t ht => ht
  have cT : ∀ c ∈ witZA.C, c ∈ (H1).scs := fun c hc => hc
  have cs128 : ∀ c ∈ witZA.Cs, c.val < 128 := fun c hc => by
    obtain ⟨k, -, k128, hk⟩ := R.csN
    exact lt_of_lt_of_le ((hk c).1 hc) k128
  have c0 : ∀ c : U64, c.val = 0 → c = 0#u64 := fun c e => UScalar.eq_of_val_eq (by simp [e])
  have nk : ∀ c ∈ witZA.Cs, ∀ o : U64, o.val < 4288 → (c.val = 0 → o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 24) →
      bL.mem S2 (bL.nodeAt S2 c o) = bL.mem S1 (bL.nodeAt S1 c o) := fun c hc o ho h => by
    rw [nodeAt21]; exact node_keep (cs128 c hc) ho h
  have cpuK : ∀ o : U64, o.val < 4288 → o.val ≠ 0 → o.val ≠ 16 → o.val ≠ 24 →
      bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) o) = bL.mem S1 (bL.nodeAt S1 (bL.cpu S1) o) := fun o ho h1 h2 h3 =>
    nk 0#u64 h.cpuCs o ho fun _ => ⟨h1, h2, h3⟩
  have scK : ∀ c ∈ witZA.C, ∀ o : U64, o.val < 128 → bL.mem S2 (wa c o) = bL.mem S1 (wa c o) :=
    fun c hc o ho => scW_keep (cT c hc) ho
  have sck : ∀ p y k, (σ2).kheap p = some (.schedContext y k) ↔ (σ1).kheap p = some (.schedContext y k) :=
    fun p y k => kh_obj (fun _ e => by cases e)
  have scKh : ∀ c ∈ witZA.C, (σ2).kheap (scNameA M1 c) = (σ1).kheap (scNameA M1 c) := fun c hc => by
    obtain ⟨y, k, e⟩ := R.scr.sc c hc
    rw [e.1]
    exact (sck _ _ _).2 e.1
  have rq2 : (σ2).readyQueues = (σ1).readyQueues := rfl
  have rl2 : (σ2).releaseQueue = [] := rfl
  have rtsc : (σ2).curSc = specPtr (bwv SCb) := rfl
  have scT : bwv SCb ∈ witZA.C := w1_rsc
  have sn : scRenA M1 (bwv SCb) = specPtr (bwv SCb) := w1Ren_SC layA lay1
  have rtT : bwv RTb ∈ witZA.T := rtMem1
  have sch : SchedRelNoStA (L := bL) witZA.T witZA.C witZA.Cs witZA.curOf witZA.curScOf S2 σ2 M1 := by
    refine
      { core := h.core
        cpuCs := h.cpuCs
        curOfW := fun c hc => ?_
        curScOfW := fun c hc => ?_
        cur := ?_
        csc := ?_
        idle := ?_
        idleOf := fun c hc => ?_
        idleScOf := fun c hc => ?_
        act := ?_
        time := ?_
        aff := fun t ht => ?_
        affT := h.affT
        tcb := fun t ht => ?_
        sc := fun c hc => ?_
        scOff := h.scOff }
    · by_cases e : c.val = 0
      · obtain rfl := c0 c e
        rw [nodeAt21]
        show witZA.curOf 0 = _
        exact curOf0.trans (congrArg specPtr curW2.symm)
      · rw [nk c hc _ (by simp [layout.node.CUR_THREAD]) fun h => absurd h e]
        exact (curOfNe e).trans (h.curOfW c hc)
    · by_cases e : c.val = 0
      · obtain rfl := c0 c e
        rw [nodeAt21]
        show witZA.curScOf 0 = _
        refine curScOf0.trans ?_
        rw [show bL.mem S2 (bL.nodeAt S1 0#u64 layout.node.CUR_SC) = bwv SCb from cscW2]
        exact sn.symm
      · rw [nk c hc _ (by simp [layout.node.CUR_SC]) fun h => absurd h e]
        exact (curScOfNe e).trans (h.curScOfW c hc)
    · exact curOf0
    · exact curScOf0
    · rw [idleW2]; exact h.idle
    · rw [nk c hc _ (by simp [layout.node.IDLE_THREAD]) fun _ => by simp [layout.node.IDLE_THREAD]]
      exact h.idleOf c hc
    · rw [nk c hc _ (by simp [layout.node.IDLE_SC]) fun _ => by simp [layout.node.IDLE_SC]]
      exact h.idleScOf c hc
    · rw [actW2]; rfl
    · have e : bL.curTime S2 = bL.curTime S1 :=
        cpuK _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
          (by simp [layout.node.CUR_TIME])
      rw [e]; exact h.time
    · rw [affA2 (tT t ht)]; exact h.aff t ht
    · obtain ⟨x, hx, e⟩ := h.tcb t ht
      obtain ⟨y, hy, c⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rw [scA2 (tT t ht), ← e]
      rcases c with rfl | ⟨rfl, rfl⟩ <;> rfl
    · obtain ⟨y, k, e, f⟩ := h.sc c hc
      refine ⟨y, k, (sck _ _ _).2 e, ?_⟩
      rw [scK c hc _ (by simp)]; exact f
  have rest : SchedRestA (L := bL) witZA S2 σ2 M1 := by
    have T := R.rest
    refine
      { rq := T.rq
        rqDom := T.rqDom
        rel := T.rel
        consumed := ?_
        repr := ?_
        curDom := ⟨T.curDom.1, ?_⟩
        domTime := ?_
        prio := fun t ht => ?_
        scMem := fun t ht h0 => ?_
        refillMax := fun c hc => ?_ }
    · rw [cpuK _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
        (by simp [layout.node.CONSUMED])]
      exact T.consumed
    · rw [cpuK _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM])]
      exact T.repr
    · rw [show bL.ksb S2 = KB from rfl, ksw_keep (by simp)]; exact T.curDom.2
    · rw [show bL.ksb S2 = KB from rfl, ksw_keep (by simp)]; exact T.domTime
    · obtain ⟨x, hx, d, dm, p⟩ := T.prio t ht
      obtain ⟨y, hy, c⟩ := kh_fwd hx
      have e : bL.mem S2 (domA t) = bL.mem S1 (domA t) := fld_hi (tT t ht) (by simp) (by simp)
      refine ⟨y, hy, ?_, e.trans dm, ?_⟩
      · rcases c with rfl | ⟨rfl, rfl⟩ <;> exact d
      · rw [prioA2 (tT t ht), p]
        rcases c with rfl | ⟨rfl, rfl⟩ <;> rfl
    · rw [scA2 (tT t ht)] at h0 ⊢; exact T.scMem t ht h0
    · obtain ⟨y, k, e, f⟩ := T.refillMax c hc
      refine ⟨y, k, (sck _ _ _).2 e, ?_⟩
      rw [scK c hc _ (by simp)]; exact f
  have scr : ScStateRelA bst witZA.C M1 S2 σ2 := by
    refine R.scr.frameW writes12 (fun b w f => ?_) scKh
    obtain ⟨c, hc, x, k, e, o1, o2⟩ := f
    have z : k + Fl4SpecA64.minSchedContextBits ≤ (H1).scBits c := by
      rw [← scBitsEq AR ar n J (cT c hc)]; exact J.scSize c hc x k e
    unfold WitW at w
    rcases scLoc (cT c hc) with l | l
    · have : 2 ^ (k + Fl4SpecA64.minSchedContextBits) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have : 2 ^ (k + Fl4SpecA64.minSchedContextBits) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [l.1, vSC] at o1 o2
      omega
  obtain ⟨⟨Q, Rq, q⟩, -⟩ := bxi2 AR ar n J
  have q0 : SchedQueuesInv bst (KTH).tcbs (bootCs 128) (KTH).omega (KTH) S1 witZA.Q witZA.R := by
    obtain ⟨⟨Q', R', q'⟩, -⟩ := J.sys.ent.bxi
    exact SchedQueuesInv.reCoreA q' (by rw [J.tcbs]; exact R.core)
  have core : SchedCoreA bst witZA.T witZA.Cs S2 witZA.Q witZA.R := by
    have c := (sqi2 AR ar n J q0).toCoreA
    rw [J.tcbs] at c
    exact c
  have run : RunQA σ2 := by
    refine ⟨fun d p t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, e⟩ := R.run.1 d p t ht
      obtain ⟨y, hy, c⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases c with rfl | ⟨rfl, rfl⟩ <;> exact e
    · rw [rl2] at ht; cases ht
  have inv : ScInvA M1 σ2 := by
    have I := R.inv
    refine
      { refills := fun p y k hy => I.refills p y k ((sck _ _ _).1 hy)
        rr := fun p y k hy => I.rr p y k ((sck _ _ _).1 hy)
        ntfnIdle := fun p x hx => I.ntfnIdle p x ((kh_obj (fun _ e => by cases e)).1 hx)
        ntfnIdleOf := fun p x hx => I.ntfnIdleOf p x ((kh_obj (fun _ e => by cases e)).1 hx)
        relSc := fun u hu => by rw [rl2] at hu; cases hu
        sorted := by rw [rl2]; exact List.Pairwise.nil
        back := fun u x p hx hs => ?_
        tcbScNotIdle := fun u x p hx hs => ?_ }
    · obtain ⟨x0, h0, c⟩ := kh_back hx
      have hs0 : x0.tcbSchedContext = some p := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hs
      obtain ⟨y, k, e, f⟩ := I.back u x0 p h0 hs0
      exact ⟨y, k, (sck _ _ _).2 e, f⟩
    · obtain ⟨x0, h0, c⟩ := kh_back hx
      have hs0 : x0.tcbSchedContext = some p := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hs
      exact I.tcbScNotIdle u x0 p h0 hs0
  have rd : RdA σ2 := by
    intro u x hx hc x' scp y k h1 h2 h3 h4 h5
    obtain ⟨x0, h0, c⟩ := kh_back hx
    have hc0 : inClassRSc x0.tcbState x0.tcbFault := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hc
    obtain ⟨x1, g0, c'⟩ := kh_back h1
    have hs0 : x1.tcbSchedContext = some scp := by rcases c' with rfl | ⟨rfl, rfl⟩ <;> exact h2
    exact J.sr.rd u x0 h0 hc0 x1 scp y k g0 hs0 ((sck _ _ _).1 h3) h4 (by
      change u ∉ ([] : List _)
      exact List.not_mem_nil)
  refine ⟨⟨sch, rest, scr, R.scp.of_kheap scKh, R.thT, R.place, R.csN, R.ksFit, ?_, core, ?_, run, ?_, ?_, inv,
    fun c hc => ?_, fun c hc => ?_⟩, rd⟩
  · rw [curW2]; exact rtT
  · rw [curW2, affA2 rtMem1, rt_affA1]; rfl
  · intro u hu; cases hu
  · change bL.cscW S2 ∈ _
    rw [cscW2]; exact scT
  · unfold scCoreA
    rw [scK c hc _ (by simp [layout.sc.CORE])]
    exact R.scCore c hc
  · by_cases e : c.val = 0
    · obtain rfl := c0 c e
      rw [nodeAt21, show bL.mem S2 (bL.nodeAt S1 0#u64 layout.node.CUR_SC) = bwv SCb from cscW2]
      exact scT
    · rw [nk c hc _ (by simp [layout.node.CUR_SC]) fun h => absurd h e]
      exact R.cscAll c hc

end rec

end

end Fl4ProofsA64.P3.Wit
