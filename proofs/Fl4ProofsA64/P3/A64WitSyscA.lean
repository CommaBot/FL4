/-
P3 (aarch64, A64-P3 non-vacuity witness, part 4): **`wit_syscallA`: `JSyscallA` is inhabited.**

The syscall-entry record `JSyscallA` at the post-`schedule` state `witS` (`P3/A64WitStA`) against `witSA` and `witZA`
(`P3/A64WitJA`), with J5 / J7 concrete (`J5A`, `J7A` at `J7R2A`), the heap `KtH (w1H …) {kt}` and the arch `w1Ar ar`
(as `w1_stage3_one`). Carried from `w1_stage3_one` across the nine changed words by `JStage3A.of_stepFinA`.

* `wit_syscallA`: the record, from the hypotheses of `w1_stage3_one` (`AR a bootHwA`, [S] `numNodes = 1`,
  `sl ≥ MIN_BUDGET`; `ar` an arbitrary arch).

Named premise: [S] `numNodes = 1`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRecA
import Fl4ProofsA64.P3.DelNtfnBufA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "σ1" => w1SUA KB IB 1 now mt sl uw
local notation "σ2" => witSAc c0 now mt sl uw
local notation "M1" => w1MA IB 1
local notation "KTH" => KtH (w1H KB IB 1) {bwv KTb}
local notation "OS1" => w1OS KB IB 1

/-! ## The thread relations -/

/-- The root TCB's words at the witness. -/
def witRtW (c0 : WitMsg) (o : Nat) : U64 :=
  if o = 256 then c0.x0 else if o = 264 then c0.x1 else if o = 272 then c0.x2 else
  if o = 280 then c0.x3 else if o = 288 then c0.x4 else if o = 296 then c0.x5 else if o = 304 then c0.x6 else if o = 528 then 4194300#u64 else rtW IB o

theorem wit_rtWords : TcbWordsA (bL.mem S2) (bwv RTb) (witRtW c0) := by
  intro x o ho _ hx
  rw [vRT] at hx
  by_cases hal : Aligned x
  swap
  · have hn : ¬ x.val % 8 = 0 := hal
    refine (BS.m_un _ hal).trans ?_
    unfold witRtW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (rtW_un (by omega)).symm
  have h1 : w1M KB IB 1 r now mt sl uw x = rtW IB o := w1M_rt lay1 ho hx
  rw [witSc_m hal]
  unfold witM witRtW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h1]
  have e : ∀ k : Nat, (x.val = RTb + k) = (o = k) := fun k => propext (by omega)
  simp only [e]

theorem wit_rtRegs (q : Fl4SpecA64.Register) :
    (witRtW c0 (256 + 8 * (regIdxA q).val)).bv = (witTcbA c0).tcbArch.tcbContext.userRegs q := by
  cases q <;> rfl

theorem rtAddr : TcbAddr (bwv RTb) := w1_tcbPlaced (kb := KB) (ib := IB) (nc := 1) lay1 _ rtMem1

/-- Every TCB's endpoint and notification relations at the witness. -/
theorem wit_tcbs : ∀ t ∈ (H1).tcbs, ∃ x, (σ2).kheap (specPtr t) = some (.tcb x) ∧
    TcbRelE ∅ (bL.mem S2) t x ∧ TcbRel1 (bL.mem S2) t x := by
  intro t ht
  rcases w1T lay1 ht with h | rfl
  · obtain ⟨c, hc, W⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 h
    obtain ⟨c', hc', rfl⟩ := bootT_of layA h
    have e : (σ2).kheap (specPtr (idleTA IB c')) =
        some (.tcb (idleTcbA (scRenA (bootMA IB 1) (idleSA IB c')))) :=
      (Function.update_of_ne (idle_ne_rtA layA lay1 hc') _ _).trans (w1KA_idle layA lay1 hc')
    have W2 : TcbWordsA (bL.mem S2) (idleTA IB c') (tcbW IB c) := fun x o ho h' hx => by
      refine (mem2 fun w => ?_).trans (W x o ho h' hx)
      unfold WitW at w
      rcases w1H_tcbs lay1 ht with ⟨k, hk, ek⟩ | ek
      · rw [ibv] at ek; omega
      · have := idleTA_val' layA hc'
        rw [ibv] at this; omega
    exact ⟨_, e, idle_relsA _ (w1_tcbPlaced (kb := KB) (ib := IB) (nc := 1) lay1 _ ht) W2⟩
  · exact ⟨_, kh_rt, tcbRels_of_wordsA rtAddr wit_rtWords rfl (Or.inl rfl) wit_rtRegs rfl rfl rfl rfl rfl⟩

/-! ## `of_stepFinA` keeping the queues -/

section generic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA}
  {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {k : Nat} {ar : machine.Arch A}
  {nA : U64} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  {f g : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}

/-- `JStage3A.of_stepFinA` for a step that only moves the current core's thread and SC ghosts. -/
theorem stage3_curA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ k (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ')
    (Qk : QKeepA σ σ') (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hcurOf : ∀ c, c ≠ m.curCore → f c = Z.curOf c)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with curOf := f, curScOf := g } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ') (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (bufCover : BufCover st Z.T Bf s' σ') (bufAl : UtBufAlA Z.T σ') (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ') (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ') (sinv : SInvXA σ' m k)
    (sidle : SIdleA σ' m k) (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with curOf := f, curScOf := g } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ k (J5A st)
      (J7A st (J7R2A st ar nA)) s' a σ' m :=
  J.of_stepFinA (Q := Z.Q) (Rl := Z.R) (curOf := f) (curScOf := g) w HS SSz Qk hum hcurOf bxi sysl symL userOK j7 sr ep
    ntfn reply bufCover bufAl idleNoFault mcp yieldRel sinv sidle runVcpu blkQ schedValid

end generic

/-! ## The record -/

section rec
variable {A : Type} {AR : A → HwRootA → Prop} {ar : machine.Arch A} {a : A} {n : U64}

variable
  (J : JStage3EntryA bst AR (w1ZA KB IB 1) (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
    (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv
    (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
    (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (w1S KB IB 1 r now mt sl uw) a
    (w1SUA KB IB 1 now mt sl uw) (w1MA IB 1))
include J

theorem wit_stage3A : JStage3A bst AR witZA KTH OS1 w1U (H1).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
    ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) S2 a σ2 M1 := by
  have tT : ∀ t ∈ (w1ZA KB IB 1).T, t ∈ (H1).tcbs := fun t ht => ht
  have cT : ∀ c ∈ (w1ZA KB IB 1).C, c ∈ (H1).scs := fun c hc => hc
  have sck : ∀ p y k, (σ2).kheap p = some (.schedContext y k) ↔ (σ1).kheap p = some (.schedContext y k) :=
    fun p y k => kh_obj (fun _ e => by cases e)
  have tk : ∀ t ∈ (w1ZA KB IB 1).T, ∀ K : U64, 552 ≤ K.val → K.val < 4096 →
      bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fun t ht K h1 h2 => fld_hi (tT t ht) h2 h1
  have hcurOf : ∀ k, k ≠ (M1).curCore → witZA.curOf k = (w1ZA KB IB 1).curOf k := fun k hk => curOfNe hk
  have userOK : Fl4ProofsA64.P1.UserOK bst (KTH).tcbs (w1ZA KB IB 1).Cs (KTH).omega (KTH) w1U S2 := fun b hb =>
    let ⟨o, h⟩ := J.sys.ent.user b hb
    ⟨o.ksb rfl, h⟩
  have ep : EpStateRel (w1ZA KB IB 1).T ∅ ∅ w1BfA (bL.mem S2) σ2 := by
    refine ⟨fun e h => absurd h (Set.notMem_empty _), fun e h => absurd h (Set.notMem_empty _), fun t ht => ?_,
      fun bp h k hk => ?_⟩
    · obtain ⟨x, hx, e, -⟩ := wit_tcbs (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) t (tT t ht)
      exact ⟨x, hx, e⟩
    · have B := J.ep.buf bp h k hk
      change bp ∈ ({(bwv IPb, specPtr (bwv IPb))} : Set (U64 × Fl4SpecA64.Word)) at h
      rw [Set.mem_singleton_iff] at h
      have e : bL.mem S2 (bufW bp.1 k) = bL.mem S1 (bufW bp.1 k) := by
        refine ks_keep (Or.inr (Or.inl ?_))
        rw [h, bufW_ipb hk]
        omega
      rw [e]; exact B
  have ntfn : NtfnStateRel ∅ (w1ZA KB IB 1).T (bL.mem S2) σ2 := by
    refine ⟨fun e h => absurd h (Set.notMem_empty _), fun t ht => ?_⟩
    obtain ⟨x, hx, -, e⟩ := wit_tcbs (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) t (tT t ht)
    exact ⟨x, hx, e⟩
  have reply : ReplyStackRelA (bL.mem S2) ∅ (w1ZA KB IB 1).C σ2 (scNameA M1) (fun _ => []) := by
    refine ⟨fun c hc => ?_, fun _ _ _ _ _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Set.notMem_empty _),
      fun _ h => absurd h (Set.notMem_empty _)⟩
    obtain ⟨⟨x, k, e, f⟩, -⟩ := J.reply.stackRel c hc
    exact ⟨⟨x, k, (sck _ _ _).2 e, f⟩, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have bufCover : BufCover bst (w1ZA KB IB 1).T w1BfA S2 σ2 := by
    refine Fl4ProofsA64.P3.BufCover.frameK J.bufCover (fun t ht => tk t ht _ (by simp) (by simp)) (fun t ht => ?_) (fun t ht => ?_)
      (fun p x hx => ?_)
    · have e : sbWordA t = slotIdx t layout.tcb.SLOT_BUFFER := by
        have z : layout.cte.SIZE = 32#u64 := by simp [layout.cte.SIZE]
        unfold sbWordA slotIdx; rw [z]
      have hy : IsSlotA (w1ZA KB IB 1).th (sbWordA t) := by
        rw [e]; exact isSlot_tcbA ((J.sr.thT t).2 ht) (by simp [layout.tcb.SLOT_BUFFER])
      have o := osk2 (cw := c0) J _ (J.j5.2.1 _ hy)
      unfold capA; rw [o.1, o.2.1]
    · obtain ⟨x, hx, -⟩ := J.ep.tcb t ht
      exact ⟨x, hx⟩
    · obtain ⟨y, hy, c⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases c with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have bufAl : UtBufAlA (w1ZA KB IB 1).T σ2 := fun t ht y hy => by
    obtain ⟨x, hx, c⟩ := kh_back hy
    have := J.bufAl t ht x hx
    rcases c with rfl | ⟨rfl, rfl⟩ <;> exact this
  have idle : IdleNoFaultA M1 σ2 := fun c hc => by
    obtain ⟨x, hx, f⟩ := J.idleNoFault c hc
    obtain ⟨y, hy, d⟩ := kh_fwd hx
    refine ⟨y, hy, ?_⟩
    rcases d with rfl | ⟨rfl, rfl⟩ <;> exact f
  have mcp : McpRelA (w1ZA KB IB 1).T M1 (bL.mem S2) σ2 :=
    J.mcp.congrA (fun t ht => ⟨tk t ht _ (by simp) (by simp), tk t ht _ (by simp) (by simp)⟩)
      (fun t ht x hx => by
        obtain ⟨y, hy, d⟩ := kh_fwd hx
        refine ⟨y, hy, ?_⟩
        rcases d with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩)
  have yr : YieldRelA (w1ZA KB IB 1).T (w1ZA KB IB 1).C M1 (bL.mem S2) σ2 := by
    have ye : ∀ t ∈ (w1ZA KB IB 1).T, bL.mem S2 (yieldA t) = bL.mem S1 (yieldA t) := fun t ht =>
      tk t ht _ (by simp) (by simp)
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hc y k h p hp => ?_⟩
    · obtain ⟨x, hx, f⟩ := J.yieldRel.tcb t ht
      obtain ⟨y, hy, d⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rw [ye t ht]
      rcases d with rfl | ⟨rfl, rfl⟩ <;> exact f
    · rw [ye t ht] at h ⊢
      obtain ⟨m, y, k, e, f⟩ := J.yieldRel.toSc t ht h
      exact ⟨m, y, k, (sck _ _ _).2 e, f⟩
    · obtain ⟨t, ht, e, f⟩ := J.yieldRel.frm c hc y k ((sck _ _ _).1 h) p hp
      exact ⟨t, ht, e, (ye t ht).trans f⟩
  have I := J.sinv
  have rq0 : ∀ d p, (σ2).readyQueues d p = [] := fun _ _ => rfl
  have rl0 : (σ2).releaseQueue = [] := rfl
  have sinv : SInvXA σ2 M1 1 := by
    refine
      { mc := I.mc
        view := I.view
        curTcb := ⟨_, kh_rt⟩
        idleTcb := ?_
        onlyIdle := fun t x h e => ?_
        idleSc := ?_
        curSc := ⟨_, _, (sck _ _ _).2 w1KA_sc⟩
        ctQ := fun _ d p h => by rw [rq0] at h; cases h
        idleQ := fun d p c _ h => by rw [rq0] at h; cases h
        rq := fun d p t h => by rw [rq0] at h; cases h
        rls := fun t h => by rw [rl0] at h; cases h
        rpos := fun p y k h => I.rpos p y k ((sck _ _ _).1 h)
        irqN := ?_
        zc := fun t x hx e hr => by rw [rl0] at hr; cases hr
        rlsRun := fun t h => by rw [rl0] at h; cases h
        curScReady := fun hne => absurd rfl hne
        faultSt := fun t x h hf => by
          obtain ⟨x0, h0, d⟩ := kh_back h
          rcases d with rfl | ⟨rfl, rfl⟩
          · exact I.faultSt _ _ h0 hf
          · exact I.faultSt t rootTcbA h0 hf }
    · obtain ⟨x, hx, e⟩ := I.idleTcb
      obtain ⟨y, hy, d⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e
    · obtain ⟨x0, h0, d⟩ := kh_back h
      refine I.onlyIdle t x0 h0 ?_
      rcases d with rfl | ⟨rfl, rfl⟩
      · exact e
      · cases e
    · obtain ⟨x, y, k, hx, e1, e2, e3⟩ := I.idleSc
      obtain ⟨x', hx', d⟩ := kh_fwd hx
      refine ⟨x', y, k, hx', ?_, (sck _ _ _).2 e2, e3⟩
      rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e1
    · exact SpecIrqA.of_eq (SpecIrqA.updTcbA (x' := witTcbA c0) I.irqN w1KA_rt rfl) rfl rfl
  have sidle : SIdleA σ2 M1 1 := by
    have D := J.sidle
    have ik : ∀ c < 1, (σ2).kheap ((M1).idleThreadOf c) = (σ1).kheap ((M1).idleThreadOf c) := fun c hc =>
      Function.update_of_ne (idle_ne_rtA layA lay1 hc) _ _
    refine
      { f3 := fun c hc => by rw [ik c hc]; exact D.f3 c hc
        f4 := fun y k h => D.f4 y k ((sck _ _ _).1 h)
        f5 := fun p y k h e => D.f5 p y k ((sck _ _ _).1 h) e
        f6 := D.f6.of_eq capAt_eq
        f7 := fun y k h => D.f7 y k ((sck _ _ _).1 h)
        idleSlot := fun c hc => (idleVtSameA (ik c hc) (D.idleSlot c hc) (D.idleBound c hc)).1
        idleBound := fun c hc => (idleVtSameA (ik c hc) (D.idleSlot c hc) (D.idleBound c hc)).2 }
  have runVcpu : RunVcpuInv bst (w1ZA KB IB 1).T S2 := fun t ht h => by
    have e : bL.mem S2 (runVcpuA t) = bL.mem S1 (runVcpuA t) := tk t ht _ (by simp) (by simp)
    rw [stA2 (tT t ht)]
    rw [e] at h
    exact J.runVcpu t ht h
  have blkQ : BlkQueuedA (w1ZA KB IB 1).T ∅ ∅ (bL.mem S2) σ2 := by
    refine ⟨fun t ht x hx e he => ?_, fun t ht x hx p he => ?_⟩
    · obtain ⟨x0, h0, d⟩ := kh_back hx
      have he0 : Fl4SpecA64.epBlocked x0.tcbState = some e := by
        rcases d with rfl | ⟨rfl, rfl⟩
        · exact he
        · cases he
      exact absurd (J.blkQ.ep t ht x0 h0 e he0).1 (Set.notMem_empty _)
    · obtain ⟨x0, h0, d⟩ := kh_back hx
      have he0 : x0.tcbState = .blockedOnNotification p := by
        rcases d with rfl | ⟨rfl, rfl⟩
        · exact he
        · cases he
      exact absurd (J.blkQ.ntfn t ht x0 h0 p he0).1 (Set.notMem_empty _)
  have act : ∀ p, ScActiveAtA σ1 p → ScActiveAtA σ2 p := fun p ⟨y, k, e, f⟩ => ⟨y, k, (sck _ _ _).2 e, f⟩
  have schedValid : SchedValidA σ2 := by
    refine ⟨fun d p t h => (by rw [rq0] at h; cases h), fun _ _ => ?_, fun t x c hx hb hs => ?_,
      fun t h => (by rw [rl0] at h; cases h)⟩
    · exact ⟨⟨witTcbA c0, specPtr (bwv SCb), kh_rt, rfl, _, _, (sck _ _ _).2 w1KA_sc, rfl⟩,
        by rw [rl0]; exact List.not_mem_nil⟩
    · obtain ⟨x0, h0, d⟩ := kh_back hx
      rcases d with rfl | ⟨rfl, rfl⟩
      · exact act _ (J.schedValid.blk t x c h0 hb hs)
      · simp [BlockedTsA, witTcbA, rootTcbA] at hb
  have h := stage3_curA (Z := w1ZA KB IB 1)
    (f := Function.update (w1ZA KB IB 1).curOf 0 (specPtr (bwv RTb)))
    (g := Function.update (w1ZA KB IB 1).curScOf 0 (specPtr (bwv SCb))) (s' := S2) (σ' := σ2) J.toJStage3A
    (wstep (cw := c0) J) specSched ssz qkeep rfl hcurOf (bxi2 (c0 := c0) AR ar n J) (sys2 (c0 := c0) AR ar n J).1 (sys2 (c0 := c0) AR ar n J).2 userOK (j72 (cw := c0) J)
    (sr2 J) ep ntfn reply bufCover bufAl idle mcp yr sinv sidle runVcpu blkQ schedValid
  exact h

theorem wit_syscallA_of (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) : JSyscallA bst AR witZA KTH OS1 w1U (H1).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
    ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) S2 a σ2 M1 := by
  have sck : ∀ p y k, (σ2).kheap p = some (.schedContext y k) ↔ (σ1).kheap p = some (.schedContext y k) :=
    fun p y k => kh_obj (fun _ e => by cases e)
  have rsc : ∀ y k, (σ2).kheap (σ2).curSc = some (.schedContext y k) → y = rootScA now sl := fun y k h => by
    have h' : (σ1).kheap (specPtr (bwv SCb)) = some (.schedContext y k) := (sck _ _ _).1 h
    have e : (σ1).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA now sl) 0) := w1KA_sc
    rw [e] at h'
    cases h'
    rfl
  have curInv : CurInvA σ2 :=
    { tcb := ⟨witTcbA c0, kh_rt, rfl, rfl⟩
      sc := ⟨_, _, (sck _ _ _).2 w1KA_sc⟩
      active := fun _ y k h => by rw [rsc y k h]; rfl
      notRel := List.not_mem_nil }
  have offOK : OffOKA σ2 := fun h => by
    change (0 : Fl4SpecA64.Word) < 0 at h
    exact absurd h (BitVec.lt_irrefl _)
  have offReady : OffReadyA σ2 := fun y k h => by
    rw [rsc y k h]
    change now.bv.toNat + (0 : Fl4SpecA64.Word).toNat ≤ now.bv.toNat
    simp
  have actIdle : ActIdleA σ2 := by
    refine ⟨fun t h => (by cases h), ?_⟩
    obtain ⟨x, hx, e1, e2, -⟩ := J.actIdle.2
    obtain ⟨y, hy, d⟩ := kh_fwd hx
    refine ⟨y, hy, ?_, ?_, List.not_mem_nil⟩
    · rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e1
    · rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e2
  have curScNotIdle : (σ2).curSc ≠ Fl4SpecA64.idleScPtr → Sched.NotIdleScA M1 (σ2).curSc := fun _ => by
    refine ⟨w1_sc_ne_idleA layA layK lay1, fun c hc e => ?_⟩
    have hc' : c < 1 := lt_of_lt_of_le hc (le_of_eq h1)
    have := congrArg UScalar.val (specPtr_inj (show specPtr (bwv SCb) = specPtr (idleSA IB c) from e))
    rw [vSC, idleSA_val layA hc', ibv] at this
    omega
  have sact : SActA σ2 := ⟨fun u h => (by cases h), witTcbA c0, kh_rt, Or.inl rfl⟩
  have J3 := wit_stage3A (c0 := c0) J
  refine
    { toJStage3EntryA :=
        { toJStage3A := J3
          curInv := curInv
          offOK := offOK
          offReady := offReady
          actIdle := actIdle
          curScNotIdle := curScNotIdle
          validTime := J.validTime
          sact := sact }
      act := rfl
      running := ?_
      curSc := fun _ => ?_
      cur := ?_ }
  · rw [curW2, stA2 rtMem1, rt_stA1]
    exact Or.inl (by simp [sched.TS_RUNNING])
  · rw [curW2, cscW2, scA2 rtMem1, rt_scA1]
  · rw [curW2, inqA2 rtMem1, scA2 rtMem1, rt_scA1]
    have e : bL.mem S1 (inqA (bwv RTb)) = 0#u64 :=
      (rt_word (o := 3592#u64) (k := 3592) (by simp) (by omega)).trans (by simp [rtW])
    rw [e]
    refine ⟨by apply UScalar.eq_of_val_eq; simp, fun h => ?_⟩
    have := congrArg UScalar.val h
    rw [vSC] at this
    simp at this

end rec

/-- **`JSyscallA` is inhabited** (module docstring). -/
theorem wit_syscallA {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A} (r now mt sl : U64)
    (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    JSyscallA bst AR witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n))
      (witSc c0 r now mt sl uw) a (witSAc c0 now mt sl uw) (w1MA IB 1) :=
  wit_syscallA_of (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr) h1

end

end Fl4ProofsA64.P3.Wit
