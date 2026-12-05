/-
P3 (aarch64, A64-P3 Stage 3, line e5c): **the record across `cancel_ipc` of a reply-blocked thread** (case (B) of
`take_reply`'s cancel), with a switch possibly pending (`JStage3BA`).

* `JStage3BA.cancel_p1A`: A64 P1's facts across `cancel_ipc` of any thread: `BlkOK`, `KeepT` (the word frame: every TCB word
  but the state / fault of the thread and the `Ep` links, the notification `SC` words, the SCs' reply words kept or
  cleared) and the footprint `FootD`.
* `JStage3BA.cancelReply_recA`: the record at the successor (the reply stacks shrink: `stack'`), the spec outcome
  (`SPairA.cancelReply`), the write set `SchedStepNWA` (`cancel_ipc_replyA` at an empty buffer set, as `suspend_stepA`),
  and the frames the arms need.

[S] the thread is reply-blocked, is not the current thread, and its reply is tracked and points back. [P] `ArchTotal`
premises of `JStage3BA.schedOpsA` (`hCs`, `hmb`, `hmax`, `htu`). No new named premise. New module.
-/
import Fl4ProofsA64.P3.DelSuspendA
import Fl4ProofsA64.P3.Stage3CancelReplyPA
import Fl4ProofsA64.P3.Stage3SigBoundRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **A64 P1's facts across `cancel_ipc`** (module docstring). -/
theorem JStage3BA.cancel_p1A {ar : machine.Arch A} {J5 J7 : JSlotA S} [J7PpA st J7]
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {i : U64} (hiT : i ∈ H.tcbs) :
    ipc.cancel_ipc st ar s a i ⦃ r =>
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ∧
      KeepT st H.tcbs Z.Cs H.replies H.scs H.ntfns i s r.1 ∧
      Fl4ProofsA64.P1.K8.FootD st H.tcbs Z.Cs H.frame H.scs H.scBits (EH H) s r.1 ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, -, hS, hSg⟩ := J.blkA
  have hX := J.blkA.2.2.1
  refine WP.spec_mono (WP.spec_and (J.cancelRecv_blkA (ar := ar) hiT)
    (WP.spec_and (ipc.cancel_ipc.all s a i Q R h0 hiT hB hX hSg.sub)
      (Fl4ProofsA64.P1.K8.ipc.cancel_ipc.kw8 s a i h0 hiT hX.1 hSg.sub (fun hs => by
        obtain ⟨h1, h2⟩ := hX.2.1.reply i hiT hs
        exact ⟨h1, h2, hX.2.1.next _ h1, hX.2.1.prev _ h1⟩) (fun hs h0' => (hX.2.1.recv i hiT hs h0').1)))) ?_
  rintro ⟨s1, a1⟩ ⟨b, ⟨-, -, -, -, -, -, k1, -⟩, f⟩
  exact ⟨b, k1, Fl4ProofsA64.P1.K8.Foot.d f⟩

set_option maxHeartbeats 4000000 in
/-- **The record across `cancel_ipc` of a reply-blocked thread** (module docstring). -/
theorem JStage3BA.cancelReply_recA {ar : machine.Arch A}
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ Rp) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply (specPtr r)) {xr : Fl4SpecA64.Reply}
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (hne : specPtr t ≠ σ.curThread)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a t ⦃ out =>
      out.2 = a ∧ ∃ σ' stack' x' Q Rl,
        cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        JStage3BA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
          (J7A st (J7R2A st ar nA)) out.1 a σ' m ∧
        WritesIn st s out.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        SchedFrameA σ σ' ∧ QKeepA σ σ' ∧ σ'.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr t → (∀ y n, σ.kheap q ≠ some (.schedContext y n)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ'.kheap q = σ.kheap q) ∧ σ' = { σ with kheap := σ'.kheap } ∧
        (∃ z, σ'.kheap (specPtr r) = some (.reply z) ∧ z.replyTcb = none) ∧ (∀ c, ∀ q ∈ stack' c, q ∈ stack c) ∧
        CancelKeepA σ σ' ∧ KeepT st H.tcbs Z.Cs H.replies H.scs H.ntfns t s out.1 ⦄ := by
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hc := J.curCore_lt hCs
  have hP := J.iplaced
  have hx := J.ep.at_tcb ht hk
  have hst5 : L.mem s (Fl4ProofsA64.P1.stA t) = sched.TS_BLOCKED_ON_REPLY := by
    refine UScalar.eq_of_val_eq ?_
    have := hx.st
    rw [hs] at this
    exact this.trans (by unfold sched.TS_BLOCKED_ON_REPLY; rfl)
  have RV : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
  have hrv0 : L.mem s (runVcpuA t) = 0#u64 := by
    by_contra hne0
    have hR := RV t htH hne0
    rw [hst5] at hR
    exact absurd hR (by unfold sched.TS_BLOCKED_ON_REPLY sched.TS_RUNNING_VM; decide)
  have hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
    nodeAt_aligned (J.sr.core.nodes _ J.sr.sch.cpuCs) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION])
  -- the placement at an empty buffer set (the cancel writes no buffer word)
  have PE0 : EPlaced Z.T E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    { hP.e with
      balign := fun _ ⟨_, h, _⟩ => h.elim
      bt := fun _ ⟨_, h, _⟩ => h.elim
      be := fun _ ⟨_, h, _⟩ => h.elim
      br := fun _ ⟨_, h, _⟩ => h.elim
      binj := fun _ h => h.elim }
  have hP0 : IPlacedA N Z.T E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    ⟨hP.n, PE0, hP.ne, hP.nr, fun _ _ _ ⟨_, h, _⟩ => h.elim⟩
  have P0' : IpcSchedPlacementA Z.th N E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    ⟨J.ipcPlace.notification, J.ipcPlace.endpoint, J.ipcPlace.reply, fun _ ⟨_, h, _⟩ => h.elim⟩
  have HE0 : EpStateRel Z.T E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) (L.mem s) σ :=
    ⟨J.ep.ep, J.ep.reply, J.ep.tcb, fun _ h => h.elim⟩
  have hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ) := cancelScheduleA_of_placement J.ipcPlace
  have ops := J.schedOpsA (ar := ar) hc hmb hmax htu
  have ops0 := ipcSchedOpsA (st := st) (ar := ar) (κ := κ) hP0 P0' hc hmb hmax htu
  have cov := J.scCov.reply (specPtr r)
  refine WP.spec_mono (WP.spec_and
    (cancel_ipc_replyA hSched ops.2.2.1 hP J.ipcPlace s a σ J.ipcSchedA J.ntfn J.ep J.reply ht hr hk hs hkr hback cov
      J.scNZ hAct)
    (WP.spec_and
      (cancel_ipc_replyA hSched ops0.2.2.1 hP0 P0' s a σ J.ipcSchedA J.ntfn HE0 J.reply ht hr hk hs hkr hback cov
        J.scNZ hAct)
      (J.cancel_p1A (ar := ar) htH))) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha, σ1, stk', hc1, RN1, H1, HE1, HS1, hiso, w1, K1, y, hy, hin⟩,
    ⟨-, σ0, -, hc0, -, -, -, -, -, w0, -, -, -, -⟩, blk, k1, f1⟩
  dsimp only at ha RN1 H1 HE1 HS1 hiso w1 K1 w0 blk k1 f1 ⊢
  have e0 : σ0 = σ1 := by
    have := hc0.symm.trans hc1
    simpa using congrArg Prod.fst this
  subst e0
  have hmem : ((), σ0) ∈ (cancelIpc (Z := Unit) (specPtr t) σ).1 := by rw [hc1]; exact Set.mem_singleton _
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    w0.mono fun b hb => (cancelReplyW_stepNA J.sr.toSchedSRN hP0 hb).resolve_right fun ⟨_, h, _⟩ => h.elim
  have kb : L.ksb s' = L.ksb s := w.1
  have F : SchedFrameA σ σ0 := cancelIpc_presA (specPtr t) σ ((), σ0) hmem
  have Qk : QKeepA σ σ0 := Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) hmem
  have SK : SStepA σ σ0 := cancelIpc_sstepA (specPtr t) σ ((), σ0) hmem
  have inv := SPairA.cancelReply ⟨J.sinv, J.sidle⟩ hk hs hne hmem
  obtain ⟨Q', R', H3⟩ := H1
  have ent := J.ent_stepNWA w blk
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q' R' := by
    obtain ⟨Q0, R0, h0'⟩ := blk.1
    exact SchedQueuesInv.reQA h0' (by rw [J.tcbs]; exact H3.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0' := J.poolOff i
    rw [vspace.asid_table.eq] at h0' ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e0 : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e0]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0' hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      K.val ≠ 3328 → K.val ≠ 3376 → L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 h4 h5 h6 =>
    k1.fld u (by rw [J.tcbs]; exact hu) K h1 h2 h3 h4 (fun _ => ⟨h5, h6⟩)
  -- the reply stacks, total
  classical
  obtain ⟨stk, estk⟩ : ∃ f : U64 → List U64, f = fun c => if c ∈ Z.C then stk' c else [] := ⟨_, rfl⟩
  have eC : ∀ c ∈ Z.C, stk c = stk' c := fun c hc => by rw [estk]; exact if_pos hc
  have rs : ReplyStackRelA (L.mem s') Rp Z.C σ0 (scNameA m) stk :=
    { stackRel := fun c hc => by rw [eC c hc]; exact HS1.stackRel c hc
      unique := fun c hc c' hc' r h h' => by
        rw [eC c hc] at h; rw [eC c' hc'] at h'; exact HS1.unique c hc c' hc' r h h'
      owner := fun r hr x hx p => (HS1.owner r hr x hx p).trans
        (exists_congr fun c => and_congr_right fun hc => by rw [eC c hc])
      detached := fun r hr h => by
        have h' : ∀ c ∈ Z.C, r ∉ stk' c := fun c hc => by rw [← eC c hc]; exact h c hc
        obtain ⟨a, b, d⟩ := HS1.detached r hr h'
        refine ⟨a, fun ne => ?_, fun ne => ?_⟩
        · obtain ⟨m1, m2, m3⟩ := b ne
          exact ⟨m1, fun c hc => by rw [eC c hc]; exact m2 c hc, m3⟩
        · obtain ⟨m1, m2, m3⟩ := d ne
          exact ⟨m1, fun c hc => by rw [eC c hc]; exact m2 c hc, m3⟩ }
  have hsub : ∀ c, ∀ r ∈ stk c, r ∈ stack c := fun c r hr' => by
    by_cases hc : c ∈ Z.C
    · exact SK.stackSubA J.reply rs c hc r hr'
    · rw [estk] at hr'
      simp only [if_neg hc] at hr'
      cases hr'
  have bufAl : UtBufAlA Z.T σ0 := SK.utBufAlA J.bufAl fun u hu => by
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
    exact ⟨x0, hx0⟩
  have idle : IdleNoFaultA m σ0 := SK.idleNoFaultA J.idleNoFault
  have scCov : ScCovA Z.C m σ0 := fun q y k h => by
    obtain ⟨y', hy'⟩ := F.2.1 q y k h
    exact J.scCov q y' k hy'
  have mcp : McpRelA Z.T m (L.mem s') σ0 :=
    J.mcp.congrA (fun u hu => ⟨tw u hu 3440#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      tw u hu 3456#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩) fun u hu x0 hx0 => by
        obtain ⟨y2, h2, e⟩ := K1.tcb _ x0 hx0
        exact ⟨y2, h2, by rw [e], by rw [e]⟩
  have ye : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) := fun u hu => by
    unfold yieldA; exact tw u hu 3472#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ0 := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y2 k h2 p hp => ?_⟩
    · obtain ⟨y1, hy1, e0⟩ := J.yieldRel.tcb u hu
      obtain ⟨y3, h3, e⟩ := K1.tcb _ y1 hy1
      exact ⟨y3, h3, by rw [ye u hu, e]; exact e0⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, y1, k, hy1, e0⟩ := J.yieldRel.toSc u hu h
      obtain ⟨y3, h3, e⟩ := K1.sc _ y1 k hy1
      exact ⟨hC, y3, k, h3, by rw [e]; exact e0⟩
    · obtain ⟨x0, h0⟩ := F.2.1 _ y2 k h2
      obtain ⟨y3, h3, e⟩ := K1.sc _ x0 k h0
      rw [h2] at h3
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj h3)
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc x0 k h0 p (by rw [e] at hp; exact hp)
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have rv : RunVcpuInv st H.tcbs s' := RV.keepT k1 (Or.inr hrv0)
  have buf : BufCover st Z.T Bf s' σ0 := J.bufCover_susA w f1 SK
  have KB : BlkOthA (specPtr t) σ σ0 :=
    cancelIpc_blkOthA hk (fun e' h => by rw [hs] at h; cases h) (fun n' h => by rw [hs] at h; cases h) hmem
  have bq : BlkQueuedA Z.T E N (L.mem s') σ0 := J.blkQ_susA ⟨y, hy, hin⟩ KB HE1 RN1
  have oth : Fl4ProofsA64.P1.OthF st H.tcbs t s s' := fun u hu hut K h1 h2 h3 h4 h5 h6 =>
    k1.fld u hu K h1 h2 h5 h6 (fun e => absurd e hut)
  have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stk sc, RBlk st s' q :=
    J.vr_susA blk hk KB oth hsub (fun sc hc q h hq => by
      have e : q = r := specPtr_inj (by injection hs.symm.trans hq with e; exact e.symm)
      have h' : q ∈ stk' sc := by rw [← eC sc hc]; exact h
      exact hiso.1 sc hc (e ▸ h')) rs HE1
  have j := J.j57_stepNWA w σ0
  have J' := JStage3BA.of_schedWrN (blkQ := bq) J (hsub := hsub) (stack' := stk) (Q := Q') (Rl := R')
    (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s') (a' := a) (σ' := σ0) w F.1 F.2.1 Qk F.2.2 J.j.1.ar
    (fun _ _ => rfl) bufAl ent sq poolOff H3 scCov HE1 RN1 rs buf idle mcp yr inv.1.sinv inv.1.sidle (J.tcbs ▸ rv) hvr j.1 j.2
  exact ⟨ha, σ0, stk, y, Q', R', hc1, J', w, F, Qk, hy, hin, inv.2.1, inv.2.2.1, inv.2.2.2, hsub, K1, k1⟩

end

end

end Fl4ProofsA64.P3
