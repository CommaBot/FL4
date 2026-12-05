/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB SetFlags at the record**.

* **`flagReply_reply1A`**: SetFlags' inline reply (`x2`, badge, message info, `Running`) is `vspace.reply1` of the new
  word (`x2` and the badge are written in the other order).
* **`setFlags_specA`**: the spec's `invokeFl4Tcb setFlags` when the target need not release the FPU.
* **`JSyscallA.setFlagsA`**: `decode_invocation` on a Thread cap with the SetFlags label at a syscall entry: the
  caller's `Restart`, the target's flags word `[t + 3456]`, the FPU release call, then `replyOneMidA`.

Named premises:
* [J] `hfl`: the target's flags word is the spec's `tcbFlags`. **Missing record fact**: the A64 record has no relation
  for `[t + 3456]`; the conclusion re-establishes it for the target.
* [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [P] `hX : StoreExt st` (the two reply writes
  commute); [P] `hrel` (the architecture's FPU release call), `hk : TcbArchKeepsA ar AR`.
* [S] `h1` (`numNodes = 1`, the remote stall); [S] `howner` (with `FPU_DISABLED` set, the target does not own the
  FPU; the spec's owner hand-over is not lifted).

The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3ReplyMidA
import Fl4ProofsA64.P3.Stage3TcbFpuA
import Fl4ProofsA64.P3.TcbInvokeFlagsA
import Fl4ProofsA64.P3.ScConsumeOpA
import Fl4ProofsA64.P1.FastFault
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec's TCB with the flags word `w`. -/
def flagsTcbA (y : Tcb) (w : Word) : Tcb := { y with tcbFlags := wordToTcbFlags w }

/-- **The spec's SetFlags** (module docstring). -/
theorem setFlags_specA {σ : State Unit} {t : ObjRef} {y : Tcb} (hk : σ.kheap t = some (.tcb y))
    {old clear set : Word} (hold : wordToTcbFlags old = y.tcbFlags)
    (howner : fl4TcbFlagsWord old clear set &&& 1 ≠ 0 → σ.archState.armCurrentFpuOwner ≠ some t) :
    (.ok [fl4TcbFlagsWord old clear set], updKSc σ t (.tcb (flagsTcbA y (fl4TcbFlagsWord old clear set)))) ∈
      ((invokeFl4Tcb (.setFlags t clear set)).run σ).1 := by
  set w := fl4TcbFlagsWord old clear set with hw
  set σ' := updKSc σ t (.tcb (flagsTcbA y w)) with hσ'
  have hget : (y.tcbFlags, σ) ∈ (threadGet (Z := Unit) Tcb.tcbFlags t σ).1 := by
    rw [threadGet_eqSc _ hk]; exact rfl
  have hset : ((), σ') ∈ (Fl4SpecA64.setFlags (Z := Unit) t (wordToTcbFlags w) σ).1 := by
    unfold Fl4SpecA64.setFlags threadSet
    refine ⟨(y, σ), ?_, ?_⟩
    · rw [Notif.getTcb_eq hk]; exact rfl
    · change ((), σ') ∈ (setObject (Z := Unit) t (.tcb (flagsTcbA y w)) σ).1
      rw [setObject_eqSc (o' := .tcb (flagsTcbA y w)) hk rfl]; exact rfl
  have hrel : ((), σ') ∈ (Fl4Spec.NonDet.when (w &&& 1 ≠ 0) (fpuRelease (Z := Unit) t) σ').1 := by
    unfold Fl4Spec.NonDet.when
    split
    · rename_i h
      have h' : ¬ σ'.archState.armCurrentFpuOwner = some t := howner h
      unfold fpuRelease
      rw [nd_gets_bindA]
      show ((), σ') ∈ (Fl4Spec.NonDet.when (σ'.archState.armCurrentFpuOwner = some t) (switchLocalFpuOwner none) σ').1
      unfold Fl4Spec.NonDet.when
      rw [if_neg h']
      exact rfl
    · exact rfl
  apply mem_liftED
  refine mem_bind_ndD (x := (y.tcbFlags, σ)) hget ?_
  refine mem_bind_ndD (x := (old, σ)) ⟨hold, rfl⟩ ?_
  refine mem_bind_ndD (x := ((), σ')) hset ?_
  refine mem_bind_ndD (x := ((), σ')) hrel ?_
  exact rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **SetFlags' inline reply is `vspace.reply1`** (module docstring). -/
theorem flagReply_reply1A (hX : StoreExt st) (s2 : S) {ct v : U64} (hct : TcbAddr ct) (call : Bool) :
    ((if call then do
        let _ ← msg.lookup_ipc_buffer st s2 true ct
        ok (tcbFlagReplyA st s2 ct v)
      else ok s2) >>= fun s3 => sched.set_thread_state st s3 ct sched.TS_RUNNING) =
      vspace.reply1 st s2 ct call v := by
  unfold vspace.reply1
  cases call
  · rfl
  · simp only [↓reduceIte]
    obtain ⟨buf, hbuf, -⟩ := spec_existsA (P0.msg.lookup_ipc_buffer.p0 st s2 true ct L.total)
    have hB : layout.reg.BADGE.val < 37 := by unfold layout.reg.BADGE layout.reg.X0; decide
    have h2 : layout.reg.X2.val < 37 := by unfold layout.reg.X2; decide
    have hm : msg.set_mr st (L.wr s2 (Endp.regA ct layout.reg.BADGE) 0#u64) ct buf 0#u64 v =
        ok (1#u64, L.wr (L.wr s2 (Endp.regA ct layout.reg.BADGE) 0#u64) (Endp.regA ct layout.reg.X2) v) := by
      rw [Endp.set_mr_reg _ _ _ _ _ (by decide)]
      have hr : Endp.regIdxA (Endp.mrIdx (0#u64 : U64).val) = layout.reg.X2 := by
        show Endp.regIdxA (Endp.mrIdx 0) = _
        unfold Endp.mrIdx Endp.regIdxA layout.reg.X2
        rfl
      rw [hr]
      rfl
    have hword : msginfo.MessageInfo.to_word ⟨0#u64, 0#u64, 0#u64, 1#u64⟩ = ok 1#u64 := by
      apply eq_of_spec_fd
      refine WP.spec_mono (Endp.to_word_specA 0#u64 1#u64 (by decide)) fun x hx => ?_
      apply UScalar.eq_of_val_eq
      simp only [messageInfoToData, BitVec.zero_and, BitVec.zero_shiftLeft, BitVec.zero_or] at hx
      exact congrArg BitVec.toNat hx
    have hmi (q : S) : msg.set_msg_info st q ct ⟨0#u64, 0#u64, 0#u64, 1#u64⟩ =
        ok (L.wr q (Endp.regA ct layout.reg.MSG_INFO) 1#u64) := by
      unfold msg.set_msg_info
      rw [hword, bind_ok, Endp.set_reg_eqA]
    have vB := Endp.regA_val hct hB
    have v2 := Endp.regA_val hct h2
    have aB : Aligned (Endp.regA ct layout.reg.BADGE) := by
      have := hct.align; unfold Aligned; omega
    have a2 : Aligned (Endp.regA ct layout.reg.X2) := by
      have := hct.align; unfold Aligned; omega
    have ne : Endp.regA ct layout.reg.BADGE ≠ Endp.regA ct layout.reg.X2 := by
      intro e
      have := congrArg UScalar.val e
      rw [vB, v2] at this
      have b0 : layout.reg.BADGE.val = 0 := by unfold layout.reg.BADGE layout.reg.X0; rfl
      have b2 : layout.reg.X2.val = 2 := by unfold layout.reg.X2; rfl
      omega
    have ew : tcbFlagReplyA st s2 ct v = L.wr (L.wr (L.wr s2 (Endp.regA ct layout.reg.BADGE) 0#u64)
        (Endp.regA ct layout.reg.X2) v) (Endp.regA ct layout.reg.MSG_INFO) 1#u64 := by
      unfold tcbFlagReplyA
      rw [wr_comm hX s2 v 0#u64 a2 aB ne.symm]
    rw [hbuf]
    simp only [bind_ok, Endp.set_reg_eqA, hm, uncurry_apply_pair, msginfo.MessageInfo.new, hmi, ew]
    exact bind_tc_ok _ _

set_option maxHeartbeats 4000000 in
/-- **TCB SetFlags at a syscall entry** (module docstring). -/
theorem JSyscallA.setFlagsA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1) (hX : StoreExt st)
    {slot lbl len buf t clear set : U64} {a' : A} {blk call don : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetFlags) (hlen : ¬ len < 2#u64)
    (hclear : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok clear)
    (hset : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok set)
    (hfl : ∀ y, σ.kheap (specPtr t) = some (.tcb y) → wordToTcbFlags (L.mem s (tTflA t)).bv = y.tcbFlags)
    (hrel : (if (fl4TcbFlagsWord (L.mem s (tTflA t)).bv clear.bv set.bv &&& 1 ≠ 0) then ar.fpu_release a t
      else ok a) = ok a')
    (hk : TcbArchKeepsA ar AR)
    (howner : fl4TcbFlagsWord (L.mem s (tTflA t)).bv clear.bv set.bv &&& 1 ≠ 0 →
      σ.archState.armCurrentFpuOwner ≠ some (specPtr t)) :
    ∃ xc σ1 σ2 d σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok d, σ2) ∈ ((invokeFl4Tcb (.setFlags (specPtr t) clear.bv set.bv)).run σ1).1 ∧
      σ2.curThread = σ.curThread ∧
      ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, a') ∧
      (∀ y, σ2.kheap (specPtr t) = some (.tcb y) → wordToTcbFlags (L.mem s3 (tTflA t)).bv = y.tcbFlags) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a' σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  -- the entry: restart, the target, the stall
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have sact1 : SActA σ1 :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA,
      Function.update_self], Or.inr (Or.inl rfl)⟩⟩
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  set c0 := L.curW s with hc0
  have hcZ : c0 ∈ Z.T := J.sr.curT
  have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
  have farA : ∀ u : U64, TcbAddr u → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem s1 (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 h3 => mem_wr_ne' sA (field_aligned hu h1 h2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hca hu (by simp) h1 (fun _ => by simpa using Ne.symm h3))
  have hcur1 : L.curW s1 = c0 := specPtr_inj (J1.j.1.sch.curThread.symm.trans ct)
  -- the flags word
  have efl : L.mem s1 (tTflA t) = L.mem s (tTflA t) := by
    unfold tTflA; exact farA t hta 3456#u64 (by simp) (by simp) (by simp)
  set old := L.mem s (tTflA t) with hold
  set nw : U64 := ⟨fl4TcbFlagsWord old.bv clear.bv set.bv⟩ with hnw
  set s2 := L.wr s1 (tTflA t) nw with hs2
  have htf := f0_tflA J1.iplaced.e.tcb ht
  have w2 : WritesIn st s1 s2 (fun b => b = tTflA t) := writesIn_wr htf.1
  have tcbW : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3456 →
      L.mem s2 (wa u K) = L.mem s1 (wa u K) := by
    intro u hu K k1 k2 k3
    have hua : TcbAddr u := J1.sr.core.tcbs u hu
    refine w2.mem_eq (field_aligned hua k1 k2) fun hb => ?_
    exact field_ne hua hta k1 (by simp) (fun _ => by simpa using k3) hb
  -- the spec step
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have hyfl : wordToTcbFlags old.bv = y.tcbFlags := by
    by_cases e : specPtr t = σ.curThread
    · have h0 : σ1.kheap (specPtr t) = some (.tcb { xc with tcbState := .restart }) := by
        rw [e]; simp only [hσ1, stUpdA, setObjA, Function.update_self]
      rw [hy] at h0; cases h0
      exact hfl xc (e ▸ hkc)
    · have h0 : σ1.kheap (specPtr t) = σ.kheap (specPtr t) := by
        simp only [hσ1, stUpdA, setObjA, Function.update_of_ne e]
      exact hfl y (h0 ▸ hy)
  set σu := updKSc σ1 (specPtr t) (.tcb (flagsTcbA y (fl4TcbFlagsWord old.bv clear.bv set.bv))) with hσu
  have hspec := setFlags_specA (clear := clear.bv) (set := set.bv) hy hyfl (fun h => howner h)
  rw [← hσu] at hspec
  have key : ∀ q, σu.kheap q = if q = specPtr t then
      some (.tcb (flagsTcbA y (fl4TcbFlagsWord old.bv clear.bv set.bv))) else σ1.kheap q := by
    intro q
    simp only [hσu, updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ1.kheap q = some o → (∀ z, o ≠ .tcb z) → σu.kheap q = some o := fun q o h n1 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σu.kheap q = some o → (∀ z, o ≠ .tcb z) → σ1.kheap q = some o := fun q o h n1 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ1.kheap q = some (.tcb z) → ∃ v, σu.kheap q = some (.tcb v) ∧
      v = { z with tcbFlags := v.tcbFlags } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨_, by rw [key, if_pos e], rfl⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q v, σu.kheap q = some (.tcb v) → ∃ z, σ1.kheap q = some (.tcb z) ∧
      v = { z with tcbFlags := v.tcbFlags } := by
    intro q v h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · exact ⟨v, h, rfl⟩
  have hP := J1.iplaced
  have hT : TcbPlaced Z.T := hP.e.tcb
  have Fb : SchedFrameA σ1 σu := SchedFrameA.upd_tcb hy ⟨rfl, rfl, rfl⟩
  have wb : WritesIn st s1 s2 (SchedStepNWA (st := st) N E Rp Z m σ1 s1) :=
    w2.mono fun b hb => hb ▸ htf.2.stepN hT
  have Kb : IpcKeepFA σ1 σu :=
    ⟨fun p x h => by
        obtain ⟨v, hv, e⟩ := fwdT p x h
        exact ⟨v, hv, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩,
      fun p z k h => ⟨z, k, keepO p _ h (fun _ e => by cases e), rfl⟩,
      fun p z k h => ⟨z, k, backO p _ h (fun _ e => by cases e), rfl⟩⟩
  have srM : SchedSRA st Z m κ s2 σu := by
    refine J1.sr.stable w2 (fun b hb => f0WordOffReadA J1.sr.toSchedSRN (hb ▸ htf.2)) ?_ ?_
    · refine
        { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          act := rfl
          rq := rfl
          rel := rfl
          sc := fun q x k h => (keepO q _ h (fun _ e => by cases e)).trans h.symm
          tcb := fun q x h => by
            obtain ⟨v, hv, e⟩ := fwdT q x h
            exact ⟨v, hv, by rw [e]; try rfl, by rw [e]; try rfl, by rw [e]; try rfl⟩
          scBack := fun q x k h => (backO q _ h (fun _ e => by cases e)).trans h.symm
          tcbBack := fun q v h => by
            obtain ⟨z, hz, -⟩ := bwdT q v h
            exact ⟨z, hz⟩
          ntfnBack := fun q z h => ⟨z, backO q _ h (fun _ e => by cases e), rfl⟩ }
    · intro q x z hx hz
      obtain ⟨v, hv, e⟩ := fwdT q x hx
      rw [hz] at hv
      cases hv
      refine Or.inl ⟨by rw [e], fun h => ?_⟩
      rw [e] at h
      exact h
  have off : ∀ b : U64, b.val ≠ t.val + 3456 → Aligned b → L.mem s2 b = L.mem s1 b := fun b h hb =>
    w2.mem_eq hb fun c => h (by
      rw [c]; unfold tTflA; rw [Notif.tfield_val hta (by simp)]; simp)
  have feE : FootEq Z.T E Rp Bf (L.mem s1) (L.mem s2) := by
    intro b hb hf
    refine off b (fun h => ?_) hb
    have inT : t.val ≤ b.val ∧ b.val < t.val + 4096 := by omega
    rcases hf with ⟨e, he, h1⟩ | ⟨r, hr, h1⟩ | ⟨u, hu, h1⟩ | h1
    · have := hP.e.et e he t ht; omega
    · have := hP.e.rt r hr t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      rcases h1 with h1 | h1
      · unfold Endp.TF TOffN at h1
        omega
      · unfold TL at h1
        omega
    · have := hP.e.bt _ h1 t ht; omega
  have kvE : Endp.KView σ1 σu := by
    refine ⟨fun q z h => keepO q _ h (fun _ e => by cases e), fun q z h => ⟨z, keepO q _ h (fun _ e => by cases e), rfl⟩,
      fun q z h => ?_, rfl⟩
    obtain ⟨v, hv, e⟩ := fwdT q z h
    exact ⟨v, hv, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩
  have epM : EpStateRel Z.T E Rp Bf (L.mem s2) σu := J1.ep.frame hP.e feE kvE
  have feN : Notif.FootEq N Z.T (L.mem s1) (L.mem s2) := by
    intro b hb hf
    refine off b (fun h => ?_) hb
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h1⟩
    · have := hP.n.disj q hq t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      have hv : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨ b.val = u.val + 3448 ∨
          b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rw [h1] <;>
          simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
            Notif.prevEp_eq] <;>
          rw [Notif.tfield_val hua] <;> simp
      omega
  have kvN : Notif.KView σ1 σu := by
    refine ⟨fun q z h => keepO q _ h (fun _ e => by cases e), fun q z h => ?_⟩
    obtain ⟨v, hv, e⟩ := fwdT q z h
    exact ⟨v, hv, by rw [e]; try rfl, by rw [e]; try rfl, by rw [e]; try rfl⟩
  have ntM : NtfnStateRel N Z.T (L.mem s2) σu := J1.ntfn.frame hP.n feN kvN
  have rpM : ReplyStackRelA (L.mem s2) Rp Z.C σu (scNameA m) stack := by
    refine J1.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have hdis := hP.e.rt r hr t ht
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s2 (wa r O) = L.mem s1 (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact off _ (by omega) (by unfold Aligned; rw [hv]; omega)
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have mcpM : McpRelA Z.T m (L.mem s2) σu := fun u hu => by
    obtain ⟨z, hz, e, ef⟩ := J1.mcp u hu
    obtain ⟨v, hv, ev⟩ := fwdT _ z hz
    refine ⟨v, hv, ?_, fun g => ?_⟩
    · rw [ev]
      unfold mcpA at e ⊢
      rw [tcbW u hu _ (by simp) (by simp) (by simp)]
      exact e
    · by_cases eu : u = t
      · subst eu
        rw [key, if_pos rfl] at hv
        cases hv
        show wordToTcbFlags (L.mem s2 (tTflA u)).bv = wordToTcbFlags (fl4TcbFlagsWord old.bv clear.bv set.bv)
        rw [hs2, rd_wr_eq htf.1]
      · have hne : specPtr u ≠ specPtr t := fun h => eu (specPtr_inj h)
        rw [key, if_neg hne, hz] at hv
        cases hv
        refine (ef g).keep ?_ rfl
        have hua : TcbAddr u := J1.sr.core.tcbs u hu
        refine w2.mem_eq (field_aligned hua (by simp) (by simp)) fun hb => ?_
        exact field_ne hua hta (by simp) (by simp) (fun h => absurd h eu) hb
  have ye : ∀ u ∈ Z.T, L.mem s2 (yieldA u) = L.mem s1 (yieldA u) := fun u hu => by
    unfold yieldA; exact tcbW u hu _ (by simp) (by simp) (by simp)
  have yM : YieldRelA Z.T Z.C m (L.mem s2) σu := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c' hc' z k h p hp => ?_⟩
    · obtain ⟨z, hz, e⟩ := J1.yieldRel.tcb u hu
      obtain ⟨v, hv, ev⟩ := fwdT _ z hz
      exact ⟨v, hv, by rw [ev, ye u hu]; exact e⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, z, k, hz, e⟩ := J1.yieldRel.toSc u hu h
      exact ⟨hC, z, k, keepO _ _ hz (fun _ e => by cases e), e⟩
    · obtain ⟨u, hu, e1, e2⟩ := J1.yieldRel.frm c' hc' z k (backO _ _ h (fun _ e => by cases e)) p hp
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have sinvM : SInvXA σu m n := by
    refine J1.sinv.of_fr
      { tcb := fun q x h => by
          obtain ⟨v, hv, e⟩ := fwdT q x h
          exact ⟨v, hv, by rw [e], by rw [e], by rw [e]⟩
        tcb' := fun q v h => by
          obtain ⟨z, hz, e⟩ := bwdT q v h
          exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩
        sc := fun q z k => ⟨fun h => backO q _ h (fun _ e => by cases e), fun h => keepO q _ h (fun _ e => by cases e)⟩
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl, time := rfl, cons := rfl } ?_
    exact J1.sinv.irqN.updTcbA hy rfl
  have sidleM : SIdleA σu m n :=
    { f3 := fun c hc => by
        obtain ⟨x, hx, hs⟩ := J1.sidle.f3 c hc
        obtain ⟨v, hv, e⟩ := fwdT _ x hx
        exact ⟨v, hv, by rw [e]; exact hs⟩
      f4 := fun z k h => J1.sidle.f4 z k (backO _ _ h (fun _ e => by cases e))
      f5 := fun q z k h => J1.sidle.f5 q z k (backO _ _ h (fun _ e => by cases e))
      f6 := J1.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr t
        · rw [key, if_pos e, e, hy]
          rfl
        · rw [key, if_neg e]
      f7 := fun y k h => J1.sidle.f7 y k (backO _ _ h (fun _ e => by cases e))
      idleSlot := fun c hc => by
        have h0 := J1.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0
      idleBound := fun c hc => by
        have h0 := J1.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0 }
  have rvM : RunVcpuInv st Z.T s2 := fun u hu h0 => by
    have e1 : L.mem s2 (runVcpuA u) = L.mem s1 (runVcpuA u) := by
      unfold runVcpuA
      exact tcbW u hu 3672#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem s2 (Fl4ProofsA64.P1.stA u) = L.mem s1 (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tcbW u hu 3328#u64 (by simp) (by simp) (by simp)
    rw [e2]; exact J1.runVcpu u hu (e1 ▸ h0)
  have bqM : BlkQueuedA Z.T E N (L.mem s2) σu := by
    refine J1.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => ?_) (fun q z h => keepO q _ h (fun _ e => by cases e))
      (fun q z h => keepO q _ h (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact tcbW u hu 3336#u64 (by simp) (by simp) (by simp)
    · obtain ⟨z, hz, e⟩ := bwdT _ x' h
      exact Or.inr ⟨z, hz, by rw [e]⟩
  have svM : SchedValidA σu := J1.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e))
    (fun u x h => by
      obtain ⟨v, hv, e⟩ := fwdT u x h
      exact ⟨v, hv, by rw [e]⟩)
    (fun u v h => by
      obtain ⟨z, hz, e⟩ := bwdT u v h
      exact ⟨z, hz, by rw [e], by rw [e]⟩)
  have blkM : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
    have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact (plainW_all (v := nw) (BXI.blk J1.sys.ent.bxi) htT (K := 3456#u64) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)).1
  -- the current thread's facts at the mid state
  have hcurU : L.curW s2 = c0 := by
    have e1 := srM.sch.curThread
    have e0 : σu.curThread = specPtr c0 := J1.j.1.sch.curThread.trans (congrArg specPtr hcur1)
    exact specPtr_inj (e1.symm.trans e0)
  have tw2 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3456 →
      L.mem s2 (wa c0 K) = L.mem s (wa c0 K) :=
    fun K h1 h2 h3 h4 => (tcbW c0 hcZ K h1 h2 h4).trans (farA c0 hca K h1 h2 h3)
  have h10 : σ1.kheap σ1.curThread = some (.tcb { xc with tcbState := .restart }) := by
    simp only [hσ1, stUpdA, setObjA, Function.update_self]
  obtain ⟨xu, hxu, exu⟩ := fwdT _ _ h10
  have hx1 : σu.kheap σu.curThread = some (.tcb xu) := hxu
  have hsc : L.mem s (scA c0) ≠ 0#u64 := RS.cur.2.1
  set w := L.mem s (scA c0) with hw
  have hscU : L.mem s2 (scA c0) = w := tw2 3464#u64 (by simp) (by simp) (by simp) (by simp)
  have hiqU : L.mem s2 (inqA c0) = L.mem s (inqA c0) := tw2 3592#u64 (by simp) (by simp) (by simp) (by simp)
  have hwC : w ∈ Z.C := J.j.1.rest.scMem c0 hcZ hsc
  have hscx : xc.tcbSchedContext = some (scRenA m w) := by
    obtain ⟨z, hz, -, hsx⟩ := J.j.1.sch.tcb c0 hcZ
    rw [← ct, hkc] at hz; cases hz
    rw [hsx]; unfold optScA; rw [← hw, if_neg hsc]
  have hpos : ∃ z k, σu.kheap (scRenA m w) = some (.schedContext z k) ∧ 0 < z.scRefillMax := by
    have hbx := J.sys.ent.bxi
    obtain ⟨-, -, -, -, hS⟩ := hbx
    have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
    have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 RS.cur.2.2
    obtain ⟨z, k, ez, ezr⟩ := J.j.1.rest.refillMax w hwC
    have e3 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e3] at hrm
    have hp0 : 0 < z.scRefillMax := by
      rw [ezr]; exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
    have ez1 : σ1.kheap (scRenA m w) = some (.schedContext z k) := by
      simp only [hσ1, stUpdA, setObjA]
      rw [Function.update_of_ne (fun e => by rw [e, hkc] at ez; cases ez)]; exact ez
    exact ⟨z, k, keepO _ _ ez1 (fun _ e => by cases e), hp0⟩
  have hrq : σu.curThread ∉ σu.releaseQueue := by
    show σ.curThread ∉ σ.releaseQueue
    rw [ct, J.j.1.rest.rel]; intro hm
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
    have e' : q = c0 := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact hcZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  -- the program
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have hnwA : ((L.mem s1 (tTflA t) &&& ~~~clear) ||| (set &&& fl4_abi.consts.tcb_flag.MASK)) = nw := by
    apply UScalar.eq_of_val_eq
    rw [efl]
    exact congrArg BitVec.toNat (tcbFlagsWord_eqA _ _ _)
  have hbit : ((nw &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64) = true ↔
      fl4TcbFlagsWord old.bv clear.bv set.bv &&& 1 ≠ 0 := by
    have e1 : fl4_abi.consts.tcb_flag.FPU_DISABLED = 1#u64 := by
      unfold fl4_abi.consts.tcb_flag.FPU_DISABLED; rfl
    rw [e1, bne_iff_ne, Ne, Ne, UScalar.eq_equiv_bv_eq]
    rfl
  have harch : (if ((nw &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64) = true then ar.fpu_release a t else ok a) =
      ok a' := by
    by_cases h : fl4TcbFlagsWord old.bv clear.bv set.bv &&& 1 ≠ 0
    · rw [if_pos (hbit.2 h)]; rwa [if_pos h] at hrel
    · rw [if_neg (fun c => h (hbit.1 c))]; rwa [if_neg h] at hrel
  have hprog : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      (do let s4 ← vspace.reply1 st s2 c0 call nw; ok (core.result.Result.Ok (), s4, a')) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    have q := tcbSetFlags_exactA (st := st) (ar := ar) (ctx := ⟨len, buf, call, slot, extra⟩) (a' := a')
      hstall hlen hr hclear hset (by rw [hnwA]; exact harch)
    dsimp only at q
    rw [q, efl, ← hnw, ← hs2, ← hc0, ← flagReply_reply1A hX s2 hca call]
    obtain ⟨b0, hb0, -⟩ := spec_existsA (P0.msg.lookup_ipc_buffer.p0 st s2 true c0 L.total)
    cases call <;> simp only [hb0, bind_tc_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]
  -- the reply
  have Qb : QKeepA σ1 σu := QKeepA.ofBwd fun q o h => by
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb y, by rw [e]; exact hy, QObjA.ofTcb rfl⟩
    · exact ⟨o, h, QObjA.refl o⟩
  have R := J1.replyOneMidA (Q0 := Z.Q) (R0 := Z.R) wb Fb Kb Qb
    (fun u hu O h h8 => tcbW u hu O (by omega) h8 (by omega)) srM epM ntM rpM mcpM yM sinvM sidleM rvM bqM svM blkM
    srM.sch.curThread hx1 (by rw [exu]) (by rw [hcurU, hscU]; exact hsc) (by rw [hcurU, hscU]; exact RS.cur.2.2)
    (by rw [hcurU, hiqU]; exact RS.cur.1) hrq (by rw [hcurU, hscU]; exact hwC)
    (by rw [hcurU, hscU, exu]; exact hscx) (by rw [hcurU, hscU]; exact hpos) call nw
    (fun s' h2 σX => by
      have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (core.result.Result.Ok (), s', a') := by rw [hprog, ← hcurU, h2, bind_ok]
      obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  rw [hcurU] at R
  obtain ⟨s3, e3, σ3, hrun, hsh, Q, Rl, J2⟩ := exists_of_specA R
  have har : AR a' Z.hw := by
    have h0 : AR a Z.hw := J.toJStage3A.j.1.ar
    by_cases h : fl4TcbFlagsWord old.bv clear.bv set.bv &&& 1 ≠ 0
    · have q := hk.fpu_release a Z.hw t h0
      rw [if_pos h] at hrel
      rw [hrel, WP.spec_ok] at q
      exact q
    · rw [if_neg h] at hrel
      have : a = a' := ok_inj_ff hrel
      exact this ▸ h0
  -- the flags word at the end
  have hlast : ∀ z, σu.kheap (specPtr t) = some (.tcb z) → wordToTcbFlags (L.mem s3 (tTflA t)).bv = z.tcbFlags := by
    intro z hz
    rw [key, if_pos rfl] at hz
    cases hz
    have e : L.mem s3 (tTflA t) = nw := by
      have hk2 : σu.kheap (specPtr c0) = some (.tcb xu) := by
        rw [← hcurU, ← srM.sch.curThread]; exact hx1
      have V : TcbIpcViewsA st Z m κ N E Rp Bf stack s2 σu := ⟨⟨Z.Q, Z.R, srM⟩, ntM, epM, rpM, mcpM, yM⟩
      obtain ⟨sr2, er, -, wr2⟩ := reply1_regs_viewsA J1.iplaced J1.ipcPlace V hcZ hk2 call nw
      have PE := J1.iplaced
      have hbx := BlkOK.bxi blkM
      obtain ⟨-, -, -, -, hS⟩ := hbx
      obtain ⟨Q0', R0', q⟩ := blkM.1
      have hct : c0 ∈ H.tcbs := by rw [J.tcbs]; exact hcZ
      have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
      have hrm : L.rmax s2 w ≠ 0#u64 := (hS.act w hwH).1 RS.cur.2.2
      have hmΩ : maxA w ∈ H.omega := hS.sub _ (hS.all _ hwH).2.1
      have hma : Aligned (maxA w) := (q.omega _ hmΩ).1
      have far : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 256 → K.val ≠ 264 → K.val ≠ 272 →
          L.mem sr2 (wa c0 K) = L.mem s2 (wa c0 K) := by
        intro K h1 h2 h3 h4 h5
        refine wr2.mem_eq (field_aligned hca h1 h2) fun h => ?_
        rcases h with h | h | h
        · exact field_ne hca hca h1 (by simp) (fun _ => by simpa using h3) h
        · exact field_ne hca hca h1 (by simp) (fun _ => by simpa using h4) h
        · exact field_ne hca hca h1 (by simp) (fun _ => by simpa using h5) h
      have hsc2 : L.mem sr2 (scA c0) = w := (far 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans hscU
      have hiq2 : (L.mem sr2 (inqA c0) &&& sched.Q_RELEASE) = 0#u64 := by
        have h := (far 3592#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans hiqU
        show (L.mem sr2 (wa c0 3592#u64) &&& sched.Q_RELEASE) = 0#u64
        rw [h]; exact RS.cur.1
      have hrm2 : L.rmax sr2 w ≠ 0#u64 := by
        show L.mem sr2 (maxA w) ≠ 0#u64
        rw [wr2.mem_eq hma fun h => ?_]
        · exact hrm
        rcases h with h | h | h <;>
          exact out_ne_field (q.omega _ hmΩ) hct hca (by simp) (congrArg UScalar.val h.symm)
      have hmx : stA c0 ≠ maxA w := fun h =>
        out_ne_field (q.omega _ hmΩ) hct hca (K := 3328#u64) (by simp)
          (by rw [← stA_eq]; exact congrArg UScalar.val h)
      have eRun : sched.set_thread_state st sr2 c0 sched.TS_RUNNING = ok (L.wr sr2 (stA c0) sched.TS_RUNNING) :=
        set_thread_state_run_wrA hca (by rw [hsc2]; exact hsc) (by rw [hsc2]; exact hrm2) hiq2
          (by rw [hsc2]; exact hma) (by rw [hsc2]; exact hmx)
      have es3 : s3 = L.wr sr2 (stA c0) sched.TS_RUNNING := by
        have eProg : vspace.reply1 st s2 c0 call nw = ok (L.wr sr2 (stA c0) sched.TS_RUNNING) := by
          unfold vspace.reply1
          rw [er, bind_ok, eRun]
        exact ok_inj_ff (e3.symm.trans eProg)
      have vfl : (tTflA t).val = t.val + 3456 := by
        unfold tTflA; rw [Notif.tfield_val hta (by simp)]; simp
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : c0.val % 4096 = 0 := hca.align
      have n1 : stA c0 ≠ tTflA t := fun h => by
        have := congrArg UScalar.val h
        rw [stA_eq, Notif.tfield_val hca (by simp), vfl] at this
        simp at this; omega
      have n2 : ¬ ScConsumedRegsA c0 (tTflA t) := by
        intro h
        have key : ∀ i : U64, i.val < 37 → tTflA t ≠ Endp.regA c0 i := fun i hi h => by
          have := congrArg UScalar.val h
          rw [Endp.regA_val hca hi, vfl] at this
          omega
        rcases h with h | h | h
        · refine absurd h (fun h => ?_)
          have := congrArg UScalar.val h
          rw [Notif.tfield_val hca (by simp), vfl] at this
          simp at this; omega
        · have := congrArg UScalar.val h
          rw [Notif.tfield_val hca (by simp), vfl] at this
          simp at this; omega
        · have := congrArg UScalar.val h
          rw [Notif.tfield_val hca (by simp), vfl] at this
          simp at this; omega
      rw [es3, mem_wr_ne' sA htf.1 n1, wr2.mem_eq htf.1 n2, hs2]
      exact L.mem_wr_same htf.1
    rw [e]
    rfl
  refine ⟨xc, σ1, σu, [nw.bv], σ3, s3, hkc, rfl, hsp, hspec, rfl, hrun, ?_, hlast, Q, Rl,
    { J2 with j := ⟨{ J2.j.1 with ar := har }, J2.j.2⟩ }, Sched.BodyEndA.ofTcbReply J hkc hy hσu hsh⟩
  rw [hprog, e3, bind_ok]

end

end

end Fl4ProofsA64.P3
