/-
P3 (aarch64, A64-P3 Stage 3, Lift 2): **CNode CancelBadgedSends at the record**.

* **`JStage3A.cancelBadged_stepA`**: `cancel_badged_sends` at a record state refines the spec's `cancel_badged_sends`;
  given the final `SysL` / `SymL` / `UserOK` / `J7A` (the decode's), `JStage3A` holds again at the new queues
  (`Stage3IpcGlueA`'s `of_ipcStepA`, the write facts of `P3/DelEpRecA` at the threads queued on the endpoint).
* **`JSyscallA.cancelBadgedA`**: `decode_invocation` on a CNode cap with label CancelBadgedSends naming a slot with a
  full-rights endpoint cap, at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`: the queued threads are local, `JStage3TA.onCore_single`).
New module.
-/
import Fl4ProofsA64.P3.Stage3CancelBodyA
import Fl4ProofsA64.P3.Stage3CancelLoopA
import Fl4ProofsA64.P3.DelEpRecA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3DelXSchedValidA
import Fl4ProofsA64.P3.CnodeCancelA
import Fl4ProofsA64.P3.CnodeTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

private theorem mapMx_presCA {α β : Type} (f : α → SMonad Unit β) (hf : ∀ x, SPresA (f x)) :
    ∀ l : List α, SPresA (NonDet.mapMx f l)
  | [] => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x) fun _ => mapMx_presCA f hf l

theorem removeAndRestartBadged_presA (t e : ObjRef) (b : Badge) :
    SPresA (removeAndRestartBadgedThread (Z := Unit) t e b) := by
  unfold removeAndRestartBadgedThread tcbEpDequeue restartThreadIfNoFault
  spres

/-- **The spec's badged cancel is a scheduler step.** -/
theorem cancelBadgedSends_presA (p : ObjRef) (b : Badge) : SPresA (cancelBadgedSends (Z := Unit) p b) := by
  unfold cancelBadgedSends
  refine PresR.bind SPresInst.pres fun ep => ?_
  split
  · exact PresR.bind (mapMx_presCA _ (fun t => removeAndRestartBadged_presA t p b) _) fun _ => SPresInst.pres
  · exact PresR.pure _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`cancel_badged_sends` at the record** (module docstring). -/
theorem JStage3A.cancelBadged_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ E) (b : U64) :
    endpoint.cancel_badged_sends st s p b ⦃ s' =>
      ∃ σ', ((), σ') ∈ (cancelBadgedSends (Z := Unit) (specPtr p) b.bv σ).1 ∧
        BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ RunVcpuInv st Z.T s' ∧
        (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
          J7A st (J7R2A st ar nA) Z H OS s' σ' m →
          ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar nA)) s' a σ' m) ⦄ := by
  have T := J.toTA sact noSwitch
  have hP := J.iplaced
  have hc := T.curCore_lt hCs
  have hH : H p = some .ep := J.utIpc.ep p hp
  let Q : Set U64 := {q | q ∈ Z.T ∧ ∃ z, σ.kheap (specPtr p) = some (.endpoint z) ∧ specPtr q ∈ z.epQueue}
  have hQ : Q ⊆ Z.T := fun _ h => h.1
  have hQb : ∀ q ∈ Q, q ∈ Z.T ∧ L.mem s (Notif.tBlockA q) = p := fun q ⟨ht, z, hz, hm⟩ =>
    ⟨ht, ((J.ep.at_ep hp hz).blocked hm).2⟩
  have hon : ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ Z.T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s := fun _ _ t ht _ => T.onCore_single hCs h1 ht
  have hQs : ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ Z.T, specPtr t ∈ z.epQueue → t ∈ Q :=
    fun z hz t ht hm => ⟨ht, z, hz, hm⟩
  have blk := endpoint.cancel_badged_sends.blkF s p b (BXI.blk J.sys.ent.bxi) hH
  refine WP.spec_mono (WP.spec_and blk (cancel_badged_relF (T.schedOpsEA (ar := ar) hc hmb hmax htu) T.schedFootEA
    hP.e s σ J.ep T.ipcSchedA hp b hon hQs)) ?_
  rintro s' ⟨⟨blk', -⟩, -, σ', h', E', SR', K, M, de, -⟩
  have wE : WritesIn st s s' (fun x => EpSigWA Rp Q p x ∨ MWrA (st := st) Z m σ s x) := K.fp
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := wE.mono fun _ h => T.epW_stepNA hp hQ h
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
        K.val ≠ 3592) → L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h1 h2 h3 =>
    wE.mem_eq (field_aligned (J.sr.core.tcbs t ht) h1 h2) (T.tcbWord_offEpA hp hQ ht h1 h3)
  -- `RunVcpuInv`: a thread running a VCPU is not queued
  have rv : RunVcpuInv st Z.T s' := fun t ht h0 => by
    have er : L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := by
      unfold runVcpuA
      exact tw t ht 3672#u64 (by simp) (by simp) (by simp)
    have hvm := J.runVcpu t ht (er ▸ h0)
    have tQ : t ∉ Q := fun ⟨_, z, hz, hm⟩ => by
      obtain ⟨xs, -, hxs, hB⟩ := (J.ep.at_ep hp hz).queue
      rw [hxs, List.mem_map] at hm
      obtain ⟨y, hy, ey⟩ := hm
      obtain rfl := specPtr_inj ey
      have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
      rcases (hB y hy).2 with h | h <;>
      · rw [hvm, h8] at h
        omega
    have hta := hP.e.tcb t ht
    have es : L.mem s' (Fl4ProofsA64.P1.stA t) = L.mem s (Fl4ProofsA64.P1.stA t) := by
      refine wE.mem_eq (a_st hta).1 ?_
      have htH : H t = some .tcb := by
        have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
        exact this
      have hfit := (J.sr.core.tcbs t ht).fits
      have offI : ¬ IpcObjWA N E Rp (Fl4ProofsA64.P1.stA t) :=
        T.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp)
          ⟨by rw [Endp.val_st hta]; omega, by rw [Endp.val_st hta]; simp only [HKind.bits]; omega⟩
      rintro (h | h)
      · rcases h with h | ⟨r, hr, e⟩ | ⟨u, hu, h⟩
        · refine offI (Or.inr (Or.inl ⟨p, hp, ?_⟩)); unfold EW at h; omega
        · refine offI (Or.inr (Or.inr ⟨r, hr, ?_⟩)); rw [e, Endp.rTcbA_val]; omega
        · have ne : u ≠ t := fun e => tQ (e ▸ hu)
          have := Endp.tcb_disj hP.e ht (hQ hu) ne
          have hua := hP.e.tcb u (hQ hu)
          rcases h with h | h
          · have : (Fl4ProofsA64.P1.stA t).val = u.val + 3328 := by rw [h, Endp.val_st hua]
            rw [Endp.val_st hta] at this
            omega
          · unfold TL at h
            rw [Endp.val_st hta] at h
            omega
      · rw [Fl4ProofsA64.P1.stA_eq] at h
        exact T.tcbWord_offMA ht (K := 3328#u64) (by simp) (by simp) h
    rw [es]; exact hvm
  refine ⟨σ', h', blk', rv, fun sysl symL userOK j7 => ?_⟩
  have F : SchedFrameA σ σ' := cancelBadgedSends_presA (specPtr p) b.bv σ ((), σ') h'
  obtain ⟨Q', R', H3⟩ := SR'
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := T.ntfn_epFr hp hQb wE K.keep E'
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.epFr K.keep fun r hr => ?_
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
    have one : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o o0 o1 o2
      have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine wE.mem_eq ?_ (T.reply_offEpA hp hQ hr (by omega) (by omega))
      show (wa r o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega) (by omega), one _ (by omega) (by omega) (by omega)⟩
  have kc : IpcKeepA σ σ' := by
    refine ⟨fun q x h => ?_, fun q y k h => ?_, fun q y' k' h => ?_⟩
    · obtain ⟨y, hy, c⟩ := K.keep.tcb h
      exact ⟨y, hy, c.fault, c.frame, c.buf, c.mcp, c.yld, c.flg⟩
    · rcases K.keep q with e | ⟨o, o', e1, e2, c⟩
      · exact ⟨y, k, e.trans h, rfl⟩
      · rw [h] at e1; cases e1
        obtain ⟨y', rfl, -, c2⟩ := c
        exact ⟨y', k, e2, c2⟩
    · rcases K.keep q with e | ⟨o, o', e1, e2, c⟩
      · exact ⟨y', k', e.symm.trans h, rfl⟩
      · rw [h] at e2; cases e2
        cases o <;> simp only [EpObjKeepA] at c
        case endpoint => obtain ⟨_, c⟩ := c; cases c
        case reply => obtain ⟨_, c, -⟩ := c; cases c
        case tcb => obtain ⟨_, c, -⟩ := c; cases c
        case schedContext y k =>
          obtain ⟨z, c, -, c2⟩ := c
          cases c
          exact ⟨y, _, e1, c2⟩
  have inv := K.inv m n ⟨J.sinv, J.sidle, sact⟩
  have bq : BlkQueuedA Z.T E N (L.mem s') σ' := by
    obtain ⟨y, hy, -⟩ := J.ep.ep p hp
    refine J.blkQ.finA M (fun t ht => ?_) (fun t ht => ?_) (fun y' hy' r hr => de y' hy' r hr) (fun y' q hn => ?_)
    · obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
      exact ⟨x, hx⟩
    · rw [Notif.tBlockA_eq]; exact tw t ht 3336#u64 (by simp) (by simp) (by simp)
    · rw [hy] at hn; cases hn
  have sv : SchedValidA σ' := by
    refine Sched.cancelBadgedSends_schedValid (specPtr p) b.bv σ ⟨J.schedValid, fun x hx => ?_⟩ ((), σ') h'
    refine Sched.BAs.ofBlockedV J.schedValid fun t ht y hy => ?_
    obtain ⟨xs, hQ', hxs, hB⟩ := (J.ep.at_ep hp hx).queue
    rw [hxs, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have code := (J.ep.at_tcb (hQ'.mem u hu) hy).st
    rcases (hB u hu).2 with h | h
    · obtain ⟨_, _, _, e⟩ := tsCode_three (code.symm.trans h)
      rw [e]; rfl
    · obtain ⟨_, _, e⟩ := tsCode_four (code.symm.trans h)
      rw [e]; rfl
  refine ⟨Q', R', ?_⟩
  exact J.of_ipcStepA (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) w F.1 F.2.1 (Sched.qk_of h') F.2.2 (fun _ _ => rfl)
    (BlkOK.bxi blk') sysl symL userOK j7 H3 E' ntfn reply kc
    (fun t ht O h h8 => tw t ht O (by omega) h8 (by omega))
    inv.sinv inv.sidle rv bq sv

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **CNode CancelBadgedSends at a syscall entry** (module docstring). -/
theorem JSyscallA.cancelBadgedA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl length buf index depth dest p b c0 cr cgs cg : U64} {blk call don : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .CNode c0 cr cgs cg)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.CNodeCancelBadgedSends) (hl2 : ¬ length < 2#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode c0 cr cgs cg) index depth = ok (.Ok dest))
    (hdc : capA st s dest = .Endpoint p b true true true true) (hdOS : dest ∈ OS) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok (), σ2) ∈ ((invokeCnode (Z := Unit)
        (.cancelBadgedSendsCall (.endpointCap (specPtr p) b.bv Fl4SpecA64.allRights))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      (Sched.BodyOKA σ2 m ∧ σ2.curThread = σ.curThread) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hp : p ∈ E := by
    have hH := (J.toJStage3A.slotCapTy hdOS).1.1.1
    rw [hdc] at hH
    exact J.ipcHeapCov.ep p (hH p b true true true true rfl)
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have sact : SActA σ1 :=
    { f1 := fun u h => by
        have : σ1.schedulerAction = σ.schedulerAction := rfl
        rw [this, J.act] at h; cases h
      f2 := ⟨{ xc with tcbState := .restart }, by rw [hσ1]; simp [stUpdA, setObjA], Or.inr (Or.inl rfl)⟩ }
  have noSw : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => J.noSwitch u
  have hdec : ∀ s2, (b = 0#u64 ∧ s2 = s1) ∨ (b ≠ 0#u64 ∧ endpoint.cancel_badged_sends st s1 p b = ok s2) →
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) := fun s2 h2 => by
    have n1 : ¬ lbl < fl4_abi.label.CNodeRevoke := by
      subst hlbl; have := lblA_revoke; have := lblA_cancel; scalar_tac
    have n2 : ¬ lbl > fl4_abi.label.CNodeRotate := by
      subst hlbl; have := lblA_cancel; have := lblA_rotate; scalar_tac
    have g1 : ¬ lbl ≥ fl4_abi.label.CNodeCopy := by
      subst hlbl; have := lblA_copy; have := lblA_cancel; scalar_tac
    have k1 : ¬ lbl = fl4_abi.label.CNodeRevoke := by
      subst hlbl; rw [u64_eq_iffA]; simp
    have k2 : ¬ lbl = fl4_abi.label.CNodeDelete := by
      subst hlbl; rw [u64_eq_iffA]; simp
    obtain ⟨o, ho, hoe, -⟩ := full_endpoint_relA (.Endpoint p b true true true true)
    obtain rfl : o = some (p, b) := (hoe p b).2 rfl
    rw [hcap, decodeCnode_programA, if_neg Bool.false_ne_true]
    unfold cnode.decode
    rw [if_neg n1, if_neg n2, if_neg hl2]
    simp only [cur_thread_ok, bind_ok, hi, hd, hres, core.result.Result.Insts.CoreOpsTry.branch]
    simp only [g1, k1, k2, ↓reduceIte, bind_ok]
    rw [if_pos hlbl]
    unfold cnode.decode_cancel_badged_sends
    simp only [cur_thread_ok, capA_eq, hdc, bind_ok, ho, uncurry_apply_pair, hst]
    rcases h2 with ⟨hb, e⟩ | ⟨hb, h2⟩
    · have bf : (b != 0#u64) = false := by simp [hb]
      simp only [bf, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, ← e]
    · have bt : (b != 0#u64) = true := by simpa using hb
      simp only [bt, h2, ↓reduceIte, bind_ok, uncurry_apply_pair]
  have fin : ∀ s2, (b = 0#u64 ∧ s2 = s1) ∨ (b ≠ 0#u64 ∧ endpoint.cancel_badged_sends st s1 p b = ok s2) →
      ∀ σX : Fl4SpecA64.State Unit, SysL st H Z.Cs OS ia ie s2 ∧ SymL st H Z.Cs s2 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 ∧ J7A st (J7R2A st ar hPl.ipa) Z H OS s2 σX m :=
    fun s2 h2 σX => by
    obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
      (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
      (by rw [hcap, hlbl]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
      (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) (hdec s2 h2) σX m
    exact ⟨sysl, symL, userOK, j7⟩
  by_cases hb : b = 0#u64
  · have h2 : (b = 0#u64 ∧ s1 = s1) ∨ (b ≠ 0#u64 ∧ endpoint.cancel_badged_sends st s1 p b = ok s1) :=
      Or.inl ⟨hb, rfl⟩
    refine ⟨xc, σ1, σ1, s1, hkc, rfl, hsp, ?_, hdec s1 h2, Sched.BodyOKA.ofRestart J hkc hσ1, Z.Q, Z.R, J1⟩
    subst hb
    show _ ∈ ((invokeCnode (Z := Unit) (.cancelBadgedSendsCall
      (.endpointCap (specPtr p) 0 Fl4SpecA64.allRights))).run σ1).1
    rw [invokeCnode_cancel_zeroA]; rfl
  · have hbv : b.bv ≠ 0 := by
      intro h; apply hb; apply UScalar.eq_of_val_eq
      have := congrArg BitVec.toNat h; simpa using this
    have body := J1.cancelBadged_stepA (ar := ar) sact noSw hCs h1 hmb hmax htu hp b
    obtain ⟨s2, eb, σ2, hm, -, -, K⟩ := exists_of_specA body
    have h2 : (b = 0#u64 ∧ s2 = s1) ∨ (b ≠ 0#u64 ∧ endpoint.cancel_badged_sends st s1 p b = ok s2) :=
      Or.inr ⟨hb, eb⟩
    obtain ⟨sysl, symL, userOK, j7⟩ := fin s2 h2 σ2
    obtain ⟨Q, Rl, J2⟩ := K sysl symL userOK j7
    have hm' : ((), σ2) ∈ (cancelBadgedSends (Z := Unit) (specPtr p) b.bv (stUpdA σ σ.curThread xc .restart)).1 := by
      rw [← hσ1]; exact hm
    refine ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, ?_, hdec s2 h2, Sched.BodyOKA.ofCancel J hkc hm', Q, Rl, J2⟩
    rw [invokeCnode_cancel_nzA _ _ hbv]
    exact liftE_memA hm

end

end

end Fl4ProofsA64.P3
