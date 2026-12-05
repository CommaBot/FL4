/-
P3 (aarch64, A64-P3 setipcbuf): **step lemmas of the SetIPCBuffer ≠ 0 arm** (`Stage3LiftTcbBufNzA`).

* **`JStage3A.p1StepSyA`**: `JStage3A.p1StepA` with the `SysL ∧ SymL` at the post state given (not from a `DMD` step).
* **`JSyscallA.sysDelBufSetA`**: the `SysL ∧ SymL` after the caller's restart, the delete of slot 2 and the word write
  `[t + 3512] := v` (`DelR` chain, as `tcb.install_buffer.sysL`).
* **`tcbStillValidFr_keptA`**: after the delete, `still_valid` of the derived (unmapped) copy of a source Frame cap holds
  exactly when the source still holds that Frame cap and the invoked slot still holds the thread's cap.
* **`tcbInstallBuffer_skipA`**: `install_buffer` when `still_valid` fails.
* **`setIpcBufG_invokeErrA`** / **`setIpcBufG_invokeA`**: the spec's `fl4InvokeTcb (.threadControlCaps .. (some (ptr, some
  (newCap, src))))` from the outcome of its `cap_delete` (Preempted), and from the outcome `σm` of its two
  `check_cap_at`s and `cap_insert` at the state after the `threadSet`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbDelGA
import Fl4ProofsA64.P3.Stage3LiftTcbBufA
import Fl4ProofsA64.P3.Stage3LiftTcbTimeoutNnA
import Fl4ProofsA64.P3.Stage3CapInsertBufA
import Fl4ProofsA64.P3.Stage3P1StepA
import Fl4ProofsA64.P3.TcbInvokeBufferCheckA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s s' : S} {a : A} {σ : State Unit} {m : McState}

/-- **`JStage3A.p1StepA` with `SysL ∧ SymL` given** (module docstring). -/
theorem JStage3A.p1StepSyA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
    (SY : SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s')
    {Ac' : Set U64} (hb : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s' ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) Z H OS s' σ' m' := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have kb : L.ksb s' = L.ksb s := w.1
  have osk : OSKeep st OS s s' := J.osKeep_stepNA w
  have notAs : ∀ b, SchedStepNWA (st := st) N E Rp Z m σ s b → ¬ AsW (L.ksb s) b := by
    rintro b hb ⟨o, o1, o2, -, rfl⟩
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepNA (by omega) (by omega) hb
  have hvk : ArmVsK st H OS Z.V s s' := ArmVsK.ofW w fun Ub' Pt' hvr _ b hb hv => by
    rcases hv with hv | hv
    · exact J.vsr_offStepNA hvr (Or.inl hv) (notAs b hb) hb
    · exact notAs b hb hv
  obtain ⟨arm, tk⟩ := ArmQIAt.ofWK W.vr w notAs osk SY hb hvk.toVs
  have Fx := S1aStepFix.ofKeep ⟨arm, tk.toDel, hvk, osk⟩ W.vr W.fu W.vcc W.col W.df W.r2 W.sep W.hiK
  have pn : PoolNamed st OS s' := PoolNamed.ofTab kb tk.2 osk W.pn
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := id Fx
    exact schedPage_ptA R' W.sp
  refine ⟨J.sys.ent.user.ksb kb, BlkOK.bxi hb, fun σ' m' => ?_⟩
  exact J7A.of_stepFixedA Fx W.vr kb W.al W.vu pn hsp
    (fun b hb o ho => by rw [kb]; exact W.ks b hb o ho) (J7R2K.of_stepFixedA (σ' := σ') (m := m') Fx W.ktK)

variable {Clock : A → Fl4SpecA64.MachineState → Prop}

/-- **`SysL ∧ SymL` after the caller's restart, the delete of slot 2 of `t` and the write `[t + 3512] := v`**
(module docstring). -/
theorem JSyscallA.sysDelBufSetA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {t : U64} (hcap : capA st s slot = .Thread t)
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a)) {s1 : S}
    (hr : tcb.restart_caller st s = ok s1) {sd : S} {ad : A}
    (hdel : cdt.delete st ar s1 a (slotIdx t layout.tcb.SLOT_BUFFER) true = ok (.Ok (), sd, ad))
    (v : U64) (hv : v.val % 1024 = 0) :
    SysL st H Z.Cs OS ia ie (L.wr sd (wa t 3512#u64) v) ∧ SymL st H Z.Cs (L.wr sd (wa t 3512#u64) v) := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra := by
    have := J.decPreA hsl hext
    rwa [hcap] at this
  have P := J.toJStage3A.sysPlace hext hsl hcov
  have st1 := (WP.spec_ok _).1 (hstall ▸ smp.remote_tcb_stall.delS hA D I a t)
  have R1 := (WP.spec_ok _).1 (hr ▸ tcb.restart_caller.delR I D P J.sys.sysl J.symL st1.1.1 st1.1.2 st1.2.1 st1.2.2)
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hx := R1.2.slot I ht (show layout.tcb.SLOT_BUFFER.val < 7 by simp [layout.tcb.SLOT_BUFFER])
  have R2 := (WP.spec_ok _).1 (hdel ▸ cdt.delete.delR (a := a) I R1.2 hx)
  have R3 := obj.Tcb.set_ipc_buffer.delR I R2 ht hv
  rw [eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_ipc_buffer.wr sd t v), WP.spec_ok] at R3
  exact ⟨R3.1.sys, R3.1.sym⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **After the delete, `still_valid` of the derived copy of a source Frame cap** (module docstring). -/
theorem tcbStillValidFr_keptA (s : S) (target slot src : U64) (hsrc : src ≠ 0#u64)
    (ptr rights asid va : U64) (size : capability.FrameSize) (mp ep : Bool)
    (hl : capA st s src = .Frame ptr size rights false mp ep asid va ∨ capA st s src = .Null ∨ HomeZA st s src)
    (hi : capA st s slot = .Thread target ∨ capA st s slot = .Null ∨ HomeZA st s slot) :
    tcb.still_valid st s target slot (.Frame ptr size rights false false false 0#u64 0#u64) src =
      ok (decide (capA st s src = .Frame ptr size rights false mp ep asid va ∧ capA st s slot = .Thread target)) := by
  have hn : obj.Slot.is_null src = ok false := by
    unfold obj.Slot.is_null; rw [decide_eq_false hsrc]
  have key : objects.same_object_as (.Thread target) (capA st s slot) =
      ok (decide (capA st s slot = .Thread target)) := by
    rcases hi with e | e | ⟨zt, n, e⟩ <;> rw [e] <;> simp [objects.same_object_as, objects.same_region_as]
  have hsame : objects.same_object_as (.Frame ptr size rights false false false 0#u64 0#u64) (capA st s src) =
      ok (decide (capA st s src = .Frame ptr size rights false mp ep asid va)) := by
    rcases hl with e | e | ⟨zt, n, e⟩ <;> rw [e] <;> simp [objects.same_object_as, objects.same_region_as]
    all_goals (cases size <;> first | rfl | simp [capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq] | (unfold capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq; simp) | (simp [capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq, capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq.eq_1]; rfl))
  rw [tcbStillValid_liveA s target slot src _ (capA st s src) hn (capA_eq s src), capA_eq s slot, hsame]
  simp only [bind_ok, decide_eq_true_eq]
  by_cases hg : capA st s src = .Frame ptr size rights false mp ep asid va
  · simp only [hg, if_true, key]
    simp
  · simp [hg]

/-- **`install_buffer` when `still_valid` fails**: no insert, then the conditional reschedule. -/
theorem tcbInstallBuffer_skipA {s sDeleted sBuffer : S} {a aDeleted : A}
    {t invSlot src dest addr : U64} {cap : capability.Cap}
    (hSlot : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok dest)
    (hDelete : cdt.delete st ar s a dest true = ok (.Ok (), sDeleted, aDeleted))
    (hBuffer : obj.Tcb.set_ipc_buffer st t sDeleted addr = ok sBuffer)
    (hLive : tcb.still_valid st sBuffer t invSlot cap src = ok false) :
    tcb.install_buffer st ar s a t invSlot addr (cap, src) = (do
      let sFinal ← if t = L.curW sBuffer then sched.reschedule_required st sBuffer else ok sBuffer
      ok (.Ok (), sFinal, aDeleted)) := by
  rw [tcb.install_buffer]
  simp only [hSlot, hDelete, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hBuffer]
  simp only [hLive, Bool.false_eq_true, ite_false, bind_ok, cur_thread_ok,
    obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq]
  by_cases h : t = L.curW sBuffer
  · simp only [if_pos h, Std.bind_assoc, bind_ok]
  · simp only [if_neg h, bind_ok]

end

section spec

/-- **The spec's `invoke_tcb` for the buffer, when its `cap_delete` fails** (`Preempted`). -/
theorem setIpcBufG_invokeErrA {σ1 σd : State Unit} {t : U64} (κs : CslotPtr) (ptr : VSpaceRef)
    (frame : Option (Cap × CslotPtr))
    (hdel : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 2)).run σ1).1) :
    (.error (), σd) ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none (some (ptr, frame)))).run σ1).1 := by
  have hrk : ∀ σ : State Unit, (.ok (), σ) ∈ ((NonDetE.returnOk (ε := Unit) ()).run σ).1 := fun σ => by
    rw [run_returnOkD]; simp
  simp only [fl4InvokeTcb, fl4InstallTcbCap, fl4InstallTcbFrameCap]
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  exact mem_bindE_errD (mem_bindE_errD hdel)

/-- **The spec's `invoke_tcb` for the buffer from the outcome `σm` of its `check_cap_at`s and `cap_insert`** at the
state after the `threadSet`, then its `reschedule_required` when the target is the current thread. -/
theorem setIpcBufG_invokeA {σ1 σd σm : State Unit} {t : U64} {y : Tcb} (κs : CslotPtr) {newCap : Cap}
    {κsrc : CslotPtr} (v : U64)
    (hdel : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 2)).run σ1).1)
    (hy : σd.kheap (specPtr t) = some (.tcb y))
    (hmid : ((), σm) ∈ ((getCap (Z := Unit) κsrc >>= fun live =>
        Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) κs >>= fun cap =>
          Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap (specPtr t)) cap)
            (capInsert (Z := Unit) newCap κsrc (specPtr t, tcbCnodeIndex 2)))) (bufStateVA σd (specPtr t) y v)).1)
    {σf : State Unit}
    (hlast : (σm.curThread ≠ specPtr t ∧ σf = σm) ∨
      (σm.curThread = specPtr t ∧ ((), σf) ∈ (rescheduleRequired (Z := Unit) σm).1)) :
    (.ok [], σf) ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
      (some (Fl4SpecA64.dataToVref v.bv, some (newCap, κsrc))))).run σ1).1 := by
  have hset : threadSet (Z := Unit) (fun x : Tcb => { x with tcbIpcBuffer := Fl4SpecA64.dataToVref v.bv })
      (specPtr t) σd = ({((), bufStateVA σd (specPtr t) y v)}, False) := threadSet_eqSc _ hy
  have hrk : ∀ σ : State Unit, (.ok (), σ) ∈ ((NonDetE.returnOk (ε := Unit) ()).run σ).1 := fun σ => by
    rw [run_returnOkD]; simp
  have hs1 : ((), bufStateVA σd (specPtr t) y v) ∈ ((threadSet (Z := Unit)
      (fun x : Tcb => { x with tcbIpcBuffer := Fl4SpecA64.dataToVref v.bv }) (specPtr t)) σd).1 := by
    rw [hset]; simp
  simp only [fl4InvokeTcb, fl4InstallTcbCap, fl4InstallTcbFrameCap]
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σf) ?_ (by rw [run_returnOkD]; simp)
  refine mem_bindE_okD (a := ()) (s' := σd) hdel ?_
  refine mem_bindE_okD (a := ()) (s' := bufStateVA σd (specPtr t) y v) (mem_liftED hs1) ?_
  refine mem_bindE_okD (a := ()) (s' := σm) (mem_liftED hmid) ?_
  refine mem_bindE_okD (a := σm.curThread) (s' := σm) (mem_liftED ?_) ?_
  · simp [Fl4Spec.NonDet.gets]
  · refine mem_liftED ?_
    rcases hlast with ⟨hne, rfl⟩ | ⟨he, hm⟩
    · simp [Fl4Spec.NonDet.when, if_neg (Ne.symm hne)]
      all_goals first | exact Set.mem_singleton _ | exact rfl | simp [Fl4Spec.NonDet.pure]
    · simpa [Fl4Spec.NonDet.when, if_pos he.symm] using hm

end spec

section frag
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {m : McState} {Ag : Set U64} {G : MdbGhostA}
  {s : S} {a : A} {σ : State Unit}

/-- **A loop state back at `JStage3A`, with its frame-word agreement** (`DelXA6G.toStage3A` and `Std6GA.frAg`). -/
theorem DelXA6G.toStage3FrA {R7 : Set U64 → JSlotA S}
    (h : DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st R7) s a σ G)
    (sysl : SysL st H Z.Cs OS ia ie s) (symL : SymL st H Z.Cs s) (sv : SchedValidA σ) :
    ∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64),
      JStage3A st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st R7) s a σ m ∧ FrAgA st OS Ag s σ := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J, X⟩, -, -, -, -, fx⟩ := h
  have J' : JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) (J7A st R7) s a σ m := { J with j7 := J7LA.toA J.j7 sysl.userOffFr }
  exact ⟨Q, R, hw, Ac, Bf, stack, J'.toJA sysl X.vcSym1 X.vcSym2 X.heapWin X.coresAll fx.ptCapIn symL fx.fhOK
    X.zwf sv X.utWin X.devWin X.vcBack X.runBack X.vcSnap X.vcOS X.userFr X.frTh X.bfSpec, X.frAg⟩

/-- **`cdt::insert` keeps the current thread** (its writes are cap-slot words: `lrF`, `blk_of_capw`). -/
theorem cdt.insert.curWA (hO : OSOK H.tcbs H.omega H.frame OS) {s : S} (hS : MdbS st OS s)
    {Cs Ac : Set U64} (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {x y : U64} {nc : capability.Cap}
    (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y) (hsc0 : capA st s x ≠ .Null)
    (hw : CapRt.EncWf nc) : cdt.insert st s nc x y ⦃ s' => L.curW s' = L.curW s ⦄ := by
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  exact WP.spec_mono (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc rfl hsc0 hw nn) fun s' h =>
    (W7.blk_of_capw hb h.1 fun b hb' => hb').2.2.1

/-- A 1024-aligned address is aligned to the IPC-buffer size. -/
theorem bufAligned_ofModA (addr : U64) (h : addr.val % 1024 = 0) : isAligned addr.bv msgAlignBits := by
  rw [tcbBufferAlignedA]
  have e : (addr &&& 1023#u64).val = addr.val % 1024 := by
    change (addr.bv &&& (1023 : Word)).toNat = addr.bv.toNat % 1024
    rw [BitVec.toNat_and, show (1023 : Word).toNat = 2 ^ 10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact UScalar.eq_of_val_eq (e.trans h)

end frag

end

end Fl4ProofsA64.P3
