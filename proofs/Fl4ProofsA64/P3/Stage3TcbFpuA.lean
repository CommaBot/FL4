/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB WriteFPU at the record**.

* **`tcb.copy_words_loop.rfA`**: `copy_words`' loop keeps any state predicate kept by a write of a destination word.
* **`fpuWriteSpecA`**: the spec's WriteFPU, when the target does not own the FPU, sets the target's FPU image to the
  frame's words and changes nothing else.
* **`JStage3A.fpuWrite_stepA`**: the 65-word copy into the target's FPU image `[t + 1088, t + 1608)` with the spec's
  image write keeps the record (`of_plainTcbA`).
* **`JSyscallA.writeFpuA`**: `decode_invocation` on a Thread cap with the WriteFPU label at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [P] `hflush`, `hsan`, `hrel` (the
architecture's flush, sanitise and reload calls) and `hk : TcbArchKeepsA ar AR` (they keep `AR`); [S] `h1`
(`numNodes = 1`, the remote stall), `howner` (the target does not own the FPU; known gap: the spec's FPU owner hand-over is not
lifted). The frame base's alignment (the spec's word loads assert it) comes from the record (J7 `FrameOK`,
`HeapOK.align`). The decode succeeds; the `Err` returns are not lifted.
(Lift 3d) The spec invocation names the frame at the spec's pointer `specPtr (ptr + offset)`, as the spec's decode of
the frame cap does (`base + offset` with `base = specPtr ptr`).
New module.
-/
import Fl4ProofsA64.P3.Stage3TcbWordsA
import Fl4ProofsA64.P3.TcbInvokeFpuA
import Fl4ProofsA64.P3.TcbArchKeepsA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P1.QueueTcbInv
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The byte size of a frame (public twin of the decoder's sizes). -/
def fpuFrameBytesPubA : capability.FrameSize → Nat
  | .Small => 4096
  | .Large => 2097152
  | .Huge => 1073741824

private theorem mapM_loadWordA (ms : MachineState) (f : Nat → Word) :
    ∀ l : List Nat, (∀ i ∈ l, (f i).toNat % 8 = 0) →
      Fl4Spec.NonDet.mapM (fun i => loadWord (f i)) l ms =
        ({(l.map fun i => loadWordAtA ms.underlyingMemory (f i), ms)}, False)
  | [], _ => rfl
  | i :: l, h => by
    show Fl4Spec.NonDet.bind (loadWord (f i)) (fun b => Fl4Spec.NonDet.bind
      (Fl4Spec.NonDet.mapM (fun i => loadWord (f i)) l) fun bs => Fl4Spec.NonDet.pure (b :: bs)) ms = _
    rw [nd_bind_singleA' (loadWord_eqA ms _ (h i (List.mem_cons_self ..))),
      nd_bind_singleA' (mapM_loadWordA ms f l fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

private theorem fr_alignA {fr : Word} (h : fr.toNat % 8 = 0) (k : Nat) :
    (fr + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The spec's frame read is one image, the state unchanged. -/
theorem fpuFromFrame_eqA (σ : State Unit) {fr : Word} (h : fr.toNat % 8 = 0) :
    ∃ img, doMachineOp (Z := Unit) (fl4FpuFromFrame fr) σ = ({(img, σ)}, False) := by
  have hm : ∃ img, fl4FpuFromFrame fr σ.machineState = ({(img, σ.machineState)}, False) := by
    unfold fl4FpuFromFrame
    rw [nd_bind_singleA (mapM_loadWordA σ.machineState (fun i => fr + BitVec.ofNat 64 (8 * i)) _
      fun i _ => fr_alignA h i)]
    rw [nd_bind_singleA (loadWord_eqA _ _ (by simpa using fr_alignA h 64))]
    exact ⟨_, rfl⟩
  obtain ⟨img, hi⟩ := hm
  refine ⟨img, ?_⟩
  unfold doMachineOp
  rw [nd_gets_bindA, hi, nd_bind_singleA (selectF_oneA _ σ)]
  dsimp only
  rw [nd_modify_bindA]
  rfl

/-- The spec's TCB after the FPU image write. -/
def fpuWriteTcbA (y : Tcb) (img : FpuState) : Tcb :=
  { y with tcbArch := archTcbContextSet ⟨img, y.tcbArch.tcbContext.userRegs⟩ y.tcbArch }

/-- **The spec's WriteFPU when the target does not own the FPU** (module docstring). -/
theorem fpuWriteSpecA {σ : State Unit} {t : ObjRef} {y : Tcb} (hk : σ.kheap t = some (.tcb y))
    (howner : σ.archState.armCurrentFpuOwner ≠ some t) {fr : Word} (hfr : fr.toNat % 8 = 0) :
    ∃ img, (.ok [], updKSc σ t (.tcb (fpuWriteTcbA y img))) ∈ ((invokeFl4Tcb (.fpuTransfer t false fr)).run σ).1 := by
  obtain ⟨img, himg⟩ := fpuFromFrame_eqA σ hfr
  refine ⟨img, ?_⟩
  have hfl : ((), σ) ∈ (fl4FpuFlush (Z := Unit) t σ).1 := by
    unfold fl4FpuFlush
    rw [nd_gets_bindA]
    show ((), σ) ∈ (Fl4Spec.NonDet.when (σ.archState.armCurrentFpuOwner = some t) (saveFpuState t) σ).1
    unfold Fl4Spec.NonDet.when
    rw [if_neg howner]
    exact rfl
  have hus : ((), updKSc σ t (.tcb (fpuWriteTcbA y img))) ∈ (asUser (Z := Unit) t (setFPUState img) σ).1 := by
    refine ⟨(y, σ), ?_, (archTcbContextGet y.tcbArch, σ), rfl,
      (((), ⟨img, y.tcbArch.tcbContext.userRegs⟩), σ), ⟨rfl, rfl⟩, (fpuWriteTcbA y img, σ), rfl, ((), _), ?_, rfl⟩
    · rw [Notif.getTcb_eq hk]; exact rfl
    · rw [setObject_eqSc (o' := .tcb (fpuWriteTcbA y img)) hk rfl]; exact rfl
  have how : ((), updKSc σ t (.tcb (fpuWriteTcbA y img))) ∈ (Fl4Spec.NonDet.when
      ((updKSc σ t (.tcb (fpuWriteTcbA y img))).archState.armCurrentFpuOwner = some t) (setArmCurrentFpuOwner none)
      (updKSc σ t (.tcb (fpuWriteTcbA y img)))).1 := by
    unfold Fl4Spec.NonDet.when
    have h' : ¬ (updKSc σ t (.tcb (fpuWriteTcbA y img))).archState.armCurrentFpuOwner = some t := howner
    rw [if_neg h']
    exact rfl
  apply mem_liftED
  refine mem_bind_ndD (x := ((), σ)) hfl ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine mem_bind_ndD (x := (img, σ)) (by rw [himg]; exact rfl) ?_
  refine mem_bind_ndD (x := ((), updKSc σ t (.tcb (fpuWriteTcbA y img)))) hus ?_
  refine mem_bind_ndD (x := ((updKSc σ t (.tcb (fpuWriteTcbA y img))).archState.armCurrentFpuOwner,
    updKSc σ t (.tcb (fpuWriteTcbA y img)))) rfl ?_
  refine mem_bind_ndD (x := ((), updKSc σ t (.tcb (fpuWriteTcbA y img)))) how ?_
  exact rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`copy_words`' loop keeps a predicate kept by a destination write** (module docstring). -/
theorem tcb.copy_words_loop.rfA {R : S → Prop} {src dst k i : U64} (hfit : dst.val + 8 * k.val ≤ 2 ^ 64)
    (hR : ∀ (q : S) (b v : U64), (∃ j : Nat, j < k.val ∧ b.val = dst.val + 8 * j) → R q → R (L.wr q b v))
    (h : R s) : tcb.copy_words_loop st s src dst k i ⦃ s' => R s' ⦄ := by
  unfold tcb.copy_words_loop
  apply loop.spec_decr_nat (measure := fun x => k.val - x.2.val) (inv := fun x => R x.1)
  · rintro ⟨s1, j⟩ w1
    simp only at w1
    dsimp only
    unfold tcb.copy_words_loop.body
    split
    · rename_i hi
      have hi' : j.val < k.val := by simpa using hi
      step*
      have hv : i4.val = dst.val + 8 * j.val := by
        rw [i4_post, i3_post]
        simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
        omega
      subst s1_post
      refine ⟨hR _ _ _ ⟨j.val, hi', hv⟩ w1, ?_⟩
      omega
    · exact (WP.spec_ok _).2 w1
  · exact h

set_option maxHeartbeats 2000000 in
/-- **WriteFPU's copy at the record** (module docstring). -/
theorem JStage3A.fpuWrite_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t src : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (img : FpuState) :
    let s' := tcbFpuCopyA st s src (wa t layout.tcb.FPU)
    tcb.copy_words st s src (wa t layout.tcb.FPU) 65#u64 = ok s' ∧
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (∀ a' : A, AR a' Z.hw → SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' (updKSc σ (specPtr t) (.tcb (fpuWriteTcbA y img))) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s' a' (updKSc σ (specPtr t) (.tcb (fpuWriteTcbA y img))) m) := by
  intro s'
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have vF : (wa t layout.tcb.FPU).val = t.val + 1088 := by
    rw [Notif.tfield_val hta (by simp)]; simp
  have aF : Aligned (wa t layout.tcb.FPU) := field_aligned hta (by simp) (by simp)
  have hfit : (wa t layout.tcb.FPU).val + fl4FpuStateSize ≤ 2 ^ 64 := by
    have := hta.fits; rw [vF]; simp [fl4FpuStateSize]; omega
  obtain ⟨ecp, wr⟩ := tcbFpuCopy_exactA (st := st) s src (wa t layout.tcb.FPU) aF hfit
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have h := tcb.copy_words_loop.rfA (st := st) (s := s) (src := src) (dst := wa t layout.tcb.FPU) (k := 65#u64)
      (i := 0#u64) (R := fun q => BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q)
      (by rw [vF]; have := hta.fits; simp; omega) (fun q b v ⟨j, hj, hb⟩ hq => by
        have hj' : j < 65 := by simpa using hj
        have hK : (⟨BitVec.ofNat 64 (1088 + 8 * j)⟩ : U64).val = 1088 + 8 * j := by
          show (BitVec.ofNat 64 (1088 + 8 * j)).toNat = _
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have eb : b = wa t ⟨BitVec.ofNat 64 (1088 + 8 * j)⟩ := by
          apply UScalar.eq_of_val_eq
          rw [Notif.tfield_val hta (by rw [hK]; omega), hK, hb, vF]; ring
        rw [eb]
        exact (plainW_all (v := v) hq htT (by rw [hK]; omega) (by rw [hK]; omega) (by rw [hK]; omega)
          (by rw [hK]; omega) (by rw [hK]; omega) (by rw [hK]; omega) (by rw [hK]; omega)).1)
      (BXI.blk J.sys.ent.bxi)
    change tcb.copy_words st s src (wa t layout.tcb.FPU) 65#u64 ⦃ q => _ ⦄ at h
    rw [ecp, WP.spec_ok] at h
    exact h
  refine ⟨ecp, blk', fun a' har sysl symL userOK j7 => ?_⟩
  have rng : ∀ b, CWW (wa t layout.tcb.FPU) 65#u64 b → t.val + 1088 ≤ b.val ∧ b.val < t.val + 1608 := by
    rintro b ⟨j, hj, hb⟩
    have hj' : j < 65 := by simpa using hj
    rw [hb, vF]; omega
  have w : WritesIn st s s' (PlainRegW Z.T) := wr.mono fun b hb => ⟨t, ht, by have := rng b hb; omega,
    by have := rng b hb; omega⟩
  have off : ∀ b : U64, Aligned b → (b.val < t.val + 1088 ∨ t.val + 1608 ≤ b.val) → L.mem s' b = L.mem s b :=
    fun b hb h => wr.mem_eq hb fun c => by have := rng b c; omega
  set σ' := updKSc σ (specPtr t) (.tcb (fpuWriteTcbA y img)) with hσ'
  have key : ∀ q, σ'.kheap q = if q = specPtr t then some (.tcb (fpuWriteTcbA y img)) else σ.kheap q := by
    intro q
    simp only [hσ', updKSc_kheap, Function.update_apply]
  have feE : FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb ?_
    by_contra h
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
  have kvE : Endp.KView σ σ' := by
    refine ⟨fun q z h => ?_, fun q z h => ?_, fun q z h => ?_, rfl⟩
    · rw [key, if_neg (fun e => by rw [e, hy] at h; cases h)]; exact h
    · exact ⟨z, by rw [key, if_neg (fun e => by rw [e, hy] at h; cases h)]; exact h, rfl⟩
    · by_cases e : q = specPtr t
      · rw [e, hy] at h
        cases h
        exact ⟨fpuWriteTcbA y img, by rw [key, if_pos e], rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨z, by rw [key, if_neg e]; exact h, rfl, rfl, rfl, rfl, rfl⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame hP.e feE kvE
  have feN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb ?_
    by_contra h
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
  have kvN : Notif.KView σ σ' := by
    refine ⟨fun q z h => ?_, fun q z h => ?_⟩
    · rw [key, if_neg (fun e => by rw [e, hy] at h; cases h)]; exact h
    · by_cases e : q = specPtr t
      · rw [e, hy] at h
        cases h
        exact ⟨fpuWriteTcbA y img, by rw [key, if_pos e], rfl, rfl, rfl⟩
      · exact ⟨z, by rw [key, if_neg e]; exact h, rfl, rfl, rfl⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := J.ntfn.frame hP.n feN kvN
  have R := J.of_plainTcbA ht hy (fpuWriteTcbA y img).tcbArch rfl w blk' sysl symL userOK j7 ep ntfn
  exact { R with j := ⟨{ R.j.1 with ar := har }, R.j.2⟩ }

set_option maxHeartbeats 2000000 in
/-- **TCB WriteFPU at a syscall entry** (module docstring). -/
theorem JSyscallA.writeFpuA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t fs offset ptr rights asid va : U64} {size : capability.FrameSize} {mapped stage2 : Bool}
    {aF aS a' : A} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBWriteFPU)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some fs)) (hlen : len ≥ 1#u64)
    (hoff : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok offset)
    (hfcap : capA st s fs = .Frame ptr size rights false mapped stage2 asid va)
    (hread : rights ≠ capability.VM_KERNEL_ONLY) (halign : offset.val % 64 = 0)
    (hroom : offset.val + 520 ≤ fpuFrameBytesPubA size)
    (hflush : ar.fpu_flush a t = ok aF) (hsan : ar.fpu_sanitise aF t = ok aS) (hrel : ar.fpu_reload aS t = ok a')
    (hk : TcbArchKeepsA ar AR)
    (howner : σ.archState.armCurrentFpuOwner ≠ some (specPtr t)) (hfs : fs ∈ OS) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((invokeFl4Tcb (.fpuTransfer (specPtr t) false (specPtr (wa ptr offset)))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a') ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a' σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hpa : ptr.val % 8 = 0 := by
    obtain ⟨Pt, Ub, -, -, -, cc, -⟩ := J.toJStage3A.j7
    have hfo := cc.fo fs hfs ptr size rights mapped stage2 asid va hfcap
    have key : ∀ b : U64, size.bits = ok b → 3 ≤ b.val → ptr.val % 8 = 0 := fun b hb h3 => by
      have h : ptr.val % 2 ^ b.val = 0 := J.sys.ent.heap.align ptr _ (hfo b hb)
      exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 h3 : 2 ^ 3 ∣ 2 ^ b.val).trans (Nat.dvd_of_mod_eq_zero h))
    cases size
    · exact key 12#u64 rfl (by decide)
    · exact key 21#u64 rfl (by decide)
    · exact key 30#u64 rfl (by decide)
  have hfr : (specPtr (wa ptr offset)).toNat % 8 = 0 := by
    have h8 : (wa ptr offset).bv.toNat % 8 = 0 := by
      show (wa ptr offset).val % 8 = 0
      rw [wa_valm, Nat.mod_mod_of_dvd _ (⟨2 ^ 61, by norm_num⟩ : 8 ∣ 2 ^ 64)]
      omega
    have e : (0x0000808000000000#64 : BitVec 64).toNat = 0x0000808000000000 := by decide
    rw [specPtr_def, BitVec.toNat_add, pptrShiftA_eq, e]
    omega
  have hown1 : σ1.archState.armCurrentFpuOwner ≠ some (specPtr t) := howner
  obtain ⟨img, hspec⟩ := fpuWriteSpecA hy hown1 hfr
  obtain ⟨ecp, -, K⟩ := J1.fpuWrite_stepA (src := wa ptr offset) ht hy img
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), tcbFpuCopyA st s1 (wa ptr offset) (wa t layout.tcb.FPU), a') := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbWriteFPU_programA hstall]
    have q := tcbFpuTransfer_exactA (st := st) (ar := ar) (toFrame := false) he hlen hoff (by rw [capA_eq, hfcap])
      hread (fun h => by cases h) halign (by cases size <;> exact hroom) hr hflush (fun _ => hsan) (fun _ => hrel)
      (by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨field_aligned hta (by simp) (by simp), by
          rw [Notif.tfield_val hta (by simp)]; have := hta.fits; simp [fl4FpuStateSize]; omega⟩)
    simp only [Bool.false_eq_true, ↓reduceIte] at q
    exact q
  have har : AR a' Z.hw := by
    have h0 := hk.fpu_flush a Z.hw t J.toJStage3A.j.1.ar
    rw [hflush, WP.spec_ok] at h0
    have h2 := hk.fpu_sanitise aF Z.hw t h0
    rw [hsan, WP.spec_ok] at h2
    have h3 := hk.fpu_reload aS Z.hw t h2
    rw [hrel, WP.spec_ok] at h3
    exact h3
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updKSc σ1 (specPtr t) (.tcb (fpuWriteTcbA y img))) m
  have J2 := K a' har sysl symL userOK j7
  exact ⟨xc, σ1, _, _, hkc, rfl, hsp, hspec, hdec, Z.Q, Z.R, J2, Sched.BodyEndA.ofTcbUpd J hkc hy rfl⟩

end

end

end Fl4ProofsA64.P3
