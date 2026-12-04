/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b, item 2): **`set_fault` of a user or VM fault, at the record**.

* `faultWordsA`, `setUserFault_exactA`, `setVmFault_exactA`: `set_fault` of a `UserException` or `VmFault` is the four
  fault words (as `timeoutFaultWordsA`).
* `UsrFaultA`: a fault stored in those words (not the null or timeout type) and its spec fault.
* `SchedSRA.setUsrFaultA`, `EpStateRel.setUsrFaultA`: the scheduler and IPC relations across the write.
* `S1aStepFix.ofRpPost`, `J7A.of_rpPostA`: J7 across a body that has P1's `RpPost` (the fault IPC), from the body's
  write set.
* **`JSyscallA.of_setFaultA`**: `JStage3A` across `set_fault` of the current thread.

[P] `ArchTotal`, `ArchPlat`, `hCs`; [S] `h1` (`numNodes = 1`). New module.
-/
import Fl4ProofsA64.P3.Stage3TimeoutSendBA
import Fl4ProofsA64.P3.Stage3SendDonateArmA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P1.S1aCFault
import Fl4ProofsA64.P1.S1aStepFix
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **A Reply-walk post gives the S1a step at fixed witnesses** (`S1aStepR2K.ofRpPost` with `S1aStepFix.ofXfer2`). -/
theorem S1aStepFix.ofRpPost {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64}
    {Lv Re bits KLv : U64 → Nat} {n : U64} {s s' : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (P : RpPost st H Cs OS Vc ia ie Ac s s') (fu : FrUb st Ub OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (vcc : VcCap st Vc OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n s' :=
  S1aStepFix.ofXfer2 ((fun h => ⟨h.1, h.2, P.2.2.2.2.1.1, P.2.2.2.2.2⟩)
    (ArmQIAt.ofXC (Vc := Vc) ⟨P.1, P.2.1⟩ ⟨Ac, P.2.2.1⟩ P.2.2.2.1 P.2.2.2.2.1.1.toVs)) vr fu vcc C Df R sep KC

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- The four stores of `faults.set_fault` for a fault without a lookup failure. -/
def faultWordsA (s : S) (t ty w0 w1 w2 : U64) : S :=
  L.wr (L.wr (L.wr (L.wr s (faultA t) ty) (tFw0A t) w0) (tFw1A t) w1) (tFw2A t) w2

theorem setUserFault_exactA (s : S) (t number code : U64) :
    faults.set_fault st s t (.UserException number code) =
      ok (faultWordsA st s t fl4_abi.consts.fault.UserException number code 0#u64) := by
  unfold faults.set_fault faultWordsA
  simp only [bind_ok, uncurry_apply_pair]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t number), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t code), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t 0#u64)

theorem setVmFault_exactA (s : S) (t addr fsr : U64) (instr : Bool) :
    faults.set_fault st s t (.VmFault addr fsr instr) =
      ok (faultWordsA st s t fl4_abi.consts.fault.VMFault addr fsr (if instr then 1#u64 else 0#u64)) := by
  unfold faults.set_fault faultWordsA
  cases instr <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
    rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t addr), bind_ok]
    rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t fsr), bind_ok]
    exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t _)

/-- **A fault `fe` of the program stored in the four fault words**, and the spec's fault `f`: neither the null nor
the timeout type. -/
structure UsrFaultA (st : machine.Store S) [L : LawfulStore st] (t : U64) (fe : error.Fault) (ty w0 w1 w2 : U64)
    (f : Fault) : Prop where
  exact : ∀ s : S, faults.set_fault st s t fe = ok (faultWordsA st s t ty w0 w1 w2)
  ty0 : ty ≠ 0#u64
  ty5 : ty ≠ 5#u64
  tm : ∀ b, f ≠ .timeout b
  rel : ∀ lt l0 l1, FaultRel' ty w0 w1 w2 lt l0 l1 (some f)

theorem usrFault_userA (t number code : U64) :
    UsrFaultA st t (.UserException number code) fl4_abi.consts.fault.UserException number code 0#u64
      (.userException number.bv code.bv) := by
  have e : (fl4_abi.consts.fault.UserException : U64) = 3#u64 := by unfold fl4_abi.consts.fault.UserException; rfl
  refine ⟨fun s => setUserFault_exactA s t number code, ?_, ?_, fun _ h => by (cases h), fun _ _ _ => ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · exact ⟨e, rfl, rfl⟩

theorem setUnknownFault_exactA (s : S) (t number : U64) :
    faults.set_fault st s t (.UnknownSyscall number) =
      ok (faultWordsA st s t fl4_abi.consts.fault.UnknownSyscall number 0#u64 0#u64) := by
  unfold faults.set_fault faultWordsA
  simp only [bind_ok, uncurry_apply_pair]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t number), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t 0#u64), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t 0#u64)

/-- **An unknown-syscall fault** (type 2, word 0 = the syscall number). Unlike a user or VM fault, its transfer needs
`FaultOKA` (`rbo = none ∨ TRAP_SYSCALLS clear`), a fact about the state: it is a premise of the arms (`hOk`). -/
theorem usrFault_unkA (t number : U64) :
    UsrFaultA st t (.UnknownSyscall number) fl4_abi.consts.fault.UnknownSyscall number 0#u64 0#u64
      (.unknownSyscallException number.bv) := by
  have e : (fl4_abi.consts.fault.UnknownSyscall : U64) = 2#u64 := by
    unfold fl4_abi.consts.fault.UnknownSyscall; rfl
  refine ⟨fun s => setUnknownFault_exactA s t number, ?_, ?_, fun _ h => by (cases h), fun _ _ _ => ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · exact ⟨e, rfl⟩

theorem usrFault_vmA (t addr esr : U64) :
    UsrFaultA st t (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) fl4_abi.consts.fault.VMFault addr esr
      (if decide (((esr.bv >>> 26) &&& 63) = 32) then 1#u64 else 0#u64) (fl4VmFault addr.bv esr.bv) := by
  have e : (fl4_abi.consts.fault.VMFault : U64) = 6#u64 := by unfold fl4_abi.consts.fault.VMFault; rfl
  refine ⟨fun s => setVmFault_exactA s t addr esr _, ?_, ?_, fun _ h => by (cases h), fun _ _ _ => ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · refine ⟨e, rfl, ?_⟩
    have k : ∀ (c : Prop) [Decidable c], (if c then (1#u64 : U64) else 0#u64).bv = (if c then (1#64) else 0#64) :=
      fun c _ => by split_ifs <;> rfl
    simp only [decide_eq_true_eq, k]
    rfl

theorem faultWords_wrG {T : Set U64} (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) (s : S) (ty w0 w1 w2 : U64) :
    WritesIn st s (faultWordsA st s t ty w0 w1 w2) (FaultWA t) := by
  have hta := hP t ht
  unfold faultWordsA
  refine (((writesIn_wr (a_fault hta).1).trans (writesIn_wr (a_fw0 hta).1)).trans
    ((writesIn_wr (a_fw1 hta).1).trans (writesIn_wr (a_fw2 hta).1))).mono fun b hb => ?_
  rcases hb with (hb | hb) | (hb | hb)
  · exact Or.inl hb
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr hb))

/-- `set_fault` of the running thread keeps `SchedSRA`. -/
theorem SchedSRA.setUsrFaultA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {t : U64}
    (H : SchedSRA st Z m κ s σ) (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hr : runnable x.tcbState = true) (ty w0 w1 w2 : U64) (f : Option Fault) :
    SchedSRA st Z m κ (faultWordsA st s t ty w0 w1 w2) (updK σ (specPtr t) (.tcb { x with tcbFault := f })) := by
  have HB : SchedSRB st Z m κ s σ (specPtr t) := ⟨H.toSchedSRN, fun u y _ hy hc => H.rd u y hy hc⟩
  obtain ⟨hS, hrun, hrd⟩ := faultStepExA hk f HB.run HB.rdEx
  have H' := HB.stableExBA (faultWords_wrG (st := st) HB.core.tcbs ht s ty w0 w1 w2)
    (fun _ hb => faultOffReadA H.toSchedSRN ht hb) hS hrun hrd
  refine ⟨H'.toSchedSRN, fun u y hy hc => ?_⟩
  by_cases e : u = specPtr t
  · subst e
    exact (H.rd _ x hk (Or.inl hr)).step hS hk
  · exact H'.rdEx u y e hy hc

/-- `set_fault` of a non-timeout, non-null fault moves `EpStateRel` to the faulted TCB. -/
theorem EpStateRel.setUsrFaultA {T E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hP : EPlaced T E R Bf) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fault}
    (F : UsrFaultA st t fe ty w0 w1 w2 f) :
    EpStateRel T E R Bf (L.mem (faultWordsA st s t ty w0 w1 w2))
      (updK σ (specPtr t) (.tcb { x with tcbFault := some f })) := by
  have hta := hP.tcb t ht
  have w := faultWords_wrG (st := st) hP.tcb ht s ty w0 w1 w2
  have fw : ∀ b, FaultWA t b → TF t b := by
    rintro b (rfl | rfl | rfl | rfl)
    · exact (a_fault hta).2
    · exact (a_fw0 hta).2
    · exact (a_fw1 hta).2
    · exact (a_fw2 hta).2
  have keep : ∀ {K : U64}, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) →
      L.mem (faultWordsA st s t ty w0 w1 w2) (wa t K) = L.mem s (wa t K) :=
    fun h1 h2 h3 => w.mem_eq (field_aligned hta h1 h2) (not_faultWA hta hta h1 h3)
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val hta hK
  have v0 : L.mem (faultWordsA st s t ty w0 w1 w2) (tFaultA t) = ty := by
    unfold faultWordsA
    rw [show faultA t = tFaultA t from rfl]
    rw [L.mem_wr_ne (a_fw2 hta).1 (a_fault hta).1 (by unfold tFw2A tFaultA; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_ne (a_fw1 hta).1 (a_fault hta).1 (by unfold tFw1A tFaultA; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_ne (a_fw0 hta).1 (a_fault hta).1 (by unfold tFw0A tFaultA; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_same (a_fault hta).1]
  have v1 : L.mem (faultWordsA st s t ty w0 w1 w2) (tFw0A t) = w0 := by
    unfold faultWordsA
    rw [L.mem_wr_ne (a_fw2 hta).1 (a_fw0 hta).1 (by unfold tFw2A tFw0A; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_ne (a_fw1 hta).1 (a_fw0 hta).1 (by unfold tFw1A tFw0A; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_same (a_fw0 hta).1]
  have v2 : L.mem (faultWordsA st s t ty w0 w1 w2) (tFw1A t) = w1 := by
    unfold faultWordsA
    rw [L.mem_wr_ne (a_fw2 hta).1 (a_fw1 hta).1 (by unfold tFw2A tFw1A; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_same (a_fw1 hta).1]
  have v3 : L.mem (faultWordsA st s t ty w0 w1 w2) (tFw2A t) = w2 := by
    unfold faultWordsA
    rw [L.mem_wr_same (a_fw2 hta).1]
  have hxt := hR.at_tcb ht hk
  have hx : TcbRelE R (L.mem (faultWordsA st s t ty w0 w1 w2)) t { x with tcbFault := some f } := by
    refine ⟨?_, fun e h => ?_, fun e d h => ?_, fun e r d h => ?_, fun r h => ?_, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stA_eq, keep (K := 3328#u64) (by simp) (by simp) (by simp), ← stA_eq]; exact hxt.st
    · rw [tBlockA, keep (K := 3336#u64) (by simp) (by simp) (by simp)]; exact hxt.blk e h
    · rw [tBadgeA, tFlagsA, keep (K := 3344#u64) (by simp) (by simp) (by simp),
        keep (K := 3352#u64) (by simp) (by simp) (by simp)]
      exact hxt.send e d h
    · rw [tReplyA, keep (K := 3360#u64) (by simp) (by simp) (by simp)]; exact hxt.recv e r d h
    · rw [tReplyA, keep (K := 3360#u64) (by simp) (by simp) (by simp)]; exact hxt.reply r h
    · rw [w.mem_eq (a_reg hta r).1 fun hb => ?_]
      · exact hxt.regs r
      · obtain ⟨K, hK, e⟩ := faultWA_eq hb
        have h1 := regA_val hta (regIdxA_lt r)
        have h2 := regIdxA_lt r
        rw [e, hv K (by rcases hK with rfl | rfl | rfl | rfl <;> simp)] at h1
        rcases hK with rfl | rfl | rfl | rfl <;> simp at h1 <;> omega
    · rw [prioA, keep (K := 3448#u64) (by simp) (by simp) (by simp)]; exact hxt.prio
    · rw [v0]; exact ⟨fun h => absurd h F.ty0, fun h => by cases h⟩
    · rw [v0]; exact ⟨fun h => absurd h F.ty5, fun ⟨b, h⟩ => absurd (Option.some.inj h) (F.tm b)⟩
    · rw [tBoundA, keep (K := 3368#u64) (by simp) (by simp) (by simp)]; exact hxt.bound
    · unfold FaultRel
      rw [v0, v1, v2, v3]
      exact F.rel _ _ _
  refine hR.upd_tcb hP ht _ (fun b hb hn => w.mem_eq hb fun h => hn.2 (fw b h)) (Or.inr ⟨?_, ?_⟩) hx
  · rw [stA_eq]; exact keep (K := 3328#u64) (by simp) (by simp) (by simp)
  · rw [tBlockA]; exact keep (K := 3336#u64) (by simp) (by simp) (by simp)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s s' : S} {a : A} {σ σ' : State Unit} {m m' : McState}

/-- **J7 across a body with P1's Reply-walk post**, from its write set (module docstring). -/
theorem J7A.of_rpPostA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : RpPost st H Z.Cs OS Z.V ia ie Ac s s')
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) :
    J7A st (J7R2A st ar hPl.ipa) Z H OS s' σ' m' := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have Fx := S1aStepFix.ofRpPost I P W.fu W.col W.df W.vr W.vcc W.r2 W.sep W.hiK
  have kb : L.ksb s' = L.ksb s := w.1
  have bks : ∀ b, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + 788736 → ¬ BufW Bf b := fun b h1 h2 hb => by
    have hksz : ksSizeA = 788736 := rfl
    have := J.buf_ksA hb
    omega
  have osk : OSKeep st OS s s' := fun y hy => by
    have hfit := J.sys.ent.os.fit y hy
    have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
      intro o o1 o2
      have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa y o) := J.sys.ent.os.al hy o1 o2
      have hin : InOS OS (wa y o) := ⟨y, hy, by omega, by omega⟩
      exact w.mem_eq hal (fun h => h.elim (J.os_offStepNA hal hin) (fun hb => J.bufOff.os _ hb hin))
    have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
      key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩
  have tab : ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) := fun j => by
    have v := AtOff.v j
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff j)).val = (L.ksb s).val + (AtOff j).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rw [kb]
    refine w.mem_eq ?_ (fun h => h.elim (J.asid_offStepNA (by omega) (by omega)) (bks _ (by omega) (by omega)))
    have h32 := J.j.1.ksbAl
    show (wa (L.ksb s) (AtOff j)).val % 8 = 0
    omega
  have pn : PoolNamed st OS s' := PoolNamed.ofTab kb tab osk W.pn
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := id Fx
    exact schedPage_ptA R' W.sp
  exact J7A.of_stepFixedA Fx W.vr kb W.al W.vu pn hsp
    (fun b hb o ho => by rw [kb]; exact W.ks b hb o ho) (J7R2K.of_stepFixedA (σ' := σ') (m := m') Fx W.ktK)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The all-zero extra caps of a fault entry. -/
theorem faultExtraA {OS : Set U64} :
    ∀ y ∈ (Array.repeat 3#usize (0#u64 : obj.Slot)).val, y ≠ 0#u64 → y ∈ OS := fun y hy h => by
  simp [Array.repeat] at hy
  exact absurd hy h

/-- The current thread's fault handler slot is an `OS` slot. -/
theorem JSyscallA.faultSlotA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m) :
    slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER ∈ OS := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have htH : L.curW s ∈ H.tcbs := by rw [J.tcbs]; exact J.sr.curT
  exact I.ts _ htH _ (by simp [layout.tcb.SLOT_FAULT_HANDLER])

/-- P1's placement with the current thread's fault handler slot as the invoked slot. -/
theorem JSyscallA.faultPlaceA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m) :
    SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s (Array.repeat 3#usize (0#u64 : obj.Slot))
      (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) := by
  have hx := J.faultSlotA hA hPl
  have e0 : wa (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) 0#u64 =
      slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER := by
    apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  refine ⟨J.sys.ent.heap, J.sys.ent.os, J.toJStage3A.winOK, J.toJStage3A.slotTy, J.toJStage3A.core0, faultExtraA, hx,
    ⟨?_, fun o o1 o2 => ?_⟩, J.toJStage3A.wuApart⟩
  · have := J.sys.ent.os.al hx (k := 0#u64) (by simp) (by simp)
    rwa [e0] at this
  · have hfit := J.sys.ent.os.fit _ hx
    have hv : (wa (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) o).val =
        (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER).val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hta := J.sr.core.tcbs _ J.sr.curT
    have hf := hta.fits
    have es : (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER).val = (L.curW s).val + 96 := by
      unfold slotIdx layout.tcb.SLOT_FAULT_HANDLER
      rw [show core.num.U64.wrapping_mul 3#u64 32#u64 = 96#u64 from rfl, wa_valm]
      simp
      omega
    have ek : (wa 96#u64 o).val = 96 + o.val := by
      rw [wa_valm]
      simp
      omega
    refine Or.inl ⟨L.curW s, by rw [J.tcbs]; exact J.sr.curT, wa 96#u64 o, by omega, ?_⟩
    apply UScalar.eq_of_val_eq
    rw [hv, es, field_val hta (by omega : (wa 96#u64 o).val < 4096), ek]
    omega

/-- **P1's post of `handle_fault`** at a syscall-entry record (`faults.handle_fault.rpw`). -/
theorem JSyscallA.faultRpA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {fe : error.Fault} {s' : S} {a' : A}
    (hp : faults.handle_fault st ar s a (L.curW s) fe = ok (s', a')) :
    RpPost st H Z.Cs OS Z.V ia ie Ac s s' := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have D := J.decPreA (J.faultSlotA hA hPl) (extra := Array.repeat 3#usize (0#u64 : obj.Slot)) faultExtraA
  have hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE := by
    rcases J.running with h | h | h <;> rw [h] <;> unfold sched.TS_INACTIVE <;>
      first
        | (unfold sched.TS_RUNNING; decide)
        | (unfold sched.TS_RESTART; decide)
        | (unfold sched.TS_RUNNING_VM; decide)
  have hRV : RunVcpuInv st H.tcbs s := by rw [J.tcbs]; exact J.runVcpu
  have p := faults.handle_fault.rpw (st := st) (ar := ar) hA a (L.curW s) fe (J.faultPlaceA hA hPl)
    (RpW.start (Vc := Z.V) J.sys.sysl J.symL (BXI.blk J.sys.ent.bxi)) I.del.sca I.ts J.ko I.del.vr D.cb hrun hRV
  have h := post_of_okA p hp
  simpa only [WP.uncurry'_pair] using h

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across `set_fault` of the current thread** (a user or VM fault; module docstring). -/
theorem JSyscallA.of_setFaultA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fault} (F : UsrFaultA st (L.curW s) fe ty w0 w1 w2 f)
    {x : Tcb} (hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      (faultWordsA st s (L.curW s) ty w0 w1 w2) a (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f }))
      m := by
  set t := L.curW s with ht_def
  set s1 := faultWordsA st s t ty w0 w1 w2 with hs1
  set x1 : Tcb := { x with tcbFault := some f } with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  have htZ : t ∈ Z.T := J.sr.curT
  have hta : TcbAddr t := J.sr.core.tcbs _ htZ
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have states : StEqA Z.T (L.mem s) σ := fun u hu y hy => (J.ep.at_tcb hu hy).st
  have hr : runnable x.tcbState = true := (runnable_iffA (states _ htZ x hk)).1 J.running
  have w1' : WritesIn st s s1 (FaultWA t) := faultWords_wrG (st := st) J.sr.core.tcbs htZ s ty w0 w1 w2
  have wS : WritesIn st s s1 (SchedStepNWA (st := st) N E Rp Z m σ s) := w1'.mono fun b hb => by
    obtain ⟨K, hK, rfl⟩ := faultWA_eq hb
    refine Or.inl (Or.inr (tcbStepWA_of_off J.sr.core.tcbs htZ K.val ?_ ?_ ?_ ?_
      (field_val hta (by rcases hK with rfl | rfl | rfl | rfl <;> simp)))) <;>
      rcases hK with rfl | rfl | rfl | rfl <;> simp
  have kb : L.ksb s1 = L.ksb s := w1'.1
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) → L.mem s1 (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 h3 => w1'.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2)
      (not_faultWA hta (J.sr.core.tcbs u hu) h1 h3)
  have far : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p hp => by simp [hσ1, hp]
  have hk1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [hσ1]
  have kT : ∀ p y, σ.kheap p = some (.tcb y) → ∃ y1, σ1.kheap p = some (.tcb y1) ∧ y1.tcbState = y.tcbState ∧
      y1.tcbSchedContext = y.tcbSchedContext ∧ y1.tcbMcpriority = y.tcbMcpriority ∧ y1.tcbYieldTo = y.tcbYieldTo ∧
      y1.tcbArch = y.tcbArch ∧ y1.tcbIpcBuffer = y.tcbIpcBuffer ∧ y1.tcbPriority = y.tcbPriority ∧
      y1.tcbIpcframe = y.tcbIpcframe := by
    intro p y hy
    by_cases e : p = specPtr t
    · subst e
      rw [hk] at hy
      cases hy
      exact ⟨x1, hk1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨y, (far p e).trans hy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have kB : ∀ p y1, σ1.kheap p = some (.tcb y1) → ∃ y, σ.kheap p = some (.tcb y) ∧ y1.tcbState = y.tcbState ∧
      y1.tcbSchedContext = y.tcbSchedContext ∧ y1.tcbArch = y.tcbArch ∧ y1.tcbIpcBuffer = y.tcbIpcBuffer ∧
      (p ≠ specPtr t → y1 = y) := by
    intro p y1 hy
    by_cases e : p = specPtr t
    · subst e
      rw [hk1] at hy
      cases hy
      exact ⟨x, hk, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩
    · exact ⟨y1, (far p e).symm.trans hy, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have keepO : ∀ p o, σ.kheap p = some o → (∀ y, o ≠ .tcb y) → σ1.kheap p = some o := fun p o h ho => by
    rw [far p (fun e => by rw [e, hk] at h; exact ho x (Option.some.inj h).symm)]; exact h
  have backO : ∀ p o, σ1.kheap p = some o → (∀ y, o ≠ .tcb y) → σ.kheap p = some o := fun p o h ho => by
    rwa [far p (fun e => by rw [e, hk1] at h; exact ho x1 (Option.some.inj h).symm)] at h
  have HS : SpecSchedA σ σ1 :=
    { kh := fun p => by
        by_cases e : p = specPtr t
        · right; left
          subst e
          exact ⟨x, x1, hk, hk1, ⟨rfl, rfl, rfl⟩⟩
        · exact Or.inl (far p e)
      irqS := rfl
      irqN := rfl
      asid := rfl
      vcur := rfl
      cdt := rfl
      orig := rfl }
  have SSz : SSzA σ σ1 := ssz_updK_tcb σ _ _
  -- P1's facts after the write
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have D := J.decPreA (J.faultSlotA hA hPl) (extra := Array.repeat 3#usize (0#u64 : obj.Slot)) faultExtraA
  have R0 : RpW st H Z.Cs OS Z.V ia ie Ac s s := RpW.start (Vc := Z.V) J.sys.sysl J.symL (BXI.blk J.sys.ent.bxi)
  have h0 := J.sys.sysl.ly.h0
  have hos := J.faultPlaceA hA hPl
  have hT := R0.blk.1.choose_spec.choose_spec.tcbs
  have hset := F.exact s
  have fw := spec_at (faults.set_fault.fw s t fe hT htH) hset
  have blk := spec_at (faults.set_fault.blk (U := ∅) s t fe R0.blk htH (fun b hb => absurd hb (Set.notMem_empty b))
    D.cb) hset
  obtain ⟨R1, -⟩ := R0.dmdK (p := 0#u64) hos.heap hos.os I.del.sca hos.core0 I.del.vr J.ko
    (fun k hk' => by rw [h0] at hk'; cases hk') (DMD.ofFld 0#u64 R0.blk h0 R0.sym R0.sys.vr fw) blk.1
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s1 σ1 m :=
    J7A.of_rpPostA hA hPl J.toJStage3A R1.post (wS.mono fun _ h => Or.inl h)
  have userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s1 := J.sys.ent.user.ksb kb
  have sr : SchedSRA st Z m κ s1 σ1 := SchedSRA.setUsrFaultA J.sr htZ hk hr ty w0 w1 w2 (some f)
  have ep : EpStateRel Z.T E Rp Bf (L.mem s1) σ1 := EpStateRel.setUsrFaultA J.ep J.iplaced.e htZ hk F
  have ntfn : NtfnStateRel N Z.T (L.mem s1) σ1 := by
    refine J.ntfn.frame J.iplaced.n (fun b hb hf => w1'.mem_eq hb fun hw => ?_)
      ⟨fun p y h => keepO p _ h (fun _ e => by cases e), fun p y h => ?_⟩
    · rcases hf with ⟨p, hp, h1, h2⟩ | ⟨u, hu, h⟩
      · obtain ⟨K, hK, rfl⟩ := faultWA_eq hw
        have hv : (wa t K).val = t.val + K.val :=
          field_val hta (by rcases hK with rfl | rfl | rfl | rfl <;> simp)
        have hKv : 3376 ≤ K.val ∧ K.val ≤ 3400 := by rcases hK with rfl | rfl | rfl | rfl <;> simp
        have := J.iplaced.n.disj p hp t htZ
        omega
      · have hua := J.sr.core.tcbs u hu
        have : ∃ K : U64, K.val < 4096 ∧ (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) ∧
            b = wa u K := by
          rcases h with h | h | h | h | h | h
          · exact ⟨3328#u64, by simp, by simp, h.trans (stA_eq u)⟩
          · exact ⟨3336#u64, by simp, by simp, h.trans (tBlockA_eq u)⟩
          · exact ⟨256#u64, by simp, by simp, h.trans (badgeRegA_eq u)⟩
          · exact ⟨3448#u64, by simp, by simp, h.trans (Notif.prioA_eq' u)⟩
          · exact ⟨3496#u64, by simp, by simp, h.trans rfl⟩
          · exact ⟨3504#u64, by simp, by simp, h.trans rfl⟩
        obtain ⟨K, k1, k2, e⟩ := this
        rw [e] at hw
        exact not_faultWA hta hua k1 k2 hw
    · obtain ⟨y1, h1, h2, -, -, -, h3, -, h4, -⟩ := kT p y h
      exact ⟨y1, h1, h2, by unfold badgeOf; rw [h3], h4⟩
  have reply : ReplyStackRelA (L.mem s1) Rp Z.C σ1 (scNameA m) stack := by
    refine J.reply.frame (fun r hr' => ?_) (fun c _ y k h => ⟨y, k, keepO _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := J.iplaced.e.rep r hr'
    have hdis := J.iplaced.e.rt r hr' t htZ
    have key : ∀ o : U64, o.val = 8 ∨ o.val = 16 → L.mem s1 (wa r o) = L.mem s (wa r o) := by
      intro o ho
      have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine w1'.mem_eq (by unfold Aligned; rw [hv]; omega) fun hw => ?_
      obtain ⟨K, hK, e⟩ := faultWA_eq hw
      have ev := congrArg UScalar.val e
      rw [hv, field_val hta (by rcases hK with rfl | rfl | rfl | rfl <;> simp)] at ev
      have : 3376 ≤ K.val ∧ K.val ≤ 3400 := by rcases hK with rfl | rfl | rfl | rfl <;> simp
      omega
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have bufCover : BufCover st Z.T Bf s1 σ1 :=
    BufCover.frameK J.bufCover (fun u hu => by rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp))
      (fun u hu => by
        show capAtA (L.mem s1) (sbWordA u) = capAtA (L.mem s) (sbWordA u)
        unfold capAtA
        rw [sbWordA8_eq, sbWordA_eq, tw u hu (64#u64) (by simp) (by simp) (by simp),
          tw u hu (72#u64) (by simp) (by simp) (by simp)])
      (fun u hu => let ⟨y, hy, _⟩ := J.ep.tcb u hu; ⟨y, hy⟩)
      (fun p y hy => by
        obtain ⟨y1, h1, -, -, -, -, -, h4, -, h5⟩ := kT p y hy
        exact ⟨y1, h1, h5, h4⟩)
  have bufAl : UtBufAlA Z.T σ1 := fun u hu y hy => by
    obtain ⟨y0, h0', -, -, -, hb, -⟩ := kB _ y hy
    rw [hb]; exact J.bufAl u hu y0 h0'
  have idleNe : σ.idleThread ≠ specPtr t := fun e => by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    rw [e, hk] at hy
    cases hy
    rw [hs] at hr
    exact absurd hr (by decide)
  have idleNoFault : IdleNoFaultA m σ1 := fun c hc => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc
    have hcur : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
    have hcc : c = m.curCore := by
      have a : c < 1 := h1 ▸ hc
      have b : m.curCore < 1 := h1 ▸ hcur
      exact (Nat.lt_one_iff.1 a).trans (Nat.lt_one_iff.1 b).symm
    refine ⟨y, ?_, hf⟩
    rw [far _ (by rw [hcc, ← J.sinv.view]; exact idleNe)]
    exact hy
  have mcp : McpRelA Z.T m (L.mem s1) σ1 :=
    J.mcp.congrA (fun u hu => ⟨tw u hu _ (by simp) (by simp) (by simp), tw u hu _ (by simp) (by simp) (by simp)⟩)
      fun u hu y hy => by
        obtain ⟨y1, h1, -, -, h2, -, hf⟩ := kT _ y hy
        exact ⟨y1, h1, h2, hf⟩
  have ye : ∀ u ∈ Z.T, L.mem s1 (yieldA u) = L.mem s (yieldA u) :=
    fun u hu => by unfold yieldA; exact tw u hu _ (by simp) (by simp) (by simp)
  have yieldRel : YieldRelA Z.T Z.C m (L.mem s1) σ1 := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := J.yieldRel.tcb u hu
      obtain ⟨y1, h1, -, -, -, h2, -⟩ := kT _ y hy
      exact ⟨y1, h1, by rw [ye u hu, h2]; exact e⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc u hu h
      exact ⟨hC, y, k, keepO _ _ hy (fun _ e => by cases e), e⟩
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc y k (backO _ _ h (fun _ e => by cases e)) p hp
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have sact : SActA σ := by
    refine ⟨fun u hu => absurd hu (J.noSwitch u), x, by rw [ct]; exact hk, ?_⟩
    cases hs : x.tcbState with
    | ext e =>
      exfalso
      apply J.toJStage3EntryA.curNotVmA
      apply UScalar.eq_of_val_eq
      rw [(J.ep.at_tcb htZ hk).st, hs]
      rw [hs] at hr
      cases e <;> simp [runnable] at hr ⊢ <;> rfl
    | _ => rw [hs] at hr; simp [runnable] at hr ⊢
  have RK : RefK σ σ1 := by
    refine ⟨rfl, fun p => ?_, ?_⟩
    by_cases e : p = specPtr t
    · rw [e, hk, hk1]
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · rw [far p e]; exact .same _
    · intro g
      refine ⟨fun y k h => ?_, fun hc y k h a => ?_⟩
      · have e : idleScPtr ≠ specPtr t := fun e => by rw [e, hk1] at h; cases h
        rw [far _ e] at h; exact g.1 y k h
      · have e : σ1.curSc ≠ specPtr t := fun e => by rw [e, hk1] at h; cases h
        rw [far _ e] at h; exact g.2 hc y k h a
  have LI : LoopInvA σ1 m n := LoopInvA.refK ⟨J.sinv, J.sidle, sact⟩ RK
  have rvw : ∀ u ∈ Z.T, L.mem s1 (runVcpuA u) = L.mem s (runVcpuA u) :=
    fun u hu => tw u hu 3672#u64 (by simp) (by simp) (by simp)
  have runVcpu : RunVcpuInv st Z.T s1 := fun u hu h => by
    rw [rvw u hu] at h
    rw [show L.mem s1 (stA u) = L.mem s (stA u) by rw [stA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)]
    exact J.runVcpu u hu h
  have blkQ : BlkQueuedA Z.T E N (L.mem s1) σ1 :=
    J.blkQ.keepA (fun u hu => tw u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u _ x' h => by
        obtain ⟨y, hy, hs, -⟩ := kB _ x' h
        exact Or.inr ⟨y, hy, hs.symm⟩)
      (fun p y h => keepO _ _ h (fun _ e => by cases e)) (fun p y h => keepO _ _ h (fun _ e => by cases e))
  have sv : SchedValidA σ1 := by
    have sc : ∀ p, ScActiveAtA σ p → ScActiveAtA σ1 p := fun p ⟨y, k, e, act⟩ =>
      ⟨y, k, keepO _ _ e (fun _ e => by cases e), act⟩
    have tcbAct : ∀ u, (∃ y c, σ.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ c) →
        ∃ y c, σ1.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ1 c :=
      fun u ⟨y, c, e, es, act⟩ => by
        obtain ⟨y1, h1, -, h2, -⟩ := kT _ y e
        exact ⟨y1, c, h1, h2.trans es, sc _ act⟩
    refine ⟨fun d p u hm => ?_, fun e1 e2 => ?_, fun u x' c e1 e2 e3 => ?_, fun u hu => ?_⟩
    · obtain ⟨act, nr⟩ := J.schedValid.rq d p u hm
      exact ⟨tcbAct u act, nr⟩
    · obtain ⟨act, nr⟩ := J.schedValid.act e1 e2
      exact ⟨tcbAct _ act, nr⟩
    rotate_left
    · exact tcbAct u (J.schedValid.rls u hu)
    · obtain ⟨y, hy, hs, hsc, -⟩ := kB _ x' e1
      exact sc _ (J.schedValid.blk u y c hy (hs ▸ e2) (hsc.symm.trans e3))
  exact JStage3A.of_stepFinA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) J.toJStage3A wS HS SSz
    ((QKeepA.upd hk (QObjA.ofTcb (y := x1) rfl)).trans (QKeepA.of_kheap (by rw [hσ1]; rfl) (by rw [hσ1]; exact ⟨rfl, rfl, rfl⟩))) rfl
    (fun _ _ => rfl) (BlkOK.bxi blk.1) R1.sys R1.sym userOK j7 sr ep ntfn reply bufCover bufAl idleNoFault mcp yieldRel
    LI.sinv LI.sidle runVcpu blkQ sv

end

end

end Fl4ProofsA64.P3
