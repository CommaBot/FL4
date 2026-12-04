/-
P3 (aarch64, A64-P3 Lift 1a): **`ARMPageGetAddress` at record level** (every frame cap): the caller's restart,
then the one-word reply `paddr` (`JStage3A.replyOneA`).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks` (through `decodeFinA`).
-/
import Fl4ProofsA64.P3.Stage3ReplyOneA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.VsArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- FL4's `paddr` of a kernel-window pointer is the spec's `addr_from_pptr`. -/
theorem paddr_specA (fp : U64) :
    (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv = Fl4SpecA64.addrFromPPtr (specPtr fp) := by
  rw [addrFromPPtr_specPtr]
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv.toNat =
      (fp.val + (2 ^ 64 - layout.PPTR_BASE.val)) % 2 ^ 64 := by
    change (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val = _
    simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
      UScalarTy.U64_numBits_eq]
  have h2 : layout.PPTR_BASE.val = fl4PptrBaseA.toNat := by
    unfold layout.PPTR_BASE fl4PptrBaseA; decide
  change (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv.toNat = (fp.bv - fl4PptrBaseA).toNat
  rw [h1, BitVec.toNat_sub, ← h2]
  exact congrArg (· % 2 ^ 64) (Nat.add_comm _ _)

variable (st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n) in
/-- **The result of a one-word reply arm**: the spec decodes `inv`, performs it after the caller's restart with the
one result word, replies (`call`) and resumes the caller; the record holds at some scheduler queues. -/
def ReplyOutA (ar : machine.Arch A) (nA : U64) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (call : Bool)
    (inv : Fl4ArchInvocation) (r : core.result.Result Unit error.Exc × S × A) : Prop :=
  r.1 = .Ok () ∧ ∃ (x : Fl4SpecA64.Tcb) (σ2 σ3 : Fl4SpecA64.State Unit) (w : Fl4SpecA64.Word),
    σ.kheap σ.curThread = some (.tcb x) ∧
    Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
      ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
    (.ok [w], σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) inv).run (stUpdA σ σ.curThread x .restart)).1 ∧
    ((), σ3) ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [w]))
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧ ReplyShapeA σ σ3 x ∧
    ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) r.2.1 r.2.2 σ3 m

/-- **`ARMPageGetAddress` at record level** (module docstring). -/
theorem JSyscallA.getAddrA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hcov : SlotCov st OS s (cslotAddrA cte))
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (len buf : U64) (blk call don fpb : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageGetAddress len (cslotAddrA cte)
        (.Frame fp sz rt dev mp e asid va) blk call don fpb buf extra
      ⦃ r => (fl4ArchDecodeInvocation (Z := Unit) call (archL .armPageGetAddress) args xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ =
          ({(.ok (.spec (.invokePage (.pageGetAddr (specPtr fp)))), σ)}, False) ∧
        ReplyOutA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa m σ call
          (.spec (.invokePage (.pageGetAddr (specPtr fp)))) r ⦄ := by
  have hsl : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨Rq, Nt, extra', sp, P⟩ := RS.pl
  obtain ⟨x, hx, hst, hset, J1, -, -, -⟩ := JStage3A.of_restartCurA J.toJStage3A P RS.sym RS.run
    J.toJStage3EntryA.curNotVmA RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread x .restart with hσ1
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have ct1 : σ1.curThread = σ.curThread := rfl
  have hcur1 : L.curW s1 = L.curW s :=
    specPtr_inj (J1.j.1.sch.curThread.symm.trans (ct1.trans ct))
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hta : TcbAddr (L.curW s) := J.sr.core.tcbs _ htZ
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have far : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem s1 (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) :=
    fun K h1 h2 h3 => mem_wr_ne' sA (field_aligned hta h1 h2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hta hta (by simp) h1 (fun _ => by simpa using Ne.symm h3))
  have hsc1 : L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := far 3464#u64 (by simp) (by simp) (by simp)
  have hiq1 : L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := far 3592#u64 (by simp) (by simp) (by simp)
  have hrq1 : σ1.curThread ∉ σ1.releaseQueue := by
    show σ.curThread ∉ σ.releaseQueue
    rw [ct, J.j.1.rest.rel]; intro hm
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
    have e' : q = L.curW s := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact htZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  set pa := core.num.U64.wrapping_sub fp layout.PPTR_BASE with hpa
  have hprog : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageGetAddress len (cslotAddrA cte)
      (.Frame fp sz rt dev mp e asid va) blk call don fpb buf extra =
      (do let s2 ← vspace.reply1 st s1 (L.curW s) call pa; ok (core.result.Result.Ok (), s2, a)) := by
    rw [decInv_frameA, decode_frame_getAddrA, hst, bind_ok, show layout.paddr fp = ok pa from rfl, bind_ok]
  have hx1 : σ1.kheap σ1.curThread = some (.tcb { x with tcbState := .restart }) := by
    simp [σ1, stUpdA, setObjA]
  have R := J1.replyOneA (ar := ar) (nA := hPl.ipa) hx1 (Or.inl rfl) (by rw [hcur1, hsc1]; exact RS.cur.2.1)
    (by rw [hcur1, hsc1]; exact RS.cur.2.2) (by rw [hcur1, hiq1]; exact RS.cur.1) hrq1 call pa
    (fun s2 h2 σX => by
      have hd : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageGetAddress len (cslotAddrA cte)
          (.Frame fp sz rt dev mp e asid va) blk call don fpb buf extra = ok (core.result.Result.Ok (), s2, a) := by
        rw [hprog, ← hcur1, h2, bind_ok]
      obtain ⟨-, Ac', sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hsl hcov hcap hext hSC
        (lbl := fl4_abi.label.ARMPageGetAddress) (by simp [DecArmS1aEnt, DecArmQH])
        (fun _ h => by cases h) (fun _ h => by cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  rw [hcur1] at R
  obtain ⟨s2, e2, σ3, hrun, ⟨uc, hshape⟩, Q, Rl, J2⟩ := spec_existsA R
  rw [hprog, e2, bind_ok, WP.spec_ok]
  refine ⟨dec_pageGetAddrA _ _ _ _ _ _ _ _ _ _ _, rfl, x, σ1, σ3, pa.bv, hx, hset, ?_, hrun,
    ⟨uc, by rw [hshape]; simp only [σ1, stUpdA, setObjA, Function.update_idem, replyTcbA]⟩, Q, Rl, J2⟩
  rw [show pa.bv = Fl4SpecA64.addrFromPPtr (specPtr fp) from paddr_specA fp]
  exact mem_archPgA (by unfold Fl4SpecA64.performPageInvocation; exact Set.mem_singleton _)

end

end

end Fl4ProofsA64.P3
