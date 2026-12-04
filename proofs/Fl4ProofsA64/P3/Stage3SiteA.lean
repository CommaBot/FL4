/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the invocation site** of `JSyscallA.invocationA`'s `hScope`.

* `SiteA`: the front end's values (`FrontJA`) and what every scope constructor asks of the slots: the invoked slot
  and the nonzero extra slots are covered slots of `OS`, the caller is not `RunningVM`, the typed heap is placed.
* `JSyscallA.siteA`: the site from FL4's four prefix successes.

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTopA
import Fl4ProofsA64.P3.Stage3PinFrontA
import Fl4ProofsA64.P3.Stage3PinVsA
import Fl4ProofsA64.P3.Stage3PinCnA
import Fl4ProofsA64.P3.Stage3SysPlaceA
import Fl4ProofsA64.P1.MdbIrqH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The invocation site** (module docstring). -/
structure SiteA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (OS : Set U64) (s : S) (σ : State Unit)
    (info : msginfo.MessageInfo) (buf slot : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (mi : MessageInfo)
    (sl : CslotPtr) (c : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (argsU : List U64) :
    Prop where
  F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU
  nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM
  place : PlaceA Z.th (L.ksb s)
  hOS : slot ∈ OS
  cov : SlotCov st OS s slot
  hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS
  hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x

/-- **The site from FL4's prefix successes** (module docstring). -/
theorem JSyscallA.siteA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e)) :
    ∃ mi sl c excaps buffer argsU, SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, F⟩ := J.frontJA einfo ebuf elr eex
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
  have htOS : L.curW s ∈ OS := by
    have h := J.j5.2.1 _ (isSlot_tcbA (i := 0#u64) hth (by simp))
    rwa [slotIdx_zeroA] at h
  have hT := J.toJStage3A.slotTy
  obtain ⟨r, er, hr⟩ := spec_existsA (cspace.lookup_slot.cov hT htOS cptr)
  have hr1 := hr r1 (okinj (er.symm.trans elr))
  obtain ⟨re, ere, hre⟩ := spec_existsA (ipc.lookup_extra_caps.cov hT htOS buf info)
  have hx := hre e (okinj (ere.symm.trans eex))
  exact ⟨mi, sl, c, excaps, buffer, argsU, F, J.toJStage3EntryA.curNotVmA, J.j.1.place, hr1.1, hr1.2,
    fun x h h0 => (hx x h h0).1, fun x h h0 => (hx x h h0).2⟩

end

end

end Fl4ProofsA64.P3
