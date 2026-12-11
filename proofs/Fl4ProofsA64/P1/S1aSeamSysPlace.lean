/-
P1 (aarch64, Wave 36 slot 3): **`SysPlace` after a TCB slot install and after the `SetTimeoutEndpoint` / `SetSchedParams` decodes**
(the `SysPlace` part of those arms' `snRun`).

`SysPlace` depends on the state only through `ty : SlotTy` and `wu` (the kernel base). `DelR` carries both, and
`tcb.install_tcb_cap.delR` gives `DelR` whatever the old capability is, so nothing about `SlotTy` is proved anew.

* `SysPlace.ofDelR`, `SysPlace.ofKeep`, `SysPlace.ofInstall`.
* `syscall.decode_invocation.{tmo,ssp}_sysPlace`: `SysPlace` at the end of the two Thread arms (stall, restart, install, scheduling tail).

Named premises: those of `S1aChainD.tmoKD` / `.sspKD` ([P] `P0.ArchTotal`, `hPl : ArchPlat ar`; [S] the old handler slot holds `Null` or
an endpoint, and `SnMcp` for `SetSchedParams`). No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aSeamKDec

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "SP" q => SysPlace st H Cs H.frame H.replies H.ntfns OS q extra slot

/-- `SysPlace` at any state reached by `DelR` from one with the same kernel base. -/
theorem SysPlace.ofDelR {p s0 q : S} (P : SP p) (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 q)
    (base : L.ksb p = L.ksb s0) : SP q :=
  { heap := P.heap, os := P.os, win := P.win, ty := R.jv.1.2, core0 := P.core0, ext := P.ext, src := P.src,
    slotw := P.slotw, wu := by rw [R.jv.ksb, ← base]; exact P.wu }

/-- `SysPlace` across writes that keep the kernel base and the `OS` slots. -/
theorem SysPlace.ofKeep {q r : S} (P : SP q) (base : L.ksb r = L.ksb q) (keep : OSKeep st OS q r) : SP r :=
  { heap := P.heap, os := P.os, win := P.win, ty := P.ty.keep keep, core0 := P.core0, ext := P.ext, src := P.src,
    slotw := P.slotw, wu := by rw [base]; exact P.wu }

/-- **A TCB slot install keeps `SysPlace`** (`delR`'s premises). -/
theorem SysPlace.ofInstall {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (P : SP s) {a : A} {target tslot index src : U64}
    {nc : capability.Cap} (ht : target ∈ H.tcbs) (hi : index.val < 7) (hi2 : index.val ≠ 2) (hslot : tslot ∈ OS)
    (hsrc : src ≠ 0#u64 → src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) (hi5 : index.val ≠ 5) :
    tcb.install_tcb_cap st ar s a target tslot index nc src ⦃ r => SP r.2.1 ⦄ :=
  WP.spec_mono (tcb.install_tcb_cap.delR I R ht hi hi2 hslot hsrc hnc hi5)
    fun _ d => SysPlace.ofDelR P d R.jv.ksb

set_option maxHeartbeats 4000000 in
/-- **`SysPlace` at the end of `SetTimeoutEndpoint`'s decode.** -/
theorem syscall.decode_invocation.tmo_sysPlace (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hth : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s1 _ => SP s1 ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  have J := J0.withVsZ z0
  have ht := Dp.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_TIMEOUT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hi2 : layout.tcb.SLOT_TIMEOUT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hi5 : layout.tcb.SLOT_TIMEOUT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  refine syscall.decode_invocation.tcbG (Φ := fun q => SP q) P a len blk call don fp buf fun _ _ e => ?_
  refine tcb.decode.tmoStall hA J Dp (e.trans hl) (Q := fun q => SP q) fun _ _ h1 d1 ds1 vk1 => ?_
  exact WP.spec_mono (tcb.decode_set_timeout_endpoint.armInG J J z0.withVsZ D.ch.r2.poolCaps.toIdx Dp P D.ch.sys
    D.ch.sym h1 d1 ds1 vk1 (Φ := fun q => SP q)
    (fun _ _ h hq hr _ keep => h.ofKeep (hr.trans hq.symm) keep)
    (fun _ _ _ _ h Rq _ _ _ _ hsrc hnc _ => SysPlace.ofInstall J Rq h ht hi hi2 P.src hsrc hnc hi5)
    P hth) fun _ d => d.2.1

set_option maxHeartbeats 4000000 in
/-- **`SysPlace` at the end of `SetSchedParams`' decode.** -/
theorem syscall.decode_invocation.ssp_sysPlace (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hcap : obj.Slot.cap st slot s = ok (.Thread t)) (hmcp : SnMcp st H s)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s1 _ => SP s1 ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  have J := J0.withVsZ z0
  have ht := Dp.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi2 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi5 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  refine syscall.decode_invocation.tcbG (Φ := fun q => SP q) P a len blk call don fp buf fun _ _ e => ?_
  exact WP.spec_mono (tcb.decode.sspV hA D.I J z0.withVsZ D.ch.r2.poolCaps.toIdx Dp P D.ch.sys D.ch.sym D.ch.hks hcap
    hmcp (Dp.bxi.2.1.resume Dp.act) hfh (e.trans hl) (Φ := fun q => SP q) P
    (fun _ _ h hq hr _ keep => h.ofKeep (hr.trans hq.symm) keep)
    (fun _ _ _ _ h Rq _ _ _ _ _ hnc _ hsrc _ =>
      SysPlace.ofInstall J Rq h ht hi hi2 P.src (fun _ => hsrc) hnc hi5))
    fun _ d => d.2.2.2.1

set_option maxHeartbeats 4000000 in
/-- **`SysPlace` and `BlkOK` at the end of `SetSchedParams`' decode** (`ssp_sysPlace` with `ssp_armIn`'s `BlkOK`). -/
theorem syscall.decode_invocation.ssp_sysPlaceBlk (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hcap : obj.Slot.cap st slot s = ok (.Thread t)) (hmcp : SnMcp st H s)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s1 _ =>
      (SP s1) ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  replace R := R.activePools
  refine WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.ssp_sysPlace hA hPl D Dp P hcap hmcp hfh a hl len blk call don fp buf)
    (syscall.decode_invocation.ssp_armIn hA D.I hPl W D.ch.r2.poolCaps.toIdx Dp P D.ch.sys D.ch.sym D.ch.hks hcap R
      D.ch.sep hmcp hfh a hl len blk call don fp buf)) fun r h => ?_
  obtain ⟨_, s1, _⟩ := r
  exact ⟨h.1, h.2.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
