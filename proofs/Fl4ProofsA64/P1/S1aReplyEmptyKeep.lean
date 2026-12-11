/-
P1 (aarch64, A64-P1 Wave-21 slot 2, part 4): **`reply_success_empty` keeps `SysPlace`, `BlkOK`, every `RUN_VCPU` word and the caller's `STATE`** (prefix `rse_`).

Generic lemmas (any state; the start facts are the hypotheses):
* **`obj.Tcb.set_reg.sysPlace`**: a TCB register write (register index `< 384`, a word at offset `256 + 8 r`, below `STATE`) keeps `BlkOK` (`obj.Tcb.set_reg.blk`),
  the placement `SysPlace` (the written word is no `OS` slot word: `OSKeep.of_writes` + `capw_ne_hi`, the state block's base is kept: `SysPlace.keepO`),
  every TCB's `RUN_VCPU` word and the written thread's `STATE` word;
* **`msg.reply_success_empty.sysPlace`**: `reply_success_empty` (the `BADGE` and `MSG_INFO` register writes) keeps all four.

Named premises: none (the start facts `BlkOK`, `SysPlace` are hypotheses). New file only.
-/
import Fl4ProofsA64.P1.S1aSysPlaceCp2
import Fl4ProofsA64.P1.S1aCCallV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

/-- **A TCB register write keeps `BlkOK`, `SysPlace`, the `RUN_VCPU` words and the written thread's `STATE`** (module docstring). -/
theorem obj.Tcb.set_reg.sysPlace {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t r v : U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (ht : t ∈ H.tcbs) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧
        (∀ y ∈ H.tcbs, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y)) ∧ L.mem s' (stA t) = L.mem s (stA t) ⦄ := by
  have q := h.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (obj.Tcb.set_reg.blk s hr h ht) (obj.Tcb.set_reg.wrS s t r v (q.tcbs t ht) hr)) ?_
  rintro s' ⟨⟨hb, hst⟩, K, hK, rfl⟩
  have hal : Aligned (wa t K) := field_aligned (q.tcbs t ht) (by omega) (by omega)
  have w := writesIn_wr (st := st) (s := s) (v := v) hal
  refine ⟨hb, P.keepO (OSKeep.of_writes P.os w fun b hb' hF => capw_ne_hi q hb' ht (K := K) (by omega) (by omega) hF)
    (L.ksb_wr _ _ _), fun y hy => ?_, hst⟩
  unfold runVcpuA
  exact L.mem_wr_ne hal (field_aligned (q.tcbs y hy) (by simp) (by simp))
    (fun e => field_ne (K1 := K) (K2 := 3672#u64) (q.tcbs t ht) (q.tcbs y hy) (by omega) (by simp)
      (fun _ => by first | omega | (simp; omega)) (UScalar.eq_of_val_eq e))

/-- **`reply_success_empty` keeps `BlkOK`, `SysPlace`, the `RUN_VCPU` words and the caller's `STATE`** (module docstring). -/
theorem msg.reply_success_empty.sysPlace {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (ht : t ∈ H.tcbs) :
    msg.reply_success_empty st s t ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧
        (∀ y ∈ H.tcbs, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y)) ∧ L.mem s' (stA t) = L.mem s (stA t) ⦄ := by
  unfold msg.reply_success_empty
  refine WP.spec_bind (obj.Tcb.set_reg.sysPlace (r := layout.reg.BADGE) (v := 0#u64) h P ht
    (by simp [layout.reg.BADGE, layout.reg.X0])) ?_
  rintro s1 ⟨h1, P1, v1, e1⟩
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  exact WP.spec_mono (obj.Tcb.set_reg.sysPlace (r := layout.reg.MSG_INFO) (v := w) h1 P1 ht
    (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s' ⟨h2, P2, v2, e2⟩ =>
      ⟨h2, P2, fun y hy => (v2 y hy).trans (v1 y hy), e2.trans e1⟩

end Fl4ProofsA64.P1.W7.R.ST
