/-
P3 (AArch64): SetPACKeys on the extracted TCB invocation path.
[P] The architecture probe agrees with fl4A64Platform.hasPauth, and
next_pac_epoch supplies the epoch word and resulting machine state.
[J] The IPC buffer argument words are aligned and disjoint from the
caller's state and the node scheduler-action word. Register separation
follows from TCB placement.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P1.QueueDecTcb2
import Fl4ProofsA64.P1.MdbDelIn

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

private theorem argRegIndexA {i r : U64} (h : msg.msg_register i = ok r) :
    r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 := by
  have hv {v : U64} (e : ok v = ok r) : r = v := by
    exact (WP.spec_ok (p := fun x => x = v) r).1 (e ▸ (WP.spec_ok _).2 rfl)
  unfold msg.msg_register at h
  split at h
  · rw [hv h]; exact Or.inl (by simp)
  · split at h
    · rw [hv h]; exact Or.inr (Or.inl (by simp))
    · split at h
      · rw [hv h]; exact Or.inr (Or.inr (Or.inl (by simp)))
      · rw [hv h]; exact Or.inr (Or.inr (Or.inr (by simp)))

/-- Restart can update the caller's STATE and its node's scheduler action.
The register and buffer arguments survive both writes. -/
theorem tcbArg_restartA {s s1 : S} {T : Set U64} {ctx : tcb.Ctx} {i : U64}
    (hr : tcb.restart_caller st s = ok s1)
    (ht : L.curW s ∈ T) (hta : TcbAddr (L.curW s))
    (hn : NodePlaced st T s (L.cpu s))
    (hbuf : ¬ i < msg.N_MSG_REGISTERS → ctx.buf ≠ 0#u64 →
      let b := bufWA ctx.buf (wa i 1#u64)
      Aligned b ∧ b ≠ stA (L.curW s) ∧ b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :
    tcb.arg st s1 ctx i = tcb.arg st s ctx i := by
  have hw := W7.R.ST.tcb.restart_caller.sts hn hta
  rw [hr, WP.spec_ok] at hw
  have c0 : layout.node.CUR_THREAD.val < 4288 := by simp
  have a0 : layout.node.SCHED_ACTION.val < 4288 := by simp
  have hcur : L.curW s1 = L.curW s := by
    unfold LawfulStore.curW
    rw [hw.2.1, nodeAt_of_ksb hw.1]
    exact hw.mem_eq (nodeAt_aligned hn c0 (by simp)) fun h =>
      h.elim (node_ne_field hn c0 ht hta (by simp)) (nodeAt_ne hn c0 a0 (by simp))
  unfold tcb.arg
  simp only [cur_thread_ok, hcur, bind_ok]
  unfold msg.syscall_arg
  by_cases hi : i < msg.N_MSG_REGISTERS
  · obtain ⟨r, hr⟩ := msg_register_okA i
    simp only [if_pos hi, hr, bind_ok, tcb_reg_eqA]
    let offset := wa layout.tcb.REGS (core.num.U64.wrapping_mul r 8#u64)
    have hrge : 2 ≤ r.val ∧ r.val ≤ 5 := by rcases argRegIndexA hr with h|h|h|h <;> omega
    have hoff : offset.val = 256 + r.val * 8 := by
      simp [offset, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
        U64.size_def, U64.numBits]
      omega
    have hre : regWA (L.curW s) r = wa (L.curW s) offset := by
      unfold regWA offset
      apply UScalar.eq_of_val_eq
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
      omega
    have hne : stA (L.curW s) ≠ wa (L.curW s) offset :=
      field_ne hta hta (by simp) (by omega) (by simp; omega)
    rw [hre, hw.mem_eq (field_aligned hta (by omega) (by omega)) (fun h =>
      h.elim (Ne.symm hne) (Ne.symm (node_ne_field hn a0 ht hta (by omega))))]
  · rw [if_neg hi, if_neg hi]
    by_cases hb : ctx.buf = 0#u64
    · simp [hb]
    · obtain ⟨ha, hne, hna⟩ := hbuf hi hb
      simp only [bne_iff_ne, if_pos hb, lift, bind_ok, buf_get_eqA]
      rw [hw.mem_eq ha (fun h => h.elim hne hna)]

/-- The key words are stored in ABI order starting at the PAC_KEYS field. -/
def tcbPacKeyAddrA (t : U64) (i : Nat) : U64 :=
  wa (wa t layout.tcb.PAC_KEYS) ⟨BitVec.ofNat 64 (8 * i)⟩

private def pacWritePrefixA (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64)
    (keys : Aeneas.Std.Array U64 10#usize) (n : Nat) : S :=
  (List.range n).foldl (fun q i => L.wr q (tcbPacKeyAddrA t i) (keys.val[i]?.getD 0#u64)) s

/-- Ten key words followed by flags and epoch. The sequence models the Store
writes of a successful call, starting just after the caller's Restart. -/
def tcbPacPostA (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64)
    (keys : Aeneas.Std.Array U64 10#usize) (flags epoch : U64) : S :=
  L.wr (L.wr (pacWritePrefixA st s t keys 10) (wa t layout.tcb.PAC_FLAGS) flags)
    (wa t layout.tcb.PAC_EPOCH) epoch

private theorem pacWritePrefix_succA (s : S) (t : U64) (keys : Aeneas.Std.Array U64 10#usize) (n : Nat) :
    pacWritePrefixA st s t keys (n + 1) =
      L.wr (pacWritePrefixA st s t keys n) (tcbPacKeyAddrA t n) (keys.val[n]?.getD 0#u64) := by
  simp only [pacWritePrefixA, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem tcbWritePacKeys_exactA (s : S) (t : U64) (keys : Aeneas.Std.Array U64 10#usize) :
    tcb.write_pac_keys st s t keys = ok (pacWritePrefixA st s t keys 10) := by
  apply eq_of_spec_fd
  unfold tcb.write_pac_keys tcb.write_pac_keys_loop
  apply loop.spec_decr_nat (measure := fun y => 10 - y.2.2.val)
    (inv := fun y => y.2.1 = t ∧ y.2.2.val ≤ 10 ∧ y.1 = pacWritePrefixA st s t keys y.2.2.val)
  · rintro ⟨q, t', i⟩ ⟨et, hi, eq⟩
    dsimp only at et hi eq
    subst t'
    dsimp only
    unfold tcb.write_pac_keys_loop.body
    by_cases hi' : i < 10#u64
    swap
    · rw [if_neg hi']
      have he : i.val = 10 := by scalar_tac
      exact (WP.spec_ok _).2 (eq.trans (congrArg (pacWritePrefixA st s t keys) he))
    rw [if_pos hi']
    have hi10 : i.val < 10 := by scalar_tac
    simp only [lift, bind_ok]
    step as ⟨addrOffset, haddrOffset⟩
    try simp only [lift, bind_ok]
    have hcast := cast_usize_small (j := i) (by omega)
    have hk : (UScalar.cast .Usize i : Usize).val < keys.val.length := by rw [hcast, keys.property]; simpa
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hk) fun key hkey => ?_
    refine WP.spec_bind (LawfulStore.write_spec q _ key) fun q' e => ?_
    subst q'
    step as ⟨j, hj⟩
    have haddr : addrOffset = ⟨BitVec.ofNat 64 (8 * i.val)⟩ := by
      apply UScalar.eq_of_val_eq
      change addrOffset.bv.toNat = (BitVec.ofNat 64 (8 * i.val)).toNat
      simp [BitVec.toNat_ofNat, haddrOffset]
      omega
    have hword : key = keys.val[i.val]?.getD 0#u64 := by
      rw [List.getElem?_eq_getElem (by rw [keys.property]; simpa)]
      simpa [hcast] using hkey
    have hnext : j.val = i.val + 1 := by omega
    have hq : L.wr q (wa (wa t layout.tcb.PAC_KEYS) addrOffset) key =
        pacWritePrefixA st s t keys j.val := by
      rw [hnext, pacWritePrefix_succA, eq, haddr, hword]
      rfl
    first
      | exact ⟨⟨rfl, by omega, hq⟩, by omega⟩
      | exact ⟨⟨by omega, hq⟩, by omega⟩
      | exact ⟨by omega, hq, by omega⟩
      | simp only [hnext, hq] <;> omega
  · exact ⟨rfl, by change (0#u64 : U64).val ≤ 10; decide, rfl⟩

private theorem pacKeyAddr_valA {t : U64} (hta : TcbAddr t) {i : Nat} (hi : i < 10) :
    (tcbPacKeyAddrA t i).val = t.val + 1696 + 8 * i := by
  unfold tcbPacKeyAddrA
  rw [core.num.U64.wrapping_add_val_eq, field_val hta (by simp)]
  have hfit := hta.fits
  change (t.val + layout.tcb.PAC_KEYS.val + (BitVec.ofNat 64 (8 * i)).toNat) % _ = _
  simp [BitVec.toNat_ofNat, U64.size_def, U64.numBits]
  omega

/-- The Store frame of the PAC tail covers just the twelve adjacent words. -/
theorem tcbPacPost_frameA (s : S) (t : U64) (hta : TcbAddr t)
    (keys : Aeneas.Std.Array U64 10#usize) (flags epoch : U64) :
    L.FrameOut s (tcbPacPostA st s t keys flags epoch) (t.val + 1680) 96 := by
  have hp : ∀ n ≤ 10, L.FrameOut s (pacWritePrefixA st s t keys n) (t.val + 1680) 96 := by
    intro n
    induction n with
    | zero => intro _; exact LawfulStore.FrameOut.refl _ _ _
    | succ n ih =>
      intro hn
      rw [pacWritePrefix_succA]
      refine (ih (by omega)).trans (LawfulStore.FrameOut.wr ?_ ?_)
      · unfold Aligned
        rw [pacKeyAddr_valA hta (by omega)]
        have := hta.align
        omega
      · rw [pacKeyAddr_valA hta (by omega)]
        omega
  unfold tcbPacPostA
  have f₁ : layout.tcb.PAC_FLAGS.val = 1680 := by simp
  have f₂ : layout.tcb.PAC_EPOCH.val = 1688 := by simp
  refine ((hp 10 (by decide)).trans
    (LawfulStore.FrameOut.wr (field_aligned hta (by omega) (by omega)) ?_)).trans
    (LawfulStore.FrameOut.wr (field_aligned hta (by omega) (by omega)) ?_)
  · rw [field_val hta (by omega), f₁]
    omega
  · rw [field_val hta (by omega), f₂]
    omega

/-- FL4's PAC probe and epoch call are explicit [P] premises. The key
arguments come from the entry state and are read again after Restart. -/
theorem tcbSetPacKeys_exactA {s s1 : S} {a a' : A} {t flags epoch : U64} {ctx : tcb.Ctx}
    {T : Set U64} (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : U64)
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ ctx.length < 11#u64)
    (hflags : tcb.arg st s ctx 0#u64 = ok flags)
    (hmask : flags &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64)
    (hprobe : flags ≠ 0#u64 → ar.has_pauth a = ok fl4A64Platform.hasPauth)
    (hsupported : flags ≠ 0#u64 → fl4A64Platform.hasPauth = true)
    (hepoch : ar.next_pac_epoch a = ok (epoch, a'))
    (hr : tcb.restart_caller st s = ok s1)
    (ht : L.curW s ∈ T) (hta : TcbAddr (L.curW s)) (hn : NodePlaced st T s (L.cpu s))
    (hbuf : ∀ i : U64, i.val < 11 → ¬ i < msg.N_MSG_REGISTERS → ctx.buf ≠ 0#u64 →
      let b := bufWA ctx.buf (wa i 1#u64)
      Aligned b ∧ b ≠ stA (L.curW s) ∧ b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)
    (h0 : tcb.arg st s ctx 1#u64 = ok k0) (h1 : tcb.arg st s ctx 2#u64 = ok k1)
    (h2 : tcb.arg st s ctx 3#u64 = ok k2) (h3 : tcb.arg st s ctx 4#u64 = ok k3)
    (h4 : tcb.arg st s ctx 5#u64 = ok k4) (h5 : tcb.arg st s ctx 6#u64 = ok k5)
    (h6 : tcb.arg st s ctx 7#u64 = ok k6) (h7 : tcb.arg st s ctx 8#u64 = ok k7)
    (h8 : tcb.arg st s ctx 9#u64 = ok k8) (h9 : tcb.arg st s ctx 10#u64 = ok k9) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPACKeys t ctx =
      ok (.Ok (), tcbPacPostA st s1 t
        (Array.make 10#usize [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]) flags epoch, a') := by
  have harg (i : U64) (hi : i.val < 11) :
      tcb.arg st s1 ctx i = tcb.arg st s ctx i :=
    tcbArg_restartA hr ht hta hn (hbuf i hi)
  rw [tcbSetPACKeys_programA hst]
  unfold tcb.decode_arch tcb.decode_set_pac_keys
  simp only [ite_true, if_neg hlen, hflags, bind_ok, lift, hmask, bne_self_eq_false,
    Bool.false_eq_true, ite_false]
  have htail (i : U64) (hi : i.val < 11) (x : U64) (e : tcb.arg st s ctx i = ok x) :
      tcb.arg st s1 ctx i = ok x := (harg i hi).trans e
  by_cases hz : flags = 0#u64
  · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, hr, bind_ok,
      htail _ (by decide) _ h0, htail _ (by decide) _ h1, htail _ (by decide) _ h2,
      htail _ (by decide) _ h3, htail _ (by decide) _ h4, htail _ (by decide) _ h5,
      htail _ (by decide) _ h6, htail _ (by decide) _ h7, htail _ (by decide) _ h8,
      htail _ (by decide) _ h9, tcbWritePacKeys_exactA, lift, L.write_eq, hepoch,
      uncurry_apply_pair, tcbPacPostA]
  · have hb : (flags != 0#u64) = true := bne_iff_ne.mpr hz
    simp only [hb, ite_true, hprobe hz, hsupported hz, hr, bind_ok,
      htail _ (by decide) _ h0, htail _ (by decide) _ h1, htail _ (by decide) _ h2,
      htail _ (by decide) _ h3, htail _ (by decide) _ h4, htail _ (by decide) _ h5,
      htail _ (by decide) _ h6, htail _ (by decide) _ h7, htail _ (by decide) _ h8,
      htail _ (by decide) _ h9, tcbWritePacKeys_exactA, lift, L.write_eq, hepoch,
      uncurry_apply_pair, tcbPacPostA]

end
end Fl4ProofsA64.P3
