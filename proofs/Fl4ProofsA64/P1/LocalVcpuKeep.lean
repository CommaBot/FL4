/-
# P1 (AArch64): what a local syscall entry's prefix keeps (line p2a64, ARMVCPURun)

The read-congruence facts the AArch64 `ARMVCPURun` local entries (`P1/LocalVcpuRun.lean`) need, none of
which AArch64 had yet. The ones that do not depend on the architecture are the x86_64 text over
`Fl4CoreA64` (the CSpace walk, `obj.Slot.cap`, `obj.Tcb.reg` / `set_reg` and `msg.msg_info` are the same
extracted text on both; each item names its x86_64 source). The prefix lemma is AArch64's own:

* `eq_bind_imp`, `eq_bind_imp'`, `eq_ite_imp` (x86_64 `P1/FastRR.lean`);
* `cnSlot`, `rabLoop_unfold`, `sub1_lt` (`P1/RabCongr.lean`); `rab_body_congr2`, `rab_body_cont2`,
  `rab_body_done2`, `rab_loop_congr2`, `rab_loop_slot`, `CapSW`, `CnOff` [J] (`P1/FastRRLk.lean`);
* `regA`, `reg_ok`, `regA_val`, `regA_eq` (`P1/FastRRFoot.lean`); `cur_time_ok`, `node_get_ok`
  (`P1/FastFaultInv.lean`); `flags_ok` (`P1/FastLocalDecline.lean`);
* `ctA`, `cnA`, `utW`, `ct_cn`, `update_timestamp_ok` (`P1/FastVmDecline.lean`); `utW_ksb`, `utW_cpu`,
  `utW_mem` (`P1/FastLocalDecline.lean`); `tcb_word_ne`, `tcb_node_ne` (`P1/LocalTimer.lean`);
* **`lvr_prefix`** (x86_64 `inv_prefix` / `lt_prefix`): AArch64's syscall prefix (`FAULT_IP`, register 34
  at offset 528, `update_timestamp`) writes only that word and the core's `CUR_TIME` / `CONSUMED`; so the
  current thread, every other word of its TCB and every word outside the TCBs and nodes are kept;
* `reg_keepK`, `lookup_slot_keep` (`P1/LocalInv.lean`), `found_cap_keep` (`P1/LocalTimer.lean`) with the
  AArch64 offset 528;
* `cap_ne_vcpu` (`P1/LocalVmCap.lean`, over AArch64's `Cap`).

Named premise: `CnOff` [J] (as on x86_64, a definition used as a hypothesis). No other premises.
-/
import Fl4ProofsA64.P1.FastVmLocal
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-! ## Goal-directed eliminations (x86_64 `P1/FastRR.lean`) -/

theorem eq_bind_imp {α β : Type _} {m : Result α} {f : α → Result β} {y : β} {G : Prop}
    (h : ∀ x, m = ok x → f x = ok y → G) : Std.bind m f = ok y → G := fun hb => by
  obtain ⟨x, e, hx⟩ := bind_eq_ok hb; exact h x e hx

theorem eq_bind_imp' {α β : Type _} {m : Result α} {f : α → Result β} {y : β} {G : Prop}
    (h : ∀ x, m = ok x → f x = ok y → G) : (m >>= f) = ok y → G := eq_bind_imp h

theorem eq_ite_imp {β : Type _} {c : Prop} [Decidable c] {x z : Result β} {y : β} {G : Prop}
    (h1 : c → x = ok y → G) (h2 : ¬ c → z = ok y → G) : (if c then x else z) = ok y → G := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

/-! ## The CSpace walk's read congruence (x86_64 `P1/RabCongr.lean`, `P1/FastRRLk.lean`) -/

section
variable {S : Type _} (st : machine.Store S)

/-- The slot `off` of the CNode at `p` (what `obj.Slot.index` returns). -/
abbrev cnSlot (p off : U64) : U64 := core.num.U64.wrapping_add p (core.num.U64.wrapping_mul off layout.cte.SIZE)

theorem rabLoop_unfold (s : S) (cap : capability.Cap) (cptr n fuel : U64) :
    cspace.resolve_address_bits_loop st cap s cptr n fuel =
      (do
        let r ← cspace.resolve_address_bits_loop.body st s cptr cap n fuel
        match r with
        | ControlFlow.cont x => cspace.resolve_address_bits_loop st x.1 s cptr x.2.1 x.2.2
        | ControlFlow.done z => ok z) := by
  conv_lhs => unfold cspace.resolve_address_bits_loop; rw [loop]
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b, c⟩ := x; rfl
  | done z => rfl

theorem sub1_lt {f z : U64} (h0 : ¬ f = 0#u64) (h : f - 1#u64 = ok z) : z.val < f.val := by
  have hf : f.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
  obtain ⟨z', hz, hv⟩ := spec_ex_fd (U64.sub_spec (x := f) (y := 1#u64) (by scalar_tac))
  rw [hz] at h
  have e := ok_inj_ff h
  subst e
  simp at hv; omega

/-- The loop body reads only the slots `x &&& mask r` of the CNode it walks. -/
theorem rab_body_congr2 {s s' : S} {cptr n fuel : U64} {cap : capability.Cap}
    (h : ∀ p r gs g, cap = .CNode p r gs g → ∀ m, cspace.mask r = ok m → ∀ x : U64,
      obj.Slot.cap st (cnSlot p (x &&& m)) s' = obj.Slot.cap st (cnSlot p (x &&& m)) s) :
    cspace.resolve_address_bits_loop.body st s' cptr cap n fuel =
      cspace.resolve_address_bits_loop.body st s cptr cap n fuel := by
  cases cap with
  | CNode p r gs g =>
    obtain ⟨m, hm, -⟩ := spec_ex_fd (P0.cspace.mask.p0 r)
    have hp := h p r gs g rfl m hm
    unfold cspace.resolve_address_bits_loop.body
    simp only [obj.Slot.index, lift, bind_ok, cnSlot, hm] at hp ⊢
    simp only [hp]
  | _ => rfl

/-- The walk's step, eliminated goal-first (`rab_body_cont2`, `rab_body_done2`). -/
syntax "rab_walk" : tactic
macro_rules
  | `(tactic| rab_walk) => `(tactic| (repeat' (first
      | (with_reducible_and_instances refine eq_bind_imp (fun _ _ => ?_))
      | (with_reducible_and_instances refine eq_bind_imp' (fun _ _ => ?_))
      | (with_reducible refine eq_ite_imp (fun _ => ?_) (fun _ => ?_))
      | (intro h; simp at h; done))))

set_option maxHeartbeats 1600000 in
/-- A continuing step read a CNode cap from a slot `x &&& mask r` and spent one unit of fuel. -/
theorem rab_body_cont2 {s : S} {cptr n fuel p r gs g : U64} {x : capability.Cap × U64 × U64}
    (h : cspace.resolve_address_bits_loop.body st s cptr (.CNode p r gs g) n fuel = ok (ControlFlow.cont x)) :
    ∃ m y : U64, cspace.mask r = ok m ∧ obj.Slot.cap st (cnSlot p (y &&& m)) s = ok x.1 ∧
      x.2.2.val < fuel.val := by
  obtain ⟨m, hm, -⟩ := spec_ex_fd (P0.cspace.mask.p0 r)
  unfold cspace.resolve_address_bits_loop.body at h
  simp only [obj.Slot.index, lift, bind_ok, bind_tc_ok, hm] at h
  revert h
  rab_walk
  all_goals (intro h; split at h <;> (try (simp at h; done)))
  all_goals
    have e := ok_inj_ff h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    exact ⟨m, _, hm, ‹obj.Slot.cap st _ s = ok _›, sub1_lt ‹¬ fuel = 0#u64› ‹fuel - 1#u64 = ok _›⟩

set_option maxHeartbeats 1600000 in
/-- A step that ends with a found slot found it at `x &&& mask r` of the CNode it walks. -/
theorem rab_body_done2 {s : S} {cptr n fuel p r gs g : U64} {res : cspace.Resolved}
    (h : cspace.resolve_address_bits_loop.body st s cptr (.CNode p r gs g) n fuel =
      ok (ControlFlow.done (core.result.Result.Ok res))) :
    ∃ m y : U64, cspace.mask r = ok m ∧ res.slot = cnSlot p (y &&& m) := by
  obtain ⟨m, hm, -⟩ := spec_ex_fd (P0.cspace.mask.p0 r)
  unfold cspace.resolve_address_bits_loop.body at h
  simp only [obj.Slot.index, lift, bind_ok, bind_tc_ok, hm] at h
  revert h
  rab_walk
  all_goals (intro h; try (split at h <;> (try (simp at h; done))))
  all_goals
    have e := ok_inj_ff h
    simp only [ControlFlow.done.injEq, core.result.Result.Ok.injEq] at e
    subst e
    exact ⟨m, _, hm, rfl⟩

/-- **`resolve_address_bits_loop` read congruence on the indexed slots.** -/
theorem rab_loop_congr2 {s s' : S} {cptr : U64} (C : U64 → U64 → Prop)
    (hag : ∀ p r, C p r → ∀ m, cspace.mask r = ok m → ∀ x : U64,
      obj.Slot.cap st (cnSlot p (x &&& m)) s' = obj.Slot.cap st (cnSlot p (x &&& m)) s)
    (hcl : ∀ p r m x p' r' gs' g', C p r → cspace.mask r = ok m →
      obj.Slot.cap st (cnSlot p (x &&& m)) s = ok (.CNode p' r' gs' g') → C p' r') :
    ∀ (N : Nat) (cap : capability.Cap) (n fuel : U64) (res : core.result.Result cspace.Resolved error.LookupFault),
      fuel.val < N → (∀ p r gs g, cap = .CNode p r gs g → C p r) →
      cspace.resolve_address_bits_loop st cap s cptr n fuel = ok res →
      cspace.resolve_address_bits_loop st cap s' cptr n fuel = ok res := by
  intro N
  induction N with
  | zero => intro _ _ _ _ hf; omega
  | succ N ih =>
    intro cap n fuel res hf hc h
    rw [rabLoop_unfold] at h ⊢
    rw [rab_body_congr2 st (fun p r gs g e => hag p r (hc p r gs g e))]
    obtain ⟨y, hy, hk⟩ := bind_eq_ok h
    rw [hy]; simp only [bind_ok]
    cases y with
    | done z => exact hk
    | cont x =>
      cases cap with
      | CNode p r gs g =>
        obtain ⟨m, y, hm, hoff, hlt⟩ := rab_body_cont2 st hy
        exact ih x.1 x.2.1 x.2.2 res (by omega)
          (fun p' r' gs' g' e => hcl p r m y p' r' gs' g' (hc _ _ _ _ rfl) hm (e ▸ hoff)) hk
      | _ => simp [cspace.resolve_address_bits_loop.body] at hy

/-- **The slot a walk finds is an indexed slot of a CNode of the closure.** -/
theorem rab_loop_slot {s : S} {cptr : U64} (C : U64 → U64 → Prop)
    (hcl : ∀ p r m x p' r' gs' g', C p r → cspace.mask r = ok m →
      obj.Slot.cap st (cnSlot p (x &&& m)) s = ok (.CNode p' r' gs' g') → C p' r') :
    ∀ (N : Nat) (cap : capability.Cap) (n fuel : U64) (res : cspace.Resolved),
      fuel.val < N → (∀ p r gs g, cap = .CNode p r gs g → C p r) →
      cspace.resolve_address_bits_loop st cap s cptr n fuel = ok (core.result.Result.Ok res) →
      ∃ p r m y, C p r ∧ cspace.mask r = ok m ∧ res.slot = cnSlot p (y &&& m) := by
  intro N
  induction N with
  | zero => intro _ _ _ _ hf; omega
  | succ N ih =>
    intro cap n fuel res hf hc h
    rw [rabLoop_unfold] at h
    obtain ⟨y, hy, hk⟩ := bind_eq_ok h
    cases cap with
    | CNode p r gs g =>
      cases y with
      | done z =>
        have ez : z = core.result.Result.Ok res := ok_inj_ff hk
        subst ez
        obtain ⟨m, y, hm, hs⟩ := rab_body_done2 st hy
        exact ⟨p, r, m, y, hc _ _ _ _ rfl, hm, hs⟩
      | cont x =>
        obtain ⟨m, y, hm, hoff, hlt⟩ := rab_body_cont2 st hy
        exact ih x.1 x.2.1 x.2.2 res (by omega)
          (fun p' r' gs' g' e => hcl p r m y p' r' gs' g' (hc _ _ _ _ rfl) hm (e ▸ hoff)) hk
    | _ =>
      simp [cspace.resolve_address_bits_loop.body] at hy
      subst hy; simp at hk

end

/-! ## Word reads, the timestamp update, the prefix -/

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- The address of register `r` of `t`. -/
def regA (t r : U64) : U64 :=
  core.num.U64.wrapping_add (core.num.U64.wrapping_add t layout.tcb.REGS) (core.num.U64.wrapping_mul r 8#u64)

theorem regA_val {t r : U64} (h : TcbAddr t) (hr : r.val < 384) : (regA t r).val = t.val + 256 + 8 * r.val := by
  have := h.fits
  unfold regA
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

theorem regA_eq {t r : U64} (h : TcbAddr t) (hr : r.val < 384) :
    ∃ K : U64, K.val = 256 + 8 * r.val ∧ regA t r = core.num.U64.wrapping_add t K := by
  refine ⟨⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩, ?_, ?_⟩
  · show (BitVec.ofNat 64 (256 + 8 * r.val)).toNat = _
    simp; omega
  · apply UScalar.eq_of_val_eq
    rw [regA_val h hr, tcb_wadd_val h (by show (BitVec.ofNat 64 (256 + 8 * r.val)).toNat < 4096; simp; omega)]
    show _ = t.val + (BitVec.ofNat 64 (256 + 8 * r.val)).toNat
    simp; omega

theorem reg_ok (s : S) (t r : U64) : obj.Tcb.reg st t s r = ok (L.mem s (regA t r)) := by
  unfold obj.Tcb.reg regA; simp only [lift, bind_ok, L.read_eq]

theorem flags_ok (s : S) (t : U64) :
    obj.Tcb.flags st t s = ok (L.mem s (core.num.U64.wrapping_add t 3456#u64)) := by
  unfold obj.Tcb.flags
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.FLAGS.spec]
  simp only [bind_ok, lift, L.read_eq]

theorem node_get_ok (s : S) (c o : U64) : obj.node_get st s c o = ok (L.mem s (L.nodeAt s c o)) :=
  eq_of_spec_fd (obj.node_get.spec s c o)

theorem cur_time_ok (s : S) :
    sched.cur_time st s = ok (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME)) := by
  unfold sched.cur_time; rw [L.cur_cpu_eq]; simp only [bind_ok]
  exact eq_of_spec_fd (obj.node_get.spec (L := L) s _ _)

/-- The core's `CUR_TIME` word. -/
abbrev ctA (s : S) : U64 := L.nodeAt s (L.cpu s) layout.node.CUR_TIME
/-- The core's `CONSUMED` word. -/
abbrev cnA (s : S) : U64 := L.nodeAt s (L.cpu s) layout.node.CONSUMED

/-- `update_timestamp`'s two writes for the clock reading `n` (one domain). -/
def utW (s : S) (n : U64) : S :=
  L.wr (L.wr s (ctA (L := L) s) n) (cnA (L := L) s)
    (core.num.U64.wrapping_add (L.mem s (cnA (L := L) s)) (core.num.U64.wrapping_sub n (L.mem s (ctA (L := L) s))))

theorem ct_cn {T : Set U64} {s : S} (hN : NodePlaced st T s (L.cpu s)) :
    Aligned (ctA (L := L) s) ∧ Aligned (cnA (L := L) s) ∧ ctA (L := L) s ≠ cnA (L := L) s := by
  refine ⟨nodeAt_aligned hN (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]),
    nodeAt_aligned hN (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]), fun e => ?_⟩
  have h := congrArg UScalar.val e
  unfold ctA cnA at h
  rw [nodeAt_val hN (by simp [layout.node.CUR_TIME]), nodeAt_val hN (by simp [layout.node.CONSUMED])] at h
  simp [layout.node.CUR_TIME, layout.node.CONSUMED] at h

theorem update_timestamp_ok {T : Set U64} {s : S} {a a1 : A} {n : U64} (hN : NodePlaced st T s (L.cpu s))
    (hn : ar.now a = ok (n, a1)) : sched.update_timestamp st ar s a = ok (utW (L := L) s n, a1) := by
  obtain ⟨hct, hcn, hne⟩ := ct_cn hN
  unfold sched.update_timestamp
  rw [cur_time_ok]; simp only [bind_ok]
  rw [hn]; simp only [bind_ok, uncurry_apply_pair]
  rw [L.cur_cpu_eq]; simp only [bind_ok]
  rw [eq_of_spec_fd (obj.node_set.spec (L := L) s _ _ _)]; simp only [bind_ok, lift]
  unfold sched.consumed
  rw [L.cur_cpu_eq]; simp only [bind_ok]
  rw [node_get_ok]; simp only [bind_ok]
  rw [eq_of_spec_fd (sched.set_consumed.spec (L := L) _ _)]; simp only [bind_ok]
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  have e1 : L.nodeA (L.wr s (ctA (L := L) s) n) layout.node.CONSUMED = cnA (L := L) s := by
    unfold LawfulStore.nodeA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  have e2 : L.nodeAt (L.wr s (ctA (L := L) s) n) (L.cpu (L.wr s (ctA (L := L) s) n)) layout.node.CONSUMED =
      cnA (L := L) s := by
    rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  have e3 : L.mem (L.wr s (ctA (L := L) s) n) (cnA (L := L) s) = L.mem s (cnA (L := L) s) :=
    mem_wr_ne' hct hcn hne
  simp only [e1, e2, e3]
  first
    | rfl
    | (unfold utW; simp)

theorem utW_ksb (X : S) (n : U64) : L.ksb (utW (L := L) X n) = L.ksb X := by
  unfold utW; simp

theorem utW_cpu (X : S) (n : U64) : L.cpu (utW (L := L) X n) = L.cpu X := by
  unfold utW; simp

theorem utW_mem {T : Set U64} {X : S} (hN : NodePlaced st T X (L.cpu X)) (n : U64) {b : U64} (hb : Aligned b)
    (h1 : b ≠ ctA (L := L) X) (h2 : b ≠ cnA (L := L) X) : L.mem (utW (L := L) X n) b = L.mem X b := by
  obtain ⟨hct, hcn, -⟩ := ct_cn hN
  unfold utW
  rw [mem_wr_ne' hcn hb (Ne.symm h2), mem_wr_ne' hct hb (Ne.symm h1)]

theorem tcb_word_ne {u y K1 K2 : U64} (hu : TcbAddr u) (hy : TcbAddr y) (h1 : K1.val < 4096) (h2 : K2.val < 4096)
    (hne : u = y → K1.val ≠ K2.val) :
    core.num.U64.wrapping_add u K1 ≠ core.num.U64.wrapping_add y K2 := by
  intro e
  have e' := congrArg UScalar.val e
  rw [tcb_wadd_val hu h1, tcb_wadd_val hy h2] at e'
  by_cases huy : u = y
  · subst huy; exact hne rfl (by omega)
  · have hv : u.val ≠ y.val := fun hv => huy (UScalar.eq_of_val_eq hv)
    have := hu.align; have := hy.align
    omega

theorem tcb_node_ne {T : Set U64} {s : S} {c u K o : U64} (hN : NodePlaced st T s c) (huT : u ∈ T) (hu : TcbAddr u)
    (hK : K.val < 4096) (ho : o.val < 4288) :
    core.num.U64.wrapping_add u K ≠ L.nodeAt s c o := by
  intro e
  have e' := congrArg UScalar.val e
  rw [tcb_wadd_val hu hK, nodeAt_val hN ho] at e'
  have := hN.disj u huT
  omega

/-- **AArch64's syscall prefix** (`localvm.syscall_prefix`: the `FAULT_IP` write at offset 528, then
`update_timestamp`): the state after it is `utW` of the written state, it writes only `t`'s `FAULT_IP`
word and the core's `CUR_TIME` / `CONSUMED`, and the current thread is kept (x86_64 `inv_prefix` /
`lt_prefix`). -/
theorem lvr_prefix {T : Set U64} {s s1 s2 : S} {a a2 : A} {t v : U64}
    (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (et : sched.cur_thread st s = ok t) (htT : t ∈ T)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v = ok s1)
    (hu : sched.update_timestamp st ar s1 a = ok (s2, a2)) (hA : P0.ArchTotal ar) :
    s1 = L.wr s (core.num.U64.wrapping_add t 528#u64) v ∧
    WritesIn st s s2 (fun b => b = core.num.U64.wrapping_add t 528#u64 ∨ b = ctA (L := L) s ∨ b = cnA (L := L) s) ∧
    sched.cur_thread st s2 = ok t := by
  have ht' := hT t htT
  obtain ⟨hct, hcn, hne⟩ := ct_cn hN
  have hW1 := obj.Tcb.set_reg.wrK (L := L) s t layout.reg.FAULT_IP v ht' (by simp [layout.reg.FAULT_IP])
  rw [es1, WP.spec_ok] at hW1
  obtain ⟨KF, hKF, e1⟩ := hW1
  have hKF' : KF = 528#u64 := by
    apply UScalar.eq_of_val_eq; rw [hKF]; simp [layout.reg.FAULT_IP]
  subst hKF'
  have aF : Aligned (core.num.U64.wrapping_add t 528#u64) := field_aligned ht' (by simp) (by simp)
  obtain ⟨⟨n, b2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have hN1 : NodePlaced st T s1 (L.cpu s1) := by rw [e1, LawfulStore.cpu_wr]; exact hN.wr
  rw [update_timestamp_ok ar hN1 hn] at hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff hu)
  have ec : ctA (L := L) s1 = ctA (L := L) s := by
    rw [e1]; unfold ctA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  have en : cnA (L := L) s1 = cnA (L := L) s := by
    rw [e1]; unfold cnA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  have hW : WritesIn st s (utW (L := L) s1 n)
      (fun b => b = core.num.U64.wrapping_add t 528#u64 ∨ b = ctA (L := L) s ∨ b = cnA (L := L) s) := by
    refine ⟨?_, ?_, fun b hb hn' => ?_⟩
    · rw [utW_ksb, e1, L.ksb_wr]
    · rw [utW_cpu, e1, LawfulStore.cpu_wr]
    · unfold utW
      rw [ec, en, mem_wr_ne' hcn hb (fun e => hn' (Or.inr (Or.inr e.symm))),
        mem_wr_ne' hct hb (fun e => hn' (Or.inr (Or.inl e.symm))), e1,
        mem_wr_ne' aF hb (fun e => hn' (Or.inl e.symm))]
  refine ⟨e1, hW, ?_⟩
  have vC := nodeAt_val hN (off := layout.node.CUR_THREAD) (by simp [layout.node.CUR_THREAD])
  have vb := nodeAt_val hN (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
  have vn := nodeAt_val hN (off := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
  have aC : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
    nodeAt_aligned hN (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have eC : L.nodeAt (utW (L := L) s1 n) (L.cpu (utW (L := L) s1 n)) layout.node.CUR_THREAD =
      L.nodeAt s (L.cpu s) layout.node.CUR_THREAD := by
    rw [hW.2.1, nodeAt_of_ksb hW.1]
  have hm : L.mem (utW (L := L) s1 n) (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) := by
    refine hW.mem_eq aC ?_
    rintro (e | e | e)
    · exact tcb_node_ne hN htT ht' (K := 528#u64) (by simp) (by simp [layout.node.CUR_THREAD]) e.symm
    · have e' := congrArg UScalar.val e; unfold ctA at e'; rw [vC, vb] at e'
      simp [layout.node.CUR_THREAD, layout.node.CUR_TIME] at e'
    · have e' := congrArg UScalar.val e; unfold cnA at e'; rw [vC, vn] at e'
      simp [layout.node.CUR_THREAD, layout.node.CONSUMED] at e'
  rw [cur_thread_ok] at et ⊢
  rw [← ok_inj_ff et]
  unfold LawfulStore.curW; rw [eC, hm]

/-- The prefix's footprint misses every TCB word of `t` but `FAULT_IP`. -/
theorem lvr_tK {T : Set U64} {s s2 : S} {t : U64} (hN : NodePlaced st T s (L.cpu s)) (htT : t ∈ T)
    (ht' : TcbAddr t)
    (hW : WritesIn st s s2 (fun b => b = core.num.U64.wrapping_add t 528#u64 ∨ b = ctA (L := L) s ∨
      b = cnA (L := L) s)) :
    ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
      L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K) := by
  intro K hK h8 hK5
  refine hW.mem_eq (field_aligned ht' hK h8) ?_
  rintro (e | e | e)
  · exact tcb_word_ne ht' ht' hK (by simp) (fun _ => by simp; omega) e
  · exact tcb_node_ne hN htT ht' hK (by simp [layout.node.CUR_TIME]) e
  · exact tcb_node_ne hN htT ht' hK (by simp [layout.node.CONSUMED]) e

/-- The prefix's footprint misses every word outside the TCBs and nodes. -/
theorem lvr_oK {T Cs : Set U64} {s s2 : S} {t : U64} (hN : NodePlaced st T s (L.cpu s)) (hcC : L.cpu s ∈ Cs)
    (htT : t ∈ T) (ht' : TcbAddr t)
    (hW : WritesIn st s s2 (fun b => b = core.num.U64.wrapping_add t 528#u64 ∨ b = ctA (L := L) s ∨
      b = cnA (L := L) s)) :
    ∀ b, OutsideObjs st T Cs s b → L.mem s2 b = L.mem s b := by
  rintro b ⟨hal, oT, oN⟩
  refine hW.mem_eq hal ?_
  have bt := oT t htT
  have bn := oN _ hcC
  have tvF := tcb_wadd_val ht' (o := 528#u64) (by simp)
  have vb := nodeAt_val hN (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
  have vn := nodeAt_val hN (off := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
  rintro (e | e | e) <;> (have e' := congrArg UScalar.val e)
  · rw [tvF] at e'; simp at e'; omega
  · unfold ctA at e'; rw [vb] at e'; simp [layout.node.CUR_TIME] at e'; omega
  · unfold cnA at e'; rw [vn] at e'; simp [layout.node.CONSUMED] at e'; omega

/-- A register other than `FAULT_IP`, across the prefix (x86_64 `reg_keepK`; AArch64's `FAULT_IP` is
register 34). -/
theorem reg_keepK {s s2 : S} {t r : U64} (ht : TcbAddr t) (hr : r.val < 384) (hr' : r.val ≠ 34)
    (tK : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
      L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K)) :
    obj.Tcb.reg st t s2 r = obj.Tcb.reg st t s r := by
  obtain ⟨K, hK, eK⟩ := regA_eq ht hr
  rw [reg_ok, reg_ok, eK, tK K (by omega) (by omega) (by omega)]

/-- A cap-slot word: outside every TCB and node, not a frame word. -/
def CapSW (T Cs Sg : Set U64) (s : S) (b : U64) : Prop := OutsideObjs st T Cs s b ∧ b ∉ Sg

/-- **`CnOff` [J]** (x86_64 `P1/FastRRLk.lean`; l4v `valid_cap` / `cap_table_at` for CNode caps,
`valid_objs`, `pspace_distinct`): the CNode caps reachable from `t`'s CSpace root index only cap-slot
words (`CapSW`, both words of each slot). -/
def CnOff (T Cs Sg : Set U64) (s : S) (t : U64) : Prop :=
  ∀ sl root, obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl → obj.Slot.cap st sl s = ok root →
    ∃ C : U64 → U64 → Prop, (∀ p r gs g, root = .CNode p r gs g → C p r) ∧
      (∀ p r m x p' r' gs' g', C p r → cspace.mask r = ok m →
        obj.Slot.cap st (cnSlot p (x &&& m)) s = ok (.CNode p' r' gs' g') → C p' r') ∧
      (∀ p r m x, C p r → cspace.mask r = ok m →
        CapSW (L := L) T Cs Sg s (cnSlot p (x &&& m)) ∧
        CapSW (L := L) T Cs Sg s (core.num.U64.wrapping_add (cnSlot p (x &&& m)) 8#u64))

/-- **`lookup_slot` across a write that misses `t`'s root slot and the cap-slot words its walk
reaches** (`CnOff`; x86_64 `P1/LocalInv.lean`). -/
theorem lookup_slot_keep {T Cs Sg : Set U64} {s s' : S} {t c : U64} {r : cspace.Resolved}
    (ht' : TcbAddr t) (hCn : CnOff (L := L) T Cs Sg s t)
    (tK : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
      L.mem s' (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K))
    (oK : ∀ b, OutsideObjs st T Cs s b → L.mem s' b = L.mem s b)
    (h : cspace.lookup_slot st s t c = ok (core.result.Result.Ok r)) :
    cspace.lookup_slot st s' t c = ok (core.result.Result.Ok r) := by
  unfold cspace.lookup_slot at h ⊢
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨root, hroot, h⟩ := bind_eq_ok h
  obtain ⟨C, hC0, hcl, hWc⟩ := hCn sl root hsl hroot
  have slotK : ∀ p r, C p r → ∀ m, cspace.mask r = ok m → ∀ x : U64,
      obj.Slot.cap st (cnSlot p (x &&& m)) s' = obj.Slot.cap st (cnSlot p (x &&& m)) s := by
    intro p r hp m hm x
    obtain ⟨h1, h2⟩ := hWc p r m x hp hm
    unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, oK _ h1.1, oK _ h2.1]
  have esl : sl = core.num.U64.wrapping_add t (core.num.U64.wrapping_mul layout.tcb.SLOT_CTABLE layout.cte.SIZE) := by
    simp only [obj.Tcb.slot, lift, bind_ok] at hsl; exact (ok_inj_ff hsl).symm
  have tf := ht'.fits
  have vsl : sl.val = t.val := by
    rw [esl]; simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    all_goals omega
  have e0 : sl = core.num.U64.wrapping_add t 0#u64 := by
    apply UScalar.eq_of_val_eq; rw [vsl, tcb_wadd_val ht' (by decide)]; simp
  have e8 : core.num.U64.wrapping_add sl 8#u64 = core.num.U64.wrapping_add t 8#u64 := by
    apply UScalar.eq_of_val_eq; rw [tcb_wadd_val ht' (by decide)]
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, vsl]; omega
  have hroot' : obj.Slot.cap st sl s' = ok root := by
    rw [← hroot]; unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, e8, e0,
      tK 0#u64 (by decide) (by decide) (by decide), tK 8#u64 (by decide) (by decide) (by decide)]
  rw [hsl]; simp only [bind_ok]
  rw [hroot']; simp only [bind_ok]
  exact rab_loop_congr2 st C slotK hcl 66 root _ 65#u64 _ (by simp) hC0 h

/-- **The slot a lookup found reads the same cap across a write that misses the cap-slot words**
(`CnOff`; x86_64 `P1/LocalTimer.lean`). -/
theorem found_cap_keep {T Cs Sg : Set U64} {s s' : S} {t c : U64} {r : cspace.Resolved}
    (hCn : CnOff (L := L) T Cs Sg s t)
    (oK : ∀ b, OutsideObjs st T Cs s b → L.mem s' b = L.mem s b)
    (h : cspace.lookup_slot st s t c = ok (core.result.Result.Ok r)) :
    obj.Slot.cap st r.slot s' = obj.Slot.cap st r.slot s := by
  unfold cspace.lookup_slot at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨root, hroot, h⟩ := bind_eq_ok h
  obtain ⟨C, hC0, hcl, hWc⟩ := hCn sl root hsl hroot
  have slotK : ∀ p r, C p r → ∀ m, cspace.mask r = ok m → ∀ x : U64,
      obj.Slot.cap st (cnSlot p (x &&& m)) s' = obj.Slot.cap st (cnSlot p (x &&& m)) s := by
    intro p r hp m hm x
    obtain ⟨h1, h2⟩ := hWc p r m x hp hm
    unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, oK _ h1.1, oK _ h2.1]
  obtain ⟨p, r', m, y, hp, hm, hs⟩ := rab_loop_slot st C hcl 66 root _ 65#u64 r (by simp) hC0 h
  rw [hs, slotK p r' hp m hm y]

/-- `c != Cap::Vcpu(v)` answering `false` means `c = Cap::Vcpu(v)` (x86_64 `P1/LocalVmCap.lean`). -/
theorem cap_ne_vcpu {c : capability.Cap} {v : U64}
    (h : core.cmp.PartialEq.ne.trait_default capability.Cap.Insts.CoreCmpPartialEqCap c
      (capability.Cap.Vcpu v) = ok false) : c = capability.Cap.Vcpu v := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  cases c <;>
    simp [capability.Cap.Insts.CoreCmpPartialEqCap, capability.Cap.Insts.CoreCmpPartialEqCap.eq,
      read_discriminant, capability.Cap.read_discriminant, lift, core.cmp.impls.PartialEqU64.eq] at h ⊢ <;>
    first | exact h | (try decide) | simp_all

end

end Fl4ProofsA64.P1
