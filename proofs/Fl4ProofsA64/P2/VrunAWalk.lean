/-
# P2 (AArch64 vcpu run, line P2-A64V gen 2): the `ARMVCPURun` entry body on a guarded store (declines)

`localvm.handle_arm_vcpu_run_local` (as `vrunBodyG`, `P2/VcpuRunProgSrc.lean`; fl4-sync's `local_arm_vcpu_run`)
on any store `gS` answering as `st` on `R` (`GRd`) and writing as `st` on `W` (`GWr`):

* guards of the entry's checks: `msg.msg_info.guard` (P2-A64T's, `P2/FootTimerPre.lean`; gen 4: this module's
  copy removed), `localvm.ntfn_quiet.guard`,
  `localtimer.may_run_here.guard`, `localtimer.current_ok.guard`, `localvm.syscall_prefix.guard`,
  `localvm.lr_error_overlap.guard` (#130's list-register overlap decline), and `ipc.lookup_extra_caps.zero` (with no extra caps the lookup reads nothing, on every store);
* `YRd0 R vc n slot X`: the words the checks read at the entry state (the current thread's `MSG_INFO` / `NEXT_IP`
  registers, `lr_error_overlap`'s `X2` / `X3`, `FLAGS`, `BOUND_NTFN`, scheduling words and `VCPU`, its SC's `REFILL_MAX` / `CORE`, the current SC's
  `CORE`, the VCPU cap slot's two words, `n`'s `TAIL_STATE`, the VCPU's `TCB`, `RUN_CALLER`, `OWNER_CPU`, the
  guest's `STATE` and `VCPU`); after `syscall_prefix` `P2/VexitAWalk.lean`'s `XRd1` and the buffer words;
* `vrTail`: the accepted tail (`vcpu.decode`, the reply, `finish`), `vrTail_fst`;
* **`vrunA_gs_of`**: a run on `st` runs the same on `gS`, given the tail agrees (`hfin`); **`vrunA_dec_gs`**: a
  declined run needs no tail hypothesis.

The accepted tail is not covered here (gen 2 scope: `decode_run` reads another core's node through
`remote_tcb_stall` until the Architect's kernel fix lands). No premises (hypotheses only).
-/
import Fl4ProofsA64.P2.VexitAWalk
import Fl4ProofsA64.P2.VcpuRunProgSrc
import Fl4ProofsA64.P2.FootTimerPre
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable {A : Type} (ar : machine.Arch A)

/-! ## Guards of the entry's checks -/

theorem localvm.ntfn_quiet.guard (s : S) (n : U64)
    (h : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)) :
    localvm.ntfn_quiet gS s n = localvm.ntfn_quiet st s n := by
  unfold localvm.ntfn_quiet
  by_cases hn : n = 0#u64
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn, obj.Ntfn.state.guard (gS := gS) n s (h hn)]

theorem localtimer.may_run_here.guard (s : S) (cpu t : U64) (ha : R (affA t)) (hs : R (stA t))
    (hy : R (yieldA t)) (hv : R (core.num.U64.wrapping_add t 3664#u64)) (hsc : R (scA t))
    (hc : L.mem s (scA t) ≠ 0#u64 → R (scCoreA (L.mem s (scA t)))) :
    localtimer.may_run_here gS s cpu t = localtimer.may_run_here st s cpu t := by
  unfold localtimer.may_run_here
  rw [obj.Tcb.affinity.guard t s ha, obj.Tcb.state.guard t s hs, obj.Tcb.yield_to.guard t s hy,
    vcpu.bound.guard s t hv, obj.Tcb.sc.guard t s hsc, tcb_sc_ok]
  simp only [bind_ok]
  by_cases h0 : L.mem s (scA t) = 0#u64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [obj.Sc.cpu.guard _ s (hc h0)]

theorem localtimer.current_ok.guard (s : S) (cpu ct csc : U64) (ha : R (affA ct)) (hs : R (stA ct))
    (hy : R (yieldA ct)) (hv : R (core.num.U64.wrapping_add ct 3664#u64)) (hsc : R (scA ct))
    (hc : L.mem s (scA ct) ≠ 0#u64 → R (scCoreA (L.mem s (scA ct)))) (hcc : R (scCoreA csc))
    (hi : R (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (hd : R (domA ct))
    (hcd : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN)) :
    localtimer.current_ok gS s cpu ct csc = localtimer.current_ok st s cpu ct csc := by
  unfold localtimer.current_ok
  rw [localtimer.may_run_here.guard s cpu ct ha hs hy hv hsc hc, obj.Tcb.sc.guard ct s hsc,
    obj.Sc.cpu.guard csc s hcc, sched.idle_thread.guard s hi, obj.Tcb.domain.guard ct s hd,
    sched.cur_domain.guard s hcd]

theorem localvm.syscall_prefix.guard (s : S) (a : A) (ct : U64) (h1 : R (regA ct layout.reg.NEXT_IP))
    (h2 : W (regA ct layout.reg.FAULT_IP)) (hr1 : R (ctA (L := L) s)) (hw1 : W (ctA (L := L) s))
    (hr2 : R (cnA (L := L) s)) (hw2 : W (cnA (L := L) s)) :
    localvm.syscall_prefix gS ar s a ct = localvm.syscall_prefix st ar s a ct := by
  unfold localvm.syscall_prefix
  rw [obj.Tcb.reg.guard (gS := gS) ct s _ h1]
  refine bind_guard_congr rfl fun nx _ => ?_
  refine bind_guard_congr rfl fun i _ => ?_
  rw [obj.Tcb.set_reg.guard (gS := gS) ct s _ _ h2, set_reg_ok']
  simp only [bind_ok]
  have e1 : ctA (L := L) (L.wr s (regA ct layout.reg.FAULT_IP) i) = ctA (L := L) s := nd_wr s _ _ _
  have e2 : cnA (L := L) (L.wr s (regA ct layout.reg.FAULT_IP) i) = cnA (L := L) s := nd_wr s _ _ _
  exact sched.update_timestamp.guard (gS := gS) ar _ a (by rw [e1]; exact hr1) (by rw [e1]; exact hw1)
    (by rw [e2]; exact hr2) (by rw [e2]; exact hw2)

/-- `lr_error_overlap ct buf` (#130's list-register overlap check) reads `ct`'s `X2` / `X3` registers and its
buffer slot. -/
theorem localvm.lr_error_overlap.guard (s : S) (ct buf : U64)
    (h2 : R (regA ct layout.reg.X2)) (h3 : R (regA ct layout.reg.X3))
    (hsl : ∀ sl, obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)) :
    localvm.lr_error_overlap gS s ct buf = localvm.lr_error_overlap st s ct buf := by
  have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER =
      ok (core.num.U64.wrapping_add ct (core.num.U64.wrapping_mul layout.tcb.SLOT_BUFFER layout.cte.SIZE)) := by
    simp only [obj.Tcb.slot, lift, bind_ok]
  obtain ⟨hc1, hc2⟩ := hsl _ hs
  unfold localvm.lr_error_overlap
  by_cases hb : buf = 0#u64
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb, msg_register_one, msg_register_zero, hs]
    simp only [bind_ok]
    rw [obj.Tcb.reg.guard (gS := gS) ct s _ h3, obj.Tcb.reg.guard (gS := gS) ct s _ h2,
      obj.Slot.cap.guard (gS := gS) _ s hc1 hc2]

omit L in
/-- With no extra caps, `lookup_extra_caps` returns at once, on every store. -/
theorem ipc.lookup_extra_caps.zero (m : machine.Store S) (s : S) (t buf : U64) {info : msginfo.MessageInfo}
    (h0 : info.extra_caps = 0#u64) :
    ipc.lookup_extra_caps m s t buf info = ok (core.result.Result.Ok ipc.NO_EXTRA_CAPS) := by
  unfold ipc.lookup_extra_caps
  by_cases hb : buf = 0#u64
  · rw [if_pos hb]
  · rw [if_neg hb]
    unfold ipc.lookup_extra_caps_loop
    rw [loop]
    have h00 : ¬ (0#u64 < 0#u64) := by scalar_tac
    simp [ipc.lookup_extra_caps_loop.body, h0, h00]

/-! ## What the checks read -/

variable (R) in
/-- **The words the entry's checks read at the entry state `X`** (current thread `L.curW X`). -/
structure YRd0 (vc n : U64) (slot : U64) (X : S) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X (L.cpu X) o)
  ks : ∀ o : U64, o.val < 256 → o.val % 8 = 0 → R (core.num.U64.wrapping_add (L.ksb X) o)
  mi : R (regA (L.curW X) layout.reg.MSG_INFO)
  /-- `lr_error_overlap`'s message registers (#130). -/
  x2 : R (regA (L.curW X) layout.reg.X2)
  x3 : R (regA (L.curW X) layout.reg.X3)
  nip : R (regA (L.curW X) layout.reg.NEXT_IP)
  fl : R (core.num.U64.wrapping_add (L.curW X) 3456#u64)
  bn : R (core.num.U64.wrapping_add (L.curW X) 3368#u64)
  sta : R (stA (L.curW X))
  aff : R (affA (L.curW X))
  yt : R (yieldA (L.curW X))
  sc : R (scA (L.curW X))
  dom : R (domA (L.curW X))
  inq : R (inqA (L.curW X))
  vb : R (core.num.U64.wrapping_add (L.curW X) 3664#u64)
  smax : L.mem X (scA (L.curW X)) ≠ 0#u64 → R (maxA (L.mem X (scA (L.curW X))))
  scc : L.mem X (scA (L.curW X)) ≠ 0#u64 → R (scCoreA (L.mem X (scA (L.curW X))))
  ccore : R (scCoreA (L.cscW X))
  sl : R slot ∧ R (core.num.U64.wrapping_add slot 8#u64)
  ntq : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)
  vt : vc ≠ 0#u64 → R (core.num.U64.wrapping_add vc vcpu.TCB)
  gst : vc ≠ 0#u64 → L.mem X (core.num.U64.wrapping_add vc vcpu.TCB) ≠ 0#u64 →
    R (stA (L.mem X (core.num.U64.wrapping_add vc vcpu.TCB))) ∧
    R (core.num.U64.wrapping_add (L.mem X (core.num.U64.wrapping_add vc vcpu.TCB)) 3664#u64)
  rc : vc ≠ 0#u64 → R (core.num.U64.wrapping_add vc vcpu.RUN_CALLER)
  oc : vc ≠ 0#u64 → R (core.num.U64.wrapping_add vc vcpu.OWNER_CPU)

/-! ## The accepted tail -/

/-- The accepted tail of an `ARMVCPURun` (after the buffer and extra-caps lookups). -/
def vrTail (m : machine.Store S) (X1 : S) (a1 : A) (ct : U64) (info : msginfo.MessageInfo) (vc buf : U64)
    (e : Array obj.Slot 3#usize) : Result (Bool × S × A) := do
  let length ←
    if info.length > msg.N_MSG_REGISTERS then if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length
    else ok info.length
  let (r1, s2, a2) ← vcpu.decode m ar X1 a1 info.label length vc true buf e
  let (s3, a3) ← vrunPost m s2 a2 ct r1
  let (s4, a4) ← localvm.finish m ar s3 a3
  ok (true, s4, a4)

theorem vrTail_fst {m : machine.Store S} {X1 : S} {a1 : A} {ct : U64} {info : msginfo.MessageInfo} {vc buf : U64}
    {e : Array obj.Slot 3#usize} {r : Bool × S × A} (h : vrTail ar m X1 a1 ct info vc buf e = ok r) :
    r.1 = true := by
  unfold vrTail at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  rw [← ok_inj_ff h]

/-! ## The walk -/

/-- **The `ARMVCPURun` body runs the same on `gS`** (module docstring). -/
theorem vrunA_gs_of {X : S} {a : A} {number : Std.I64} {slot vc n : U64} {hw_ok : Bool} {r : Bool × S × A}
    (D : YRd0 (st := st) R vc n slot X) (hwf : W (regA (L.curW X) layout.reg.FAULT_IP))
    (hwct : W (ctA (L := L) X)) (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, localvm.syscall_prefix st ar X a (L.curW X) = ok (X1, a1) →
      L.cpu X1 = L.cpu X ∧ XRd1 (st := st) R (L.cscW X) X1 ∧
      R (core.num.U64.wrapping_add (L.curW X) 3512#u64) ∧
      ∀ sl, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64))
    (hfin : ∀ X1 a1 info buf e, localvm.syscall_prefix st ar X a (L.curW X) = ok (X1, a1) →
      vrTail ar st X1 a1 (L.curW X) info vc buf e = ok r → vrTail ar gS X1 a1 (L.curW X) info vc buf e = ok r)
    (h : vrunBodyG st ar X a number slot vc n hw_ok = ok r) :
    vrunBodyG gS ar X a number slot vc n hw_ok = ok r := by
  have nd := D.nd
  unfold vrunBodyG at h ⊢
  revert h
  rw [sched.cur_thread.guard (gS := gS) X (nd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))]
  refine tr_bind_same (fun ct et => ?_)
  have e1 : ct = L.curW X := ok_inj_ff (et.symm.trans (eq_of_spec_fd (sched.cur_thread.spec X)))
  subst e1
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  rw [msg.msg_info.guard (gS := gS) X _ D.mi]
  refine tr_bind_same (fun info _ => ?_)
  simp only [num_domains_ne_one_false, Bool.false_eq_true, ↓reduceIte]
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [obj.Tcb.flags.guard (gS := gS) _ X D.fl]
  refine tr_bind_same (fun i _ => ?_)
  refine tr_bind_same (fun i1 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  refine tr_ite (fun _ h' => h') (fun hx0 => ?_)
  refine tr_ite (fun _ h' => h') (fun hv0 => ?_)
  rw [obj.Slot.cap.guard (gS := gS) slot X D.sl.1 D.sl.2]
  refine tr_bind_same (fun c _ => ?_)
  refine tr_bind_same (fun b _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [obj.Tcb.bound_ntfn.guard (gS := gS) _ X D.bn]
  refine tr_bind_same (fun i2 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [localvm.ntfn_quiet.guard (gS := gS) X n D.ntq]
  refine tr_bind_same (fun b1 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [localvm.vcpu_guest.guard (gS := gS) X vc D.vt]
  refine tr_bind_same (fun guest eg => ?_)
  have eg' : guest = L.mem X (core.num.U64.wrapping_add vc vcpu.TCB) := by
    unfold localvm.vcpu_guest at eg
    rw [if_neg hv0] at eg
    simp only [lift, bind_ok, L.read_eq] at eg
    exact (ok_inj_ff eg).symm
  refine tr_bind_same (fun b2 eb2 => ?_)
  refine tr_ite (fun _ h' => h') (fun hb2 => ?_)
  have hg0 : L.mem X (core.num.U64.wrapping_add vc vcpu.TCB) ≠ 0#u64 := by
    intro e0; apply hb2
    rw [is_null_ok, eg', e0] at eb2
    rw [← ok_inj_ff eb2]; simp
  obtain ⟨hgs, hgv⟩ := D.gst hv0 hg0
  subst eg'
  refine tr_bind_same (fun b3 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [obj.Tcb.state.guard (gS := gS) _ X hgs]
  refine tr_bind_same (fun i3 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [vcpu.bound.guard (gS := gS) X _ hgv]
  refine tr_bind_same (fun i4 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  simp only [lift, bind_ok]
  rw [gst_read (g := gS) (D.rc hv0)]
  refine tr_bind_same (fun i6 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [gst_read (g := gS) (D.oc hv0)]
  refine tr_bind_same (fun i8 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [sched.cur_sc.guard (gS := gS) X (nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))]
  refine tr_bind_same (fun csc ecsc => ?_)
  have e2 : csc = L.cscW X := ok_inj_ff (ecsc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec X)))
  subst e2
  rw [localtimer.current_ok.guard (gS := gS) X _ _ _ D.aff D.sta D.yt D.vb D.sc D.scc D.ccore
    (nd _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) D.dom
    (D.ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]))]
  refine tr_bind_same (fun b4 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [obj.Tcb.state.guard (gS := gS) _ X D.sta]
  refine tr_bind_same (fun i10 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [sched.is_schedulable.guardC (gS := gS) X _ D.sta D.sc D.smax D.inq]
  refine tr_bind_same (fun b5 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [localtimer.sched_quiet.guard (gS := gS) X _
    (nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
    (D.ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
    (nd _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))
    (nd _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]))]
  refine tr_bind_same (fun b6 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [localvm.syscall_prefix.guard (gS := gS) ar X a _ D.nip hwf
    (nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])) hwct
    (nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) hwcn]
  refine tr_bind_same (fun y ep => ?_)
  obtain ⟨X1, a1⟩ := y
  obtain ⟨hcpu, D1, hib, hbs⟩ := hmid X1 a1 ep
  try simp only [uncurry_apply_pair]
  rw [sched.cur_time.guard (gS := gS) X1 (D1.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
  refine tr_bind_same (fun now _ => ?_)
  rw [sched.consumed.guard (gS := gS) X1 (D1.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
  refine tr_bind_same (fun i11 _ => ?_)
  rw [sporadic.sufficient.guard (gS := gS) ar X1 a1 _ _ D1.suf]
  refine tr_bind_same (fun b7 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [← hcpu, localvm.awaken_quiet.guard (gS := gS) X1 now
    (D1.nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) D1.td
    (D1.nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) D1.rs
    (D1.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
  refine tr_bind_same (fun b8 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [msg.lookup_ipc_buffer.guard (gS := gS) X1 false _ hib hbs]
  refine tr_bind_same (fun buf _ => ?_)
  rw [localvm.lr_error_overlap.guard (gS := gS) X1 _ buf D.x2 D.x3 hbs]
  refine tr_bind_same (fun b9 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  have hx : info.extra_caps = 0#u64 := by
    by_contra hne; exact hx0 (bne_iff_ne.mpr hne)
  rw [ipc.lookup_extra_caps.zero gS X1 _ buf hx, ipc.lookup_extra_caps.zero st X1 _ buf hx]
  simp only [bind_ok]
  exact hfin X1 a1 info buf _ ep

/-- **A declined `ARMVCPURun` runs the same on `gS`**: it never reaches the accepted tail. -/
theorem vrunA_dec_gs {X : S} {a : A} {number : Std.I64} {slot vc n : U64} {hw_ok : Bool} {r : Bool × S × A}
    (D : YRd0 (st := st) R vc n slot X) (hwf : W (regA (L.curW X) layout.reg.FAULT_IP))
    (hwct : W (ctA (L := L) X)) (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, localvm.syscall_prefix st ar X a (L.curW X) = ok (X1, a1) →
      L.cpu X1 = L.cpu X ∧ XRd1 (st := st) R (L.cscW X) X1 ∧
      R (core.num.U64.wrapping_add (L.curW X) 3512#u64) ∧
      ∀ sl, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64))
    (h : vrunBodyG st ar X a number slot vc n hw_ok = ok r) (hn : r.1 ≠ true) :
    vrunBodyG gS ar X a number slot vc n hw_ok = ok r :=
  vrunA_gs_of ar D hwf hwct hwcn hmid (fun _ _ _ _ _ _ hk => absurd (vrTail_fst ar hk) hn) h

end

end Fl4ProofsA64.P2.PathObl
