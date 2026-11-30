/-
# P2 (AArch64): the trap arm's entry facts for the syscall entry beside the gate (x86_64 `FaultEntAt`)

x86_64's syscall line (`Fl4Proofs/P2/AccessSyscall.lean` … `SlHereJ.lean`) takes, under the trap arm, P1's
`FaultEntAt` (`Fl4Proofs/P1/FastFinInv.lean`, m61's `FaultEnt` for every accepted check) at the prefix's end state
`X`, with `hrecv` (the handler blocked on receive) and `TimerOK`. AArch64 has no `FaultEntAt`; its trap arm takes
the VM-fault line's bundle instead (`P2/AccessFastFaultU.lean`'s `fastpath.fault.guardH`):

* `VmFootHyps … X` (the VM-fault line's `VmPre.hyp` [J]: `BXI`, the handler cap typed, the user words and the
  buffers placed, `AsidOff`) under the trap arm;
* `RunVcpuInv st T X` (P1's `RunVcpuInv` [J], as `VmPre.rv` / `VmRPre.rv`), for both arms.

What the Sl* chain reads off x86_64's `FaultEntAt` / `hrecv` is a theorem of these here, for a check
`FaultChecks st X t ptr badge dest r` of the current thread `t = L.curW X`:

* `sl_flt_ep`: the handler endpoint is a heap endpoint (`VmFootHyps.cap`);
* `sl_flt_q`: the queue's head `dest` and its successor are TCBs of `T`, blocked on receive on `ptr` (`vm_qf`;
  x86_64 `hrecv` and `FaultEnt.hq`'s members);
* `sl_flt_rp`: the handler's reply object is one of `Rp` (`BXI`'s reply invariant; x86_64 `FaultEntAt`'s `r ∈ Rp`);
* `sl_flt_rv0`: the handler runs no VCPU (`RunVcpuInv`); `rr_rv0`: the same for the ReplyRecv arm's receiver
  (blocked on the reply);
* **`fastpath.fault.guardS`**: `fastpath.fault.guardH` for a faulting thread given as `t` with `L.curW X = t`,
  its `hrv` from `RunVcpuInv`;
* `lp_cur`: the prefix keeps the current thread (`sl_pre_agree`).

Helpers the generated chain uses with x86_64's names and statements: `set_fip_wr` (x86_64 P1
`P1/FastSysLocal.lean`), `obj.Ep.head.spec'` (x86_64 P1 `P1/FastFaultEnt.lean`), and the monotonicity of the
access bundles over AArch64's `FltAcc` / `VmTailAcc` / `VmRootR` (`FltAcc.wmono` / `rmono`, `VmTailAcc.wmono` /
`rmono`, `VmRootR.rmono`, `ScAcc.wmono` / `rmono`; x86_64 `P2/MoveSyscall.lean`, `P2/SlAccL.lean`).

Premises: none of its own (`VmFootHyps`, `RunVcpuInv` are hypotheses; at the path level the [J] fields
`SlPreB.hF` (= `VmPre.hyp`'s bundle) and `SlPreB.hRV` (= `VmPre.rv`)).
-/
import Fl4ProofsA64.P2.AccessFastFaultU
import Fl4ProofsA64.P2.AccessFastRRU
import Fl4ProofsA64.P2.FootSlEntry
import Fl4ProofsA64.P1.RunVcpu
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- `Ep.head` reads the endpoint's head word (x86_64 P1 `obj.Ep.head.spec'`, `P1/FastFaultEnt.lean`). -/
theorem obj.Ep.head.spec' (s : S) (ep : obj.Ep) :
    obj.Ep.head st ep s ⦃ v => v = L.mem s (epHeadA ep) ⦄ := by
  rw [ep_head_ok, WP.spec_ok]

/-- The handler endpoint of an accepted check is a heap endpoint (`VmFootHyps.cap`). -/
theorem sl_flt_ep {X : S} {t ptr badge dest r : U64} (hH : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X)
    (ht : L.curW X = t) (C : FaultChecks st X t ptr badge dest r) : H ptr = some .ep := by
  obtain ⟨sl, x, y, g, gr, hsl, hcap, -⟩ := C.cap
  have h1 := hH.cap
  rw [ht, hsl, WP.spec_ok, hcap, WP.spec_ok] at h1
  exact h1.1 ptr badge x y g gr rfl

/-- **The handler and its successor in the queue** are TCBs of `T` blocked on receive on `ptr` (`vm_qf`). -/
theorem sl_flt_q {X : S} {t ptr badge dest r : U64} (hH : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X)
    (ht : L.curW X = t) (C : FaultChecks st X t ptr badge dest r) :
    ∀ y, (y = dest ∨ ((L.epQ X ptr).end ≠ dest ∧ y = L.mem X (nextA .Ep dest))) →
      y ∈ T ∧ L.mem X (blockA y) = ptr ∧ L.mem X (stA y) = sched.TS_BLOCKED_ON_RECV := by
  have hst1 : L.epState X ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans C.ep)
  have hhd : dest = L.mem X (epHeadA ptr) := ok_inj_ff (C.head.symm.trans (ep_head_ok _ ptr))
  exact vm_qf hH.bxi (sl_flt_ep hH ht C) hst1 hhd

/-- The handler's reply object is one of `Rp` (x86_64 `FaultEntAt`'s `r ∈ Rp`). -/
theorem sl_flt_rp {X : S} {t ptr badge dest r : U64} (hH : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X)
    (ht : L.curW X = t) (C : FaultChecks st X t ptr badge dest r) : r ∈ Rp := by
  obtain ⟨hdT, -, hds⟩ := sl_flt_q hH ht C dest (Or.inl rfl)
  have hrr : r = L.mem X (replyA dest) :=
    ok_inj_ff (C.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ dest)))
  rw [hrr]
  exact (hH.bxi.2.2.1.2.1.recv dest hdT hds (by rw [← hrr]; exact C.r0)).1

/-- The handler runs no VCPU (`RunVcpuInv`: it is blocked on receive). -/
theorem sl_flt_rv0 {X : S} {t ptr badge dest r : U64} (hH : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X)
    (hRV : RunVcpuInv st T X) (ht : L.curW X = t) (C : FaultChecks st X t ptr badge dest r) :
    L.mem X (runVcpuA dest) = 0#u64 := by
  obtain ⟨hdT, -, hds⟩ := sl_flt_q hH ht C dest (Or.inl rfl)
  exact hRV.zero hdT (by rw [hds]; simp [sched.TS_BLOCKED_ON_RECV, sched.TS_RUNNING_VM])

variable {A : Type} (ar : machine.Arch A)

/-- The ReplyRecv arm's receiver runs no VCPU (`RunVcpuInv`: it is blocked on the reply, `RRChecksG.ust`). -/
theorem rr_rv0 {X : S} {a : A} {ty t rptr ep u usc : U64} (hRV : RunVcpuInv st T X)
    (hu : u ∈ T) (C : RRChecksG st ar ty X a t rptr ep u usc) : L.mem X (runVcpuA u) = 0#u64 := by
  obtain ⟨i, ei, hi⟩ := C.ust
  have e1 : i = sched.TS_BLOCKED_ON_REPLY := Classical.not_not.mp (fun h => hi (bne_iff_ne.mpr h))
  have e2 : L.mem X (stA u) = i := ok_inj_ff ((eq_of_spec_fd (obj.Tcb.state.spec (L := L) X u)).symm.trans ei)
  exact hRV.zero hu (by rw [e2, e1]; simp [sched.TS_BLOCKED_ON_REPLY, sched.TS_RUNNING_VM])

/-- The prefix's `FAULT_IP` write (x86_64 P1 `set_fip_wr`, same statement; AArch64's `set_reg` is one write). -/
theorem set_fip_wr {s s1 : S} {t v : U64} (_ht : TcbAddr t)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v = ok s1) : s1 = L.wr s (regA t layout.reg.FAULT_IP) v := by
  unfold obj.Tcb.set_reg at es1
  simp only [lift, bind_ok, L.write_eq] at es1
  exact (ok_inj_ff es1).symm

/-- The prefix keeps the current thread (`sl_pre_agree`). -/
theorem lp_cur (hA : P0.ArchTotal ar) {s X : S} {a a1 : A} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hcT : L.curW s ∈ T) (hP : LocalPre (st := st) ar s a (X, a1)) : L.curW X = L.curW s :=
  (sl_pre_agree (Cs := ∅) ar hA hT hN hcT hP).2.2.2.1

section
variable {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

/-- **The trap arm's fast path on `gS`, the faulting thread given as `t`** (`fastpath.fault.guardH`, with `hrv`
from `RunVcpuInv`). -/
theorem fastpath.fault.guardS (hA : P0.ArchTotal ar) {s : S} {a : A} {t n : U64} (ht : L.curW s = t)
    (hH : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z s) (hRV : RunVcpuInv st T s) (htT : t ∈ T)
    (hy0 : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r → L.mem s (yieldA dest) = 0#u64)
    (hRW : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r →
      FltAcc (L := L) Z R W s t ptr dest r)
    (hSW : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r →
      SWr gS st t sched.TS_BLOCKED_ON_REPLY ∧
        ∀ v, (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING) → SWr gS st dest v)
    {sF : S} {aF : A} (h : fastpath.fault st ar s a t n = ok (true, sF, aF)) :
    fastpath.fault gS ar s a t n = fastpath.fault st ar s a t n := by
  subst ht
  exact fastpath.fault.guardH ar hA hH htT hy0 (fun C => sl_flt_rv0 hH hRV rfl C) hRW hSW h

end


/-! ## Monotonicity of AArch64's access bundles (x86_64 `FltAcc.wmono` / `rmono`, `P2/MoveSyscall.lean`,
`P2/SlAccL.lean`, over AArch64's `FltAcc` / `VmTailAcc`; `ScAcc.wmono` / `rmono` as x86_64's) -/

section
variable {R R' W W' : U64 → Prop}

theorem ScAcc.wmono (hW : ∀ b, W b → W' b) {sc : U64} {sb : Nat}
    (K : ScAcc R W sc sb) : ScAcc R W' sc sb :=
  ⟨K.rd, fun b hb hi => hW _ (K.wr b hb hi), hW _ K.cons⟩

theorem ScAcc.rmono (hR : ∀ b, R b → R' b) {sc : U64} {sb : Nat}
    (K : ScAcc R W sc sb) : ScAcc R' W sc sb :=
  ⟨fun b ha hb => hR _ (K.rd b ha hb), K.wr, K.cons⟩

theorem VmRootR.rmono (hR : ∀ b, R b → R' b) {s : S} {t : U64} (h : VmRootR (L := L) R s t) :
    VmRootR (L := L) R' s t :=
  ⟨h.1, fun q hq hn => h.2 q hq fun hr => hn (hR _ hr)⟩

theorem VmTailAcc.wmono (hW : ∀ b, W b → W' b) {s : S} {d : U64} (K : VmTailAcc (L := L) Z R W s d) :
    VmTailAcc (L := L) Z R W' s d where
  nd o h1 h2 := ⟨(K.nd o h1 h2).1, hW _ (K.nd o h1 h2).2⟩
  dt := K.dt
  vr := K.vr
  dsc0 := K.dsc0
  diq := K.diq
  dyt := K.dyt
  dst := K.dst
  dfi := K.dfi
  dni := hW _ K.dni
  dsw := ⟨hW _ K.dsw.1, hW _ K.dsw.2⟩
  spo := K.spo
  dsc := K.dsc.wmono hW
  csc := K.csc.wmono hW
  tm := K.tm
  rh := K.rh

theorem VmTailAcc.rmono (hR : ∀ b, R b → R' b) {s : S} {d : U64} (K : VmTailAcc (L := L) Z R W s d) :
    VmTailAcc (L := L) Z R' W s d where
  nd o h1 h2 := ⟨hR _ (K.nd o h1 h2).1, (K.nd o h1 h2).2⟩
  dt := hR _ K.dt
  vr := K.vr.rmono hR
  dsc0 := hR _ K.dsc0
  diq := hR _ K.diq
  dyt := hR _ K.dyt
  dst := hR _ K.dst
  dfi := hR _ K.dfi
  dni := K.dni
  dsw := K.dsw
  spo := hR _ K.spo
  dsc := K.dsc.rmono hR
  csc := K.csc.rmono hR
  tm h := hR _ (K.tm h)
  rh h := ⟨hR _ (K.rh h).1, fun b ha hb => hR _ ((K.rh h).2 b ha hb)⟩

theorem FltAcc.wmono (hW : ∀ b, W b → W' b) {s : S} {t ptr dest r : U64}
    (K : FltAcc (L := L) Z R W s t ptr dest r) : FltAcc (L := L) Z R W' s t ptr dest r where
  tl := K.tl.wmono hW
  cd := K.cd
  rhd := K.rhd
  fh := K.fh
  eph := ⟨K.eph.1, hW _ K.eph.2⟩
  ept := ⟨K.ept.1, hW _ K.ept.2⟩
  tfw := ⟨hW _ K.tfw.1, hW _ K.tfw.2.1, hW _ K.tfw.2.2.1, hW _ K.tfw.2.2.2.1, hW _ K.tfw.2.2.2.2.1,
    hW _ K.tfw.2.2.2.2.2.1, hW _ K.tfw.2.2.2.2.2.2⟩
  tf := K.tf
  tfl := K.tfl
  treg := K.treg
  trp := hW _ K.trp
  drp := K.drp
  daf := K.daf
  ddo := K.ddo
  dpr := K.dpr
  dvc := K.dvc
  den := K.den
  dib := K.dib
  dbs := K.dbs
  dw := ⟨hW _ K.dw.1, hW _ K.dw.2⟩
  dreg r hr := hW _ (K.dreg r hr)
  nxt h := hW _ (K.nxt h)
  buf rb hrb hb i hi := hW _ (K.buf rb hrb hb i hi)
  rt := hW _ K.rt

theorem FltAcc.rmono (hR : ∀ b, R b → R' b) {s : S} {t ptr dest r : U64}
    (K : FltAcc (L := L) Z R W s t ptr dest r) : FltAcc (L := L) Z R' W s t ptr dest r where
  tl := K.tl.rmono hR
  cd := hR _ K.cd
  rhd h := ⟨hR _ (K.rhd h).1, hR _ (K.rhd h).2.1, hR _ (K.rhd h).2.2⟩
  fh sl h := ⟨hR _ (K.fh sl h).1, hR _ (K.fh sl h).2⟩
  eph := ⟨hR _ K.eph.1, K.eph.2⟩
  ept := ⟨hR _ K.ept.1, K.ept.2⟩
  tfw := K.tfw
  tf k hk := hR _ (K.tf k hk)
  tfl := hR _ K.tfl
  treg r hr := hR _ (K.treg r hr)
  trp := K.trp
  drp := hR _ K.drp
  daf := hR _ K.daf
  ddo := hR _ K.ddo
  dpr := hR _ K.dpr
  dvc := hR _ K.dvc
  den := hR _ K.den
  dib := hR _ K.dib
  dbs sl h := ⟨hR _ (K.dbs sl h).1, hR _ (K.dbs sl h).2⟩
  dw := K.dw
  dreg := K.dreg
  nxt := K.nxt
  buf := K.buf
  rt := K.rt

end

end

end Fl4ProofsA64.P2.PathObl
