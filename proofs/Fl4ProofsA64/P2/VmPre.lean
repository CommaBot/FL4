/-
# P2 (AArch64): the VM-fault local path's sets and entry facts (#110, Part A)

AArch64's own statement of the sets and the entry facts of `E2E.LocalPath` for
`syscall.handle_vm_fault_local` (`P2/ProgVmF.lean`'s `vmBody`), over `OwnMap.own` and `PathObl`'s permissions:

* `VmRS K Locks s` / `VmWS K Locks s`: the **maximal** read and write sets (every aligned kernel word the
  path may read / write by `own K` at the entry state: `RPerm` / `WPerm` of this core and its locks). With
  them `read_own` / `write_own` hold by definition and the accepted-run obligations reduce to "each access
  is permitted";
* `VmDS s`: what a declined run writes: the core's `CUR_TIME` and `CONSUMED` (`vm_local_decline`: the
  VM-fault entry writes no `FAULT_IP`);
* `VmLayA K` [J]: the layout facts the path reads (the node, TCB, endpoint and reply-object regions, the
  slot and TCB alignment, user words outside the regions and the kernel globals; AArch64 `ks::NODES` =
  223488);
* `VmGlue` [P]: fl4-sync's `local_vm_fault` calls the body only after `lock_object` took the endpoint of
  the current thread's fault-handler cap, read after the entry's `update_timestamp`;
* `VmPre`: `BXI`, `VmLayA`, the layout's base and core count, the heap's TCBs, the current thread homed here
  and `VmGlue`; for the decline (Part A step 3) the entry facts `cscR` (the current SC's `CORE` is this core
  and its refill head lies in its region: `ScRd`), `tmc` (the earliest timer's thread), `rhR` (the release
  head and its SC) and `hEp` (the handler endpoint is a `K.heap` endpoint, its receive-queue head in `T`; gen 8:
  theorems, see below);
  `VmLayA` gained the slot and kernel-global layout facts (`slotw`, `slotf`, `tslot`, `ks`, `ksf`).
  For the accepted path (gen 7, the Architect's ruling of 2026-11-29 18:03Z, x86_64 `VmFPre`'s fields, tags
  and docstrings): `hyp` (P1's fast-path facts after the prefix, `VmFootHyps`, with AArch64's `AsidOff`
  over its 128-entry ASID table), `lk` (the locks of the endpoint and the reply object), `hRp` (reply objects
  typed in the layout) and `hyt` (the dequeued handler's `YIELD_TO` is 0); `VmPre` gained x86_64's user-word
  set parameter `U` (after `Ω`, as `VmFPre`).

Gen 12 (the Architect's ruling of 2026-11-30 00:08Z): an AArch64 TCB has seven cap slots (`SLOT_HIGH_VSPACE` = 6,
`NUM_SLOTS` = 7, `arch/aarch64/layout.rs`), so `VmLayA.tcbw` starts at offset 224 (x86_64: 192) and `tslot` covers
`i < 7`; slot 6's words 192..223 are slot words (the path reads the HighVSpace slot through `rdTslot`).

Proved here (Part A, steps 1–2 and the set-only part of `PathSide`): `vm_read_own`, `vm_write_own`,
`vm_aligned`, `vm_rs_aligned`, `vm_ko_aligned`, `vm_total`.

Gen 8 (the Architect's ruling 3, 2026-11-29 18:03Z): the decline's former [J] fields `cscR`, `tmc` (with `∈ T`),
`rhR` and `hEp` (the handler endpoint) are now theorems (`VmPre.cscR`, `tmcT`, `rhR`, `epAt` in `P2/VmRd.lean`)
from x86_64 `VmBase`'s fields `csc`, `hSc`, `cscCore`, `tmc`, x86_64 `VmFPre.hEp` and `VmLayA.scw` (x86_64
`IoLay.scw`); x86_64's `VmBase.affSc` is a theorem here (`VmPre.affSc`, `BXI`'s `ScExtra.aff`).

Premises: `VmLayA` [J], `VmGlue` [P], `RegionOK` [J]; x86_64 `VmBase`'s (`IoPre`'s tags): `csc` (P1's
`DecPre.csc`), `hSc` [J], `cscCore` [J], `tmc` [J]; and, as x86_64 `VmFPre`'s (`Fl4Proofs/P2/AccessVmAcc.lean`):
* `hyp` [J]: P1's fast-path facts after the prefix (`VmFootHyps`; P3 `JAtZ.vmFaultOK`);
* `lk` [P]: fl4-sync's `local_vm_fault` holds the locks of the endpoint and the reply object the
  fast path finds (it locks them before calling the body, and the body reads the same words;
  AArch64: `crates/fl4-sync/src/lib.rs` 404-415, `held_objects = [(ptr, 16), (r, 32)]`);
* `hRp` [J]: the layout's heap types P1's reply objects (`K.heap = H` at P3's `layoutJ`);
* `hEp` [J]: the layout's heap types P1's endpoints (x86_64 `VmFPre.hEp`).
* `hyt` [J]: the dequeued handler's `YIELD_TO` is 0 (fl4-core argument in its docstring; to be
  discharged by a P1 invariant "`YIELD_TO ≠ 0` ⇒ Running/Restart").
* (gen 9) `tab` [J]: the ASID words `set_vm_root` may read are readable (x86_64 `vm_acc`'s `hTab`, bundled in
  x86_64's `VmPre`); `rv` [J]: P1's `RunVcpuInv` (the dequeued handler runs no VCPU).
-/
import Fl4ProofsA64.P2.E2E
import Fl4ProofsA64.P2.ProgVmF
import Fl4ProofsA64.P1.LocalVcpuKeep
import Fl4ProofsA64.P2.AgreeRun
import Fl4ProofsA64.P1.VmRootRd
import Fl4ProofsA64.P2.AccessVmRoot
import Fl4ProofsA64.P1.RunVcpu
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InNode InW fld TcbSlot RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The VM path's layout facts** [J] (from P1's typed-heap disjointness: nodes, TCBs, endpoints and
reply objects are distinct regions; user memory lies in none of them nor in the kernel globals). -/
structure VmLayA (K : KLayout) : Prop where
  node : ∀ c b, InNode K c b → region K b = .node c
  /-- (gen 12) A TCB's words from offset 224 (past its seven cap slots, AArch64 `NUM_SLOTS` = 7; x86_64: 192) are
  its TCB words. -/
  tcbw : ∀ t, K.heap t = some .tcb → ∀ off : U64, 224 ≤ off.val → off.val < 4096 → region K (fld t off) = .tcb t
  epw : ∀ p, K.heap p = some .ep → ∀ b, InW p 16 b → region K b = .obj p
  rpw : ∀ p, K.heap p = some .reply → ∀ b, InW p 32 b → region K b = .obj p
  slot8 : ∀ p ∈ K.slots, p.val % 8 = 0
  tcbA : ∀ t, K.heap t = some .tcb → TcbAddr t
  user : ∀ b ∈ K.user, region K b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488)
  /-- Part A step 3: a capability slot's 32 bytes are its region, and do not wrap. -/
  slotw : ∀ p ∈ K.slots, ∀ b, InW p 32 b → region K b = .slot p
  slotf : ∀ p ∈ K.slots, p.val + 32 ≤ 2 ^ 64
  /-- A TCB's own slots `i < 7` (AArch64 `NUM_SLOTS` = 7, with `SLOT_HIGH_VSPACE` = 6; TCB offsets below 224) are
  capability slots of that TCB. -/
  tslot : ∀ t, K.heap t = some .tcb → ∀ i sl, obj.Tcb.slot t i = ok sl → i.val < 7 → sl ∈ K.slots ∧ TcbSlot K sl
  /-- The kernel globals in the first 256 bytes of the kernel-state block lie in no region (the path reads
  `CUR_DOMAIN` 8 and `DOMAIN_TIME` 16 there), and the block is aligned and does not wrap. -/
  ks : ∀ b : U64, Aligned b → K.ksb.val ≤ b.val → b.val < K.ksb.val + 256 → region K b = .none
  ksf : K.ksb.val % 8 = 0 ∧ K.ksb.val + 223488 ≤ 2 ^ 64
  /-- (gen 8, x86_64 `IoLay.scw`) An SC's `2 ^ z` bytes are its region. -/
  scw : ∀ p z, K.heap p = some (.sc z) → ∀ b, InW p (2 ^ z) b → region K b = .sc p

/-- What an accepted run may read (maximal). -/
def VmRS (K : KLayout) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ x ∉ K.user ∧ RPerm (own K) (L.cpu s) (Locks s) (L.mem s) x

/-- What an accepted run may write (maximal). -/
def VmWS (K : KLayout) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ WPerm (own K) (L.cpu s) (Locks s) (L.mem s) x

/-- What a declined run writes: `update_timestamp`'s two node words. -/
def VmDS (s : S) (x : U64) : Prop :=
  x = L.nodeAt s (L.cpu s) layout.node.CUR_TIME ∨ x = L.nodeAt s (L.cpu s) layout.node.CONSUMED

/-- **An SC the path reads** [J] (entry fact): its `CORE` word (offset 16) names this core, and the words of its
refill head (`sporadic.head`: the head index and the head refill) are aligned words of its region. -/
def ScRd (K : KLayout) (s : S) (c : U64) : Prop :=
  L.mem s (fld c 16#u64) = L.cpu s ∧ ∀ b, (b = headA c ∨ b = rtA c (L.rhead s c) ∨ b = raA c (L.rhead s c)) →
    Aligned b ∧ region K b = .sc c

variable {A : Type} (ar : machine.Arch A)

variable (st) in
/-- **`VmGlue`** [P]: fl4-sync's `local_vm_fault` (`crates/fl4-sync/src/lib.rs`) calls the body only after
`lock_object` succeeded on the endpoint of the current thread's fault-handler cap (as read after
`update_timestamp`, which writes only two node words). -/
def VmGlue (Locks : S → U64 → Prop) (s : S) : Prop :=
  ∀ a s1 a1 sl ptr badge x y g gr, sched.update_timestamp st ar s a = ok (s1, a1) →
    obj.Tcb.slot (L.curW s1) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    obj.Slot.cap st sl s1 = ok (capability.Cap.Endpoint ptr badge x y g gr) → Locks s ptr

/-- **The ASID words `set_vm_root` may read are kernel words of `Ω` outside `Sg`** (x86_64 `P1/FastFinInv.lean`'s
`AsidOff`, over AArch64's ASID table: 128 entries at `ks + 772352`, `atAF`; pool words `peAF p lo`, `lo < 512`). -/
def AsidOff (Ω Sg : Set U64) (s : S) : Prop :=
  ∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ∈ Ω ∧ atAF (L.ksb s) hi ∉ Sg ∧
    (L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
      peAF (L.mem s (atAF (L.ksb s) hi)) lo ∈ Ω ∧ peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ Sg)

variable (st) in
/-- The facts the VM-fault fast path's P1 analysis takes at the state where
it is entered (after the entry's `update_timestamp`): `vmFault_of`'s
hypotheses (P3 `JAtZ.vmFaultOK` supplies them: `bxiU`, `curNb`, `fhTyped`,
`bufU_out`, `bufOK`, `asidOffU`). (x86_64 `Fl4Proofs/P2/FootVm.lean`'s `VmFootHyps`, same fields; AArch64's
`AsidOff`.) -/
structure VmFootHyps (T Cs Ω U Sg Rp Scs Nt Ac : Set U64) (H : Heap) (Z : U64 → Nat) (s : S) : Prop where
  bxi : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s
  nb : ¬ Blocked (L.mem s (stA (L.curW s)))
  cap : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_FAULT_HANDLER ⦃ sl =>
      obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄
  user : ∀ b ∈ U, OutsideObjs st T Cs s b ∧ b ∉ Ω
  buf : ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄
  asid : AsidOff (L := L) Ω Sg s

variable (st) in
/-- **The VM-fault path's entry facts** (module docstring). -/
structure VmPre (K : KLayout) (T Cs Ω U : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (Locks : S → U64 → Prop) (s : S) : Prop where
  bxi : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s
  lay : VmLayA K
  kb : K.ksb = L.ksb s
  nc : (L.cpu s).val < K.ncores
  hT : ∀ t ∈ T, K.heap t = some .tcb
  curAff : L.mem s (affA (L.curW s)) = L.cpu s
  glue : VmGlue st ar Locks s
  /-- (gen 8, the Architect's ruling 3 of 2026-11-29 18:03Z: x86_64 `VmBase`'s fields, `IoPre`'s tags) P1's
  `DecPre.csc`: the current SC is active. -/
  csc : L.cscW s ∈ Ac
  /-- [J] (x86_64 `VmBase.hSc`) the layout's heap types P1's SCs, with their sizes. -/
  hSc : ∀ c ∈ Scs, K.heap c = some (.sc (Z c))
  /-- [J] (x86_64 `VmBase.cscCore`, `P2/InvAff.lean`'s (3), `EntryInv.cur_sc_core`) the current SC's `CORE` is
  this core. -/
  cscCore : L.mem s (scCoreA (L.cscW s)) = L.cpu s
  /-- [J] (x86_64 `VmBase.tmc`, `IoPre.tmc`) the earliest timer is armed, in this core's tree. -/
  tmc : L.mem s (tmA (L := L) s) ≠ 0#u64 → L.mem s (tdA (L.mem s (tmA (L := L) s))) ≠ 0#u64 ∧
    OwnMap.treeCore (L.mem s (thA (L.mem s (tmA (L := L) s)))) = L.cpu s
  /-- [J] (x86_64 `VmFPre.hEp`) the layout's heap types P1's endpoints. -/
  hEp : ∀ p, H p = some .ep → K.heap p = some .ep
  /-- (gen 7, x86_64 `VmFPre.hyp` [J]) P1's fast-path facts after the prefix (`VmFootHyps`). -/
  hyp : ∀ a s1 a1, sched.update_timestamp st ar s a = ok (s1, a1) →
    VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z s1
  /-- (x86_64 `VmFPre.lk` [P]) fl4-sync's `local_vm_fault` holds the locks of the endpoint and the reply object
  the fast path finds. -/
  lk : ∀ a s1 a1 ptr badge dest r, sched.update_timestamp st ar s a = ok (s1, a1) →
    FaultChecks st s1 (L.curW s1) ptr badge dest r → Locks s ptr ∧ Locks s r
  /-- (x86_64 `VmFPre.hRp` [J]) the layout's heap types P1's reply objects. -/
  hRp : ∀ r ∈ Rp, K.heap r = some .reply
  /-- **`hyt`** [J]: the handler the fast path dequeues (blocked on receive) has `YIELD_TO = 0`,
  so `activate_thread` does not enter `complete_yield_to`. Argument (fl4-core): the only writer of a
  nonzero `YIELD_TO` is `schedcontext::yield_switches` (schedcontext.rs ~178), run on the caller
  `ct` during its own YieldTo syscall; it leaves `ct` in `TS_RUNNING` and enqueued. A thread enters
  Recv only by executing a receive itself, and before it returns to user it passes
  `sched::activate_thread` (sched.rs ~689), which calls `complete_yield_to` → `cancel_yield_to` and
  zeroes `YIELD_TO`; `suspend` also cancels it. So a thread blocked on an endpoint has
  `YIELD_TO = 0`. Discharge (follow-up): a P1 invariant "`YIELD_TO ≠ 0` ⇒ state Running/Restart". -/
  hyt : ∀ a s1 a1 ptr badge dest r, sched.update_timestamp st ar s a = ok (s1, a1) →
    FaultChecks st s1 (L.curW s1) ptr badge dest r → L.mem s (yieldA dest) = 0#u64
  /-- (gen 9) **`tab`** [J] (x86_64 `vm_acc`'s `hTab`, bundled in x86_64 `AccessVmObl.VmPre`): the ASID words
  `set_vm_root` may read (`TabRd`: AArch64's 128-entry table at `ks + 772352` and the pool words `lo < 512` of
  each nonzero entry) are in the read set. Why (x86_64's argument): no typed object of the layout covers them, so
  `region K` is `.none` and `own K` is `.gate`, readable by every path, and they are kernel words of `Ω`, not user
  memory (`AsidOff`, `VmFootHyps.user`). Discharge = extend `VmLayA` / the ownership map to that kernel-state
  region. -/
  tab : TabRd (L := L) (VmRS (st := st) K Locks s) s
  /-- (gen 9) **`rv`** [J] (P1's `RunVcpuInv`, `P1/RunVcpu.lean`): a thread with a nonzero `RUN_VCPU` is
  `TS_RUNNING_VM`. So the handler the fast path dequeues (blocked on receive) runs no VCPU, and `set_vm_root`
  reads no guest word for it. -/
  rv : RunVcpuInv st T s

variable {ar}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

theorem VmPre.np {s : S} (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) :
    NodePlaced st T s (L.cpu s) := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := P.bxi
  exact hSQ.nodes _ hSQ.cur

/-- A word of this core's node lies in its node region. -/
theorem VmPre.inNode {s : S} (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (o : U64)
    (ho : o.val < 4288) : InNode K (L.cpu s) (L.nodeAt s (L.cpu s) o) := by
  have hv := nodeAt_val P.np ho
  refine ⟨P.nc, ?_, ?_⟩ <;> rw [hv, P.kb] <;> unfold LawfulStore.nodeBase <;> omega

/-- This core's node words are its own. -/
theorem VmPre.own_node {s : S} (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (o : U64)
    (ho : o.val < 4288) (m : U64 → U64) : own K m (L.nodeAt s (L.cpu s) o) = .core (L.cpu s) := by
  simp only [own, P.lay.node _ _ (P.inNode o ho)]

/-! ## Step 2: `read_own`, `write_own`, `aligned` -/

/-- `PathObl.read_own` for `VmRS`. -/
theorem vm_read_own : ∀ s x, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → VmRS (st := st) K Locks s x →
    x ∉ K.user → RPerm (own K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun _ _ _ h _ => h.2.2

/-- `PathObl.write_own` for `VmWS` / `VmDS`: the node words are this core's. -/
theorem vm_write_own : ∀ s x, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
    (VmWS (st := st) K Locks s x ∨ VmDS (st := st) s x) → x ∉ K.user →
    WPerm (own K) (L.cpu s) (Locks s) (L.mem s) x := by
  rintro s x P (h | h | h) -
  · exact h.2
  · subst h; unfold WPerm; rw [P.own_node _ (by simp [layout.node.CUR_TIME])]; rfl
  · subst h; unfold WPerm; rw [P.own_node _ (by simp [layout.node.CONSUMED])]; rfl

/-- `PathObl.aligned` for `VmWS` / `VmDS`. -/
theorem vm_aligned : ∀ s x, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
    (VmWS (st := st) K Locks s x ∨ VmDS (st := st) s x) → Aligned x := by
  rintro s x P (h | h | h)
  · exact h.1
  · subst h; exact nodeAt_aligned P.np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  · subst h; exact nodeAt_aligned P.np (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])

/-! ## The set-only parts of `PathSide`, and totality -/

/-- `PathSide.rs_aligned` for `VmRS`. -/
theorem vm_rs_aligned : ∀ s x, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
    VmRS (st := st) K Locks s x → Aligned x :=
  fun _ _ _ h => h.1

/-- `PathSide.ko_aligned` for `OwnMap.ko`: a CNode slot's `CAP0` and a TCB's `STATE` / `TIMER_DEADLINE`
are aligned words. -/
theorem vm_ko_aligned (hK : RegionOK K) (hL : VmLayA K) (m0 : U64 → U64) :
    ∀ x, OwnMap.ko K m0 x ≠ .free → Aligned x := by
  intro x hx
  unfold OwnMap.ko at hx
  split at hx
  · rename_i p hr
    by_cases hc : x = p ∧ ¬ TcbSlot K p
    · rw [hc.1]; exact hL.slot8 p (hK.slotOf p x hr)
    · rw [if_neg hc] at hx; exact absurd rfl hx
  · rename_i t hr
    by_cases hc : x.val - t.val = 3328 ∨ x.val - t.val = 3528
    · have ht := hL.tcbA t (hK.tcbOf t x hr)
      have := ht.align
      unfold Aligned
      rcases hc with hc | hc <;> omega
    · rw [if_neg hc] at hx; exact absurd rfl hx
  · exact absurd rfl hx

omit L in
/-- The body is total (P0's `handle_vm_fault_local.p0`, a total store and Arch instance). -/
theorem vm_total (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (addr code : U64) (s : S) (a : A) :
    ∃ r, syscall.handle_vm_fault_local st ar s a addr code = ok r := by
  obtain ⟨r, e, -⟩ := spec_ex_fd (P0.syscall.handle_vm_fault_local.p0 st ar s a addr code hS hA)
  exact ⟨r, e⟩

end

end Fl4ProofsA64.P2.PathObl
