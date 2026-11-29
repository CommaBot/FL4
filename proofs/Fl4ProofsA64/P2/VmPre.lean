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
  head and its SC) and `hEp` (the handler endpoint is a `K.heap` endpoint, its receive-queue head in `T`);
  `VmLayA` gained the slot and kernel-global layout facts (`slotw`, `slotf`, `tslot`, `ks`, `ksf`).
  Later parts add the facts the accepted path reads (as fields of this structure).

Proved here (Part A, steps 1–2 and the set-only part of `PathSide`): `vm_read_own`, `vm_write_own`,
`vm_aligned`, `vm_rs_aligned`, `vm_ko_aligned`, `vm_total`.

Premises: `VmLayA` [J], `VmGlue` [P], `ScRd` / `cscR` / `tmc` / `rhR` / `hEp` [J] (fields of `VmPre`),
`RegionOK` [J].
-/
import Fl4ProofsA64.P2.E2E
import Fl4ProofsA64.P2.ProgVmF
import Fl4ProofsA64.P1.LocalVcpuKeep
import Fl4ProofsA64.P2.AgreeRun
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
  tcbw : ∀ t, K.heap t = some .tcb → ∀ off : U64, 192 ≤ off.val → off.val < 4096 → region K (fld t off) = .tcb t
  epw : ∀ p, K.heap p = some .ep → ∀ b, InW p 16 b → region K b = .obj p
  rpw : ∀ p, K.heap p = some .reply → ∀ b, InW p 32 b → region K b = .obj p
  slot8 : ∀ p ∈ K.slots, p.val % 8 = 0
  tcbA : ∀ t, K.heap t = some .tcb → TcbAddr t
  user : ∀ b ∈ K.user, region K b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488)
  /-- Part A step 3: a capability slot's 32 bytes are its region, and do not wrap. -/
  slotw : ∀ p ∈ K.slots, ∀ b, InW p 32 b → region K b = .slot p
  slotf : ∀ p ∈ K.slots, p.val + 32 ≤ 2 ^ 64
  /-- A TCB's own slots `i < 6` are capability slots of that TCB. -/
  tslot : ∀ t, K.heap t = some .tcb → ∀ i sl, obj.Tcb.slot t i = ok sl → i.val < 6 → sl ∈ K.slots ∧ TcbSlot K sl
  /-- The kernel globals in the first 256 bytes of the kernel-state block lie in no region (the path reads
  `CUR_DOMAIN` 8 and `DOMAIN_TIME` 16 there), and the block is aligned and does not wrap. -/
  ks : ∀ b : U64, Aligned b → K.ksb.val ≤ b.val → b.val < K.ksb.val + 256 → region K b = .none
  ksf : K.ksb.val % 8 = 0 ∧ K.ksb.val + 223488 ≤ 2 ^ 64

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

variable (st) in
/-- **The VM-fault path's entry facts** (module docstring). -/
structure VmPre (K : KLayout) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (Locks : S → U64 → Prop) (s : S) : Prop where
  bxi : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s
  lay : VmLayA K
  kb : K.ksb = L.ksb s
  nc : (L.cpu s).val < K.ncores
  hT : ∀ t ∈ T, K.heap t = some .tcb
  curAff : L.mem s (affA (L.curW s)) = L.cpu s
  glue : VmGlue st ar Locks s
  /-- Part A step 3, the decline's reads (entry facts [J], from `BXI` and the layout: x86_64 derives the same
  from `BXI` in `VmBase.td` / `rs` / `vm_epP` / `vm_headT`). The current SC: `ScRd` (its `CORE` is this core:
  `cscCore`; its refill head in its region). -/
  cscR : ScRd (st := st) K s (L.cscW s)
  /-- The earliest timer's thread is a TCB with a set deadline, in this core's timer tree. -/
  tmc : L.mem s (tmA (L := L) s) ≠ 0#u64 → L.mem s (tmA (L := L) s) ∈ T ∧
    L.mem s (tdA (L.mem s (tmA (L := L) s))) ≠ 0#u64 ∧ OwnMap.treeCore (L.mem s (thA (L.mem s (tmA (L := L) s)))) = L.cpu s
  /-- The release-queue head is a TCB whose SC the path reads (`ScRd`). -/
  rhR : L.mem s (rhA (L := L) s) ≠ 0#u64 → L.mem s (rhA (L := L) s) ∈ T ∧
    ScRd (st := st) K s (L.mem s (scA (L.mem s (rhA (L := L) s))))
  /-- The current thread's fault-handler endpoint is a `K.heap` endpoint (aligned, not wrapping), and the head
  of its queue, when receiving, a thread of `T`. -/
  hEp : ∀ sl ptr badge x y g gr, obj.Tcb.slot (L.curW s) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    obj.Slot.cap st sl s = ok (capability.Cap.Endpoint ptr badge x y g gr) →
    K.heap ptr = some .ep ∧ ptr.val % 16 = 0 ∧ ptr.val + 16 ≤ 2 ^ 64 ∧
      (L.epState s ptr = obj.EP_RECV → L.mem s (epHeadA ptr) ∈ T)

variable {ar}
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

theorem VmPre.np {s : S} (P : VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s) :
    NodePlaced st T s (L.cpu s) := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := P.bxi
  exact hSQ.nodes _ hSQ.cur

/-- A word of this core's node lies in its node region. -/
theorem VmPre.inNode {s : S} (P : VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s) (o : U64)
    (ho : o.val < 4288) : InNode K (L.cpu s) (L.nodeAt s (L.cpu s) o) := by
  have hv := nodeAt_val P.np ho
  refine ⟨P.nc, ?_, ?_⟩ <;> rw [hv, P.kb] <;> unfold LawfulStore.nodeBase <;> omega

/-- This core's node words are its own. -/
theorem VmPre.own_node {s : S} (P : VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s) (o : U64)
    (ho : o.val < 4288) (m : U64 → U64) : own K m (L.nodeAt s (L.cpu s) o) = .core (L.cpu s) := by
  simp only [own, P.lay.node _ _ (P.inNode o ho)]

/-! ## Step 2: `read_own`, `write_own`, `aligned` -/

/-- `PathObl.read_own` for `VmRS`. -/
theorem vm_read_own : ∀ s x, VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s → VmRS (st := st) K Locks s x →
    x ∉ K.user → RPerm (own K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun _ _ _ h _ => h.2.2

/-- `PathObl.write_own` for `VmWS` / `VmDS`: the node words are this core's. -/
theorem vm_write_own : ∀ s x, VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s →
    (VmWS (st := st) K Locks s x ∨ VmDS (st := st) s x) → x ∉ K.user →
    WPerm (own K) (L.cpu s) (Locks s) (L.mem s) x := by
  rintro s x P (h | h | h) -
  · exact h.2
  · subst h; unfold WPerm; rw [P.own_node _ (by simp [layout.node.CUR_TIME])]; rfl
  · subst h; unfold WPerm; rw [P.own_node _ (by simp [layout.node.CONSUMED])]; rfl

/-- `PathObl.aligned` for `VmWS` / `VmDS`. -/
theorem vm_aligned : ∀ s x, VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s →
    (VmWS (st := st) K Locks s x ∨ VmDS (st := st) s x) → Aligned x := by
  rintro s x P (h | h | h)
  · exact h.1
  · subst h; exact nodeAt_aligned P.np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  · subst h; exact nodeAt_aligned P.np (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])

/-! ## The set-only parts of `PathSide`, and totality -/

/-- `PathSide.rs_aligned` for `VmRS`. -/
theorem vm_rs_aligned : ∀ s x, VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s →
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
