/-
P3 (aarch64, A64-P3 Untyped W2; lead 04:45Z item 1): **the top dead-object drop of the unified record.**

**`utDrop_genA`** (any removed region) and **`utDrop_topA`** (a RAM untyped): `JStage3A` (concrete J5, J7 at `J7R2A`) at `(Z, H, OS, σ, m)` gives `JStage3A` at the dropped
`(dropZA D Z, dropHA D H, dropSetA D OS, detype D σ, dropMA D m)` and the same FL4 state, with `SymL`. The ASID-pool
set is filtered; A64 P1's table set `Tb` is kept (FL4's memory is unchanged, so `VsTy` holds as it is).

Everything it needs beyond the record is in **`UtDropC`** (derived at the retyped untyped by `P3/UtDropCA`): the facts of the retyped childless untyped for A64 P1's
`SysL` / `EntryInvA` / queue drops, the two bridges between P1's removed-region form and `D`, and the closure facts "no
retained object refers into `D`". None of `UtDropC` is derived in this module. `symL` is the named [J] `SymL`.
-/
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.UtDropJ57A
import Fl4ProofsA64.P3.UtDropVs2A
import Fl4ProofsA64.P3.UtDropVsUniqA
import Fl4ProofsA64.P3.UtClosA
import Fl4ProofsA64.P1.QueueHeapDrop
import Fl4ProofsA64.P3.UtVsOkJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

/-- **What the drop needs beyond the record at any removed region** (module docstring): the part a RAM and a device
untyped share. -/
structure UtDropG (st : machine.Store S) [L : LawfulStore st] (D : Set ObjRef) (Z : XSetsA) (H : Heap)
    (OS Ac : Set U64) (N E Rp : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (nA : U64) (s : S)
    (σ : State Unit) (m : McState) (p sb fi : U64) : Prop where
  -- A64 P1's drop of the region
  dropOK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Z.Cs s
  regionIn : RegionIn H p.val (p.val + 2 ^ sb.val)
  hD : ∀ z : U64, specPtr z ∈ D ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val
  src : ∃ x ∈ OS, ∃ d, capA st s x = .Untyped p sb fi d
  -- the bridges
  heapB : H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = dropHA D H
  slotsB : OffR p.val (p.val + 2 ^ sb.val) OS = dropSetA D OS
  -- closure: state, CDT, slots
  vsClos : UtVsClosA D Z.Pp Z.S1 Z.Y Z.X Z.T2 Z.Sh2 (L.mem s) (L.ksb s) σ
  tbl : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → L.mem s (wa (L.ksb s) o) ≠ 0#u64 →
    specPtr (L.mem s (wa (L.ksb s) o)) ∉ D
  gone : ∀ x ∈ OS, IsSlotA Z.th x → ¬ IsSlotA (dropThA D Z.th) x → capA st s x = .Null
  cdt : ∀ sl q, σ.cdt sl = some q → sl.1 ∉ D ∧ q.1 ∉ D
  par : ∀ a b, Z.G.par a = some b → ∃ sl, AbsSlotA Z.th sl ∧ cslotAddrA sl = a ∧ sl.1 ∉ D
  anchor : idleScPtr ∉ D
  tcbSc : ∀ t ∈ Z.T, specPtr t ∉ D → L.mem s (scA t) ≠ 0#u64 → specPtr (L.mem s (scA t)) ∉ D
  irqSlot : ∀ i : U64, i.val < 5376 → specPtr (irqSlotA (L.ksb s) i) ∉ D
  idleT : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)) ∉ D
  idleC : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_SC)) ∉ D
  curT : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ D
  curC : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ D
  noCap : UtNoCapA D Z.th (L.mem s)
  -- no cap's range key object is removed (childlessness)
  nkey : ∀ c ∈ OS, RngKeyA (capA st s c) → specPtr (ptrA (capA st s c)) ∉ D
  pmlN : ∀ y, IsSlotA (dropThA D Z.th) y → ∀ q mp asid, capAtA (L.mem s) y = .Pml4 q mp asid → specPtr q ∉ D
  eptN : ∀ y, IsSlotA (dropThA D Z.th) y → ∀ q l mp asid va, capAtA (L.mem s) y = .Ept q l mp asid va →
    specPtr q ∉ D
  hvN : ∀ y, IsSlotA (dropThA D Z.th) y → ∀ q mp asid, capAtA (L.mem s) y = .HighVSpace q mp asid → specPtr q ∉ D
  -- closure: scheduler and IPC
  spec : UtSpecClosedA D σ
  queues : ∀ c ∈ Z.Cs, ∀ q : U64, q.val < 256 → ∀ t ∈ Z.Q c q, specPtr t ∉ D
  releases : ∀ c ∈ Z.Cs, ∀ t ∈ Z.R c, specPtr t ∉ D
  curW : specPtr (L.curW s) ∉ D
  act : ∀ u, σ.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T → specPtr u ∉ D
  refills : ∀ q y k, σ.kheap q = some (.schedContext y k) → scActive y = true → y.scRefills ≠ []
  ren : ∀ c ∈ Z.C, specPtr c = m.idleScOf m.curCore → specPtr c ∉ D
  live : ∀ t ∈ Z.T, (L.mem s (stA t)).val ≠ 0 → specPtr t ∉ D
  recvReply : ∀ t ∈ Z.T, specPtr t ∉ D → (L.mem s (stA t)).val = 3 → L.mem s (tReplyA t) ≠ 0#u64 →
    specPtr (L.mem s (tReplyA t)) ∉ D
  bound : ∀ n ∈ N, specPtr n ∉ D → L.mem s (nBoundA n) ∈ Z.T → specPtr (L.mem s (nBoundA n)) ∉ D
  stackKept : ∀ sc ∈ Z.C, ∀ r ∈ stack sc, (specPtr sc ∉ D ↔ specPtr r ∉ D)
  links : ∀ r ∈ Rp, specPtr r ∉ D → ∀ w, (w = L.mem s (rNextA r) ∨ w = L.mem s (rPrevA r)) → w ∈ Rp →
    specPtr w ∉ D
  yieldTo : ∀ t ∈ Z.T, specPtr t ∉ D → L.mem s (yieldA t) ∈ Z.C → specPtr (L.mem s (yieldA t)) ∉ D
  yieldFrom : ∀ c ∈ Z.C, specPtr c ∉ D → ∀ y n, σ.kheap (scNameA m c) = some (.schedContext y n) →
    ∀ q, y.scYieldFrom = some q → q ∉ D
  bufPlace : ∀ b, BufW (dropBfA D Bf) b → ∀ q len, Z.th q = some (.other len) → q.val ≤ b.val →
    b.val < q.val + len → specPtr q ∉ D
  bufCover : ∀ t ∈ Z.T, specPtr t ∉ D → ∀ w,
    msg.lookup_ipc_buffer st s false t = ok w ∨ msg.lookup_ipc_buffer st s true t = ok w → w ≠ 0#u64 →
    ∀ k : U64, k.val < 128 → specPtr (bufW w k) ∉ D
  curThread : σ.curThread ∉ D
  curSc : σ.curSc ∉ D
  idleThread : σ.idleThread ∉ D
  irqNode : ∀ irq : Irq, irq.toNat < fl4IrqCount → σ.interruptIrqNode irq ∉ D
  idleOf : ∀ c < fl4A64Platform.numNodes, m.idleThreadOf c ∉ D
  -- closure: placement and dead objects
  whole : ∀ q z, H q = some (.other z) → specPtr q ∈ D → ∀ a : U64, q.val ≤ a.val → a.val < q.val + 2 ^ z →
    specPtr a ∈ D
  dead : ∀ k q, specPtr q ∉ D → DeadA st (dropSetA D OS) k s q → DeadA st OS k s q
  asidPools : ∀ i q, σ.archState.armAsidTable i = some (specPtr q) → specPtr q ∉ D
  unmObj : ∀ u ∈ dropSetA D OS, ∀ q,
    (∃ asid va, capA st s u = .PageTable q false asid va) ∨ (∃ asid, capA st s u = .Pml4 q false asid) ∨
      (∃ asid va, capA st s u = .Ept q 0#u64 false asid va) ∨ (∃ asid, capA st s u = .HighVSpace q false asid) →
      specPtr q ∉ D
  poolWords : ∀ i, vspace.asid_table st s i ⦃ pool => pool ≠ 0#u64 → ∀ asid : U64, ∀ q k, H q = some k →
    InObj q k (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) → specPtr q ∉ D ⦄
  nullSlots : ∀ sl, AbsSlotA Z.th sl → sl.1 ∈ D → specCapAtA σ sl = some .nullCap
  slotOff : ∀ y, IsSlotA (dropThA D Z.th) y → specPtr y ∉ D
  own : ∀ y ∈ OS, specPtr y ∉ D → IsSlotA Z.th y → IsSlotA (dropThA D Z.th) y
  -- J7's restriction
  restr : ∀ Kt, S1aKtUt st OS Kt s → S1aRestrict st H (dropHA D H) OS (dropSetA D OS) Kt s
  kinds : KindA st OS s
  frames : FrameOK st (dropHA D H) (dropSetA D OS) s
  arm : ∀ Ub, S1aArmCol st H Z.Cs OS Z.V Ub s → S1aArmCol st (dropHA D H) Z.Cs (dropSetA D OS) (dropSetA D Z.V) Ub s
  omega : ∀ Pt b, VsR (L.ksb s) (s1aKeptPt (dropHA D H) Pt) b → b ∈ H.omega → b ∈ (dropHA D H).omega
  vcpuN : ∀ x ∈ dropSetA D OS, ∀ v, capA st s x = .Vcpu v → specPtr v ∉ D
  pages : ∀ q, SchedPageA st (dropZA D Z) (dropSetA D OS) s q → PtHG (dropHA D H) {q}

/-- **What the drop of a RAM untyped needs beyond the record** (module docstring). -/
structure UtDropC (st : machine.Store S) [L : LawfulStore st] (D : Set ObjRef) (Z : XSetsA) (H : Heap)
    (OS Ac : Set U64) (N E Rp : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (nA : U64) (s : S)
    (σ : State Unit) (m : McState) (p sb fi : U64) : Prop
    extends UtDropG st D Z H OS Ac N E Rp Bf stack nA s σ m p sb fi where
  -- the retyped untyped, for A64 P1's drops
  place : ∃ (Rq Nt : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (x : U64),
    SysPlace st H Z.Cs H.frame Rq Nt OS s extra x ∧ capA st s x = .Untyped p sb fi false ∧
      (∀ G par, TreeA st OS G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x)
  blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  symL : SymL st H Z.Cs s
  run : Runnable (L.mem s (stA (L.curW s)))
  fiLe : fi.val ≤ 2 ^ sb.val
  utZero : UtZeroA st OS s

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {D : Set ObjRef} {p sb fi : U64}

theorem utVsFoot_subA {Pp Pp' Tb Tb' Y Y' : Set U64} (e1 : Pp' ⊆ Pp) (e2 : Tb' ⊆ Tb) (e3 : Y' ⊆ Y) {kb w : U64}
    (h : VsFootA Pp' Tb' Y' kb w) : VsFootA Pp Tb Y kb w := by
  cases h with
  | asid hi h => exact .asid hi h
  | pool q lo hq h => exact .pool q lo (e1 hq) h
  | pt q i hq h => exact .pt q i (e2 hq) h
  | high y i hy h => exact .high y i (e3 hy) h

theorem utSchedPage_subA {Z Z' : XSetsA} {OS OS' : Set U64} {s : S} (e1 : Z'.Pp ⊆ Z.Pp) (e2 : Z'.S1 ⊆ Z.S1)
    (e3 : Z'.T2 ⊆ Z.T2) (e4 : Z'.X ⊆ Z.X) (e5 : Z'.Y ⊆ Z.Y) (eo : OS' ⊆ OS) {p : U64}
    (h : SchedPageA st Z' OS' s p) : SchedPageA st Z OS s p := by
  unfold SchedPageA at h ⊢
  rcases h with h | h | h | h | ⟨r, hr, h⟩ | h | ⟨y, hy, h⟩ | ⟨u, hu, h⟩
  · exact Or.inl (e1 h)
  · exact Or.inr (Or.inl (e2 h))
  · exact Or.inr (Or.inr (Or.inl (e3 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (e4 h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, e4 hr, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e5 h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, e5 hy, h⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, eo hu, h⟩))))))

/-- F3–F6 across the drop. `hi`: the removed region holds no idle thread of the `n` cores. -/
theorem utDrop_sidleA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} {D : Set Fl4SpecA64.ObjRef}
    (h : SIdleA σ m n) (hi : ∀ c < n, m.idleThreadOf c ∉ D) :
    SIdleA (Fl4SpecA64.detype D σ) (dropMA D m) n := by
  have kept : ∀ q o, (Fl4SpecA64.detype D σ).kheap q = some o → σ.kheap q = some o := by
    intro q o g
    change (if q ∈ D then none else σ.kheap q) = some o at g
    split at g
    case isTrue => cases g
    case isFalse => exact g
  have vt : ∀ c < n, vtCapA (Fl4SpecA64.detype D σ) (m.idleThreadOf c) = some .nullCap ∧
      vcpuOfA (Fl4SpecA64.detype D σ) (m.idleThreadOf c) = none := fun c hc =>
    idleVtSameA (detype_keptA σ (hi c hc)) (h.idleSlot c hc) (h.idleBound c hc)
  refine ⟨fun c hc => ?_, fun y k hy => h.f4 y k (kept _ _ hy), fun p y k hy he => h.f5 p y k (kept _ _ hy) he,
    fun sl => ?_, fun y k hy => h.f7 y k (kept _ _ hy), fun c hc => (vt c hc).1, fun c hc => (vt c hc).2⟩
  · show ∃ x, (Fl4SpecA64.detype D σ).kheap (m.idleThreadOf c) = some (.tcb x) ∧ x.tcbState = .idleThreadState
    rw [detype_keptA σ (hi c hc)]
    exact h.f3 c hc
  · exact ⟨fun c hc e => (h.f6 sl).1 c hc (utSpecCap_dropA e).2,
      fun b e => (h.f6 sl).2.1 b (utSpecCap_dropA e).2,
      fun a e => (h.f6 sl).2.2 a (utSpecCap_dropA e).2⟩

/-- **`vcRun` across the drop** (record edit #4): a retained TCB's VCPU is retained (else it is dead, so unbound,
against `vcSym1`), and a retained VCPU's `RUN_CALLER` is retained (`vcSym2` and `runVcpu` put it in
`TS_RUNNING_VM`, and a thread that is not inactive is retained). -/
theorem utDrop_vcRunA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (C : UtDropG st D Z H OS Ac N E Rp Bf stack nA s σ m p sb fi) :
    VcRunA st (dropZA D Z).T (dropZA D Z).V s := by
  -- a dropped object of the record is named by no cap
  have dead : ∀ (k : DKindA) (q : U64), (k = .tcb ∨ k = .vcpu) → specPtr q ∈ D → DeadA st OS k s q := by
    intro k q hk hD u hu hn
    have key : RngKeyA (capA st s u) ∧ ptrA (capA st s u) = q := by
      rcases hk with rfl | rfl
      · rcases hn with e | ⟨n, e⟩
        · rw [e]; exact ⟨RngKeyA.thread _, okinj ((ptrA_eq _).symm.trans (by unfold capability.Cap.ptr; rfl))⟩
        · rw [e]; exact ⟨RngKeyA.zombie _ _ _, ptrA_zombie _ _ _⟩
      · rw [show capA st s u = .Vcpu q from hn]; exact ⟨RngKeyA.vcpu _, ptrA_vcpu _⟩
    exact (key.2 ▸ C.nkey u hu key.1) hD
  have h0 := J.sys.sysl.ly.h0
  have vh : ∀ v ∈ Z.V, H v = some (.other 12) := by
    obtain ⟨Pt, Ub, -, -, armc, -⟩ := J.j7
    exact armc.vh
  refine ⟨fun t ht => ?_, fun v hv => ?_, fun v hv => ?_, fun t ht => ?_, fun t ht h0 => J.vcRun.disj t ht.1 h0⟩
  · rcases J.vcRun.tcb t ht.1 with e | mem
    · exact Or.inl e
    by_cases hw : L.mem s (wa t 3664#u64) = 0#u64
    · exact Or.inl hw
    refine Or.inr ⟨mem, fun hD => ?_⟩
    have dead : DeadA st OS .vcpu s (L.mem s (wa t 3664#u64)) := by
      intro u hu hn
      change capA st s u = .Vcpu (L.mem s (wa t 3664#u64)) at hn
      by_cases ku : specPtr u ∈ D
      · have null : capA st s u = .Null := by
          by_cases hs : IsSlotA Z.th u
          · exact C.gone u hu hs (fun h => C.slotOff u h ku)
          · exact J.j5.2.2 u hu hs
        rw [null] at hn
        cases hn
      · exact C.vcpuN u ⟨hu, ku⟩ _ hn hD
    obtain ⟨x, hx, htcb, -⟩ := J.j.2.1.obj _ mem
    have none := J.deadExt.vcpu _ mem dead x hx
    rw [htcb] at none
    have z : L.mem s (L.mem s (wa t 3664#u64)) = 0#u64 := by
      unfold optRefA at none
      split at none
      case isTrue g => exact g
      case isFalse => cases none
    have e := J.vcSym1 t ht.1 hw
    rw [z] at e
    have hT : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht.1
      exact this
    exact ne0_of_heap h0 hT e.symm
  · rcases J.vcRun.vcpu v hv.1 with e | mem
    · exact Or.inl e
    by_cases hw : L.mem s (wa v 24#u64) = 0#u64
    · exact Or.inl hw
    have back := J.vcSym2 v hv.1 hw
    have vne : v ≠ 0#u64 := ne0_of_heap h0 (vh v hv.1)
    have run := J.runVcpu _ mem (by rw [back]; exact vne)
    refine Or.inr ⟨mem, C.live _ mem ?_⟩
    rw [run]
    simp [sched.TS_RUNNING_VM]
  · rcases J.vcRun.vtcb v hv.1 with e | mem
    · exact Or.inl e
    by_cases hw : L.mem s v = 0#u64
    · exact Or.inl hw
    refine Or.inr ⟨mem, fun hD => ?_⟩
    have z := J.deadExt.tvcpu _ mem (dead .tcb _ (Or.inl rfl) hD)
    rw [J.vcBack v hv.1 hw] at z
    exact ne0_of_heap h0 (vh v hv.1) z
  · rcases J.vcRun.run t ht.1 with e | mem
    · exact Or.inl e
    by_cases hw : L.mem s (runVcpuA t) = 0#u64
    · exact Or.inl hw
    refine Or.inr ⟨mem, fun hD => ?_⟩
    have z := J.deadExt.vcDeadRun _ mem (dead .vcpu _ (Or.inr rfl) hD)
    rw [J.runBack t ht.1 hw] at z
    have hT : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht.1
      exact this
    exact ne0_of_heap h0 hT z

/-- **`blkQ` across the drop**: the endpoint or notification a retained thread is blocked on is retained (a dead one
has an empty queue, `DeadQ`). -/
theorem utDrop_blkQA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (C : UtDropG st D Z H OS Ac N E Rp Bf stack nA s σ m p sb fi) :
    BlkQueuedA (dropZA D Z).T (dropSetA D E) (dropSetA D N) (L.mem s) (detype D σ) := by
  -- a dropped heap object of the record is dead
  have gone : ∀ b k, H b = some k → specPtr b ∈ D → DeadQ st H s b := by
    intro b k hb hD
    have hR : RegionD H p.val (p.val + 2 ^ sb.val) b := by
      by_contra g
      have e : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) b = some k := Heap.drop_eq_some.2 ⟨g, hb⟩
      rw [C.heapB] at e
      exact (dropHA_someA.1 e).1 hD
    exact C.dropOK.dead b k hb hR
  have back : ∀ q o, (detype D σ).kheap q = some o → σ.kheap q = some o := by
    intro q o g
    exact (detype_someA.1 g).2
  refine ⟨fun t ht x hx e hb => ?_, fun t ht x hx q hb => ?_⟩
  · have hx0 := back _ _ hx
    obtain ⟨a, y, hy, mem⟩ := J.blkQ.ep t ht.1 x hx0 e hb
    obtain ⟨x', hx', rel⟩ := J.ep.tcb t ht.1
    rw [hx0] at hx'
    obtain rfl : x = x' := by
      injection hx' with h
      injection h
    have ee := rel.blk e hb
    obtain ⟨x0, hx0e, obj⟩ := J.ep.ep _ a
    rw [← ee] at hy
    rw [hy] at hx0e
    obtain rfl : y = x0 := by
      injection hx0e with h
      injection h
    have kb : specPtr (L.mem s (Notif.tBlockA t)) ∉ D := by
      intro hD
      have hH := J.utIpc.ep _ a
      have z := (gone _ _ hH hD).2.1 hH
      rw [epState_eq] at z
      cases y with
      | idleEP => exact absurd mem List.not_mem_nil
      | sendEP l =>
        have one := obj.1
        rw [z] at one
        exact absurd (congrArg UScalar.val one) (by simp)
      | recvEP l =>
        have two := obj.1
        rw [z] at two
        exact absurd (congrArg UScalar.val two) (by simp)
    refine ⟨⟨a, kb⟩, y, ?_, mem⟩
    rw [← ee, detype_keptA σ kb]
    exact hy
  · have hx0 := back _ _ hx
    obtain ⟨a, y, l, hy, ho, mem⟩ := J.blkQ.ntfn t ht.1 x hx0 q hb
    obtain ⟨x', hx', rel⟩ := J.ntfn.tcb t ht.1
    rw [hx0] at hx'
    obtain rfl : x = x' := by
      injection hx' with h
      injection h
    have ee := rel.blk q hb
    obtain ⟨x0, hx0e, rel0⟩ := J.ntfn.ntfn _ a
    rw [← ee] at hy
    rw [hy] at hx0e
    obtain rfl : y = x0 := by
      injection hx0e with h
      injection h
    have kb : specPtr (L.mem s (Notif.tBlockA t)) ∉ D := by
      intro hD
      have hH := J.utIpc.ntfn _ a
      have z := (gone _ _ hH hD).2.2.1 hH
      rw [epState_eq] at z
      have obj := rel0.obj
      rw [ho] at obj
      exact z.1 obj.1
    refine ⟨⟨a, kb⟩, y, l, ?_, ho, mem⟩
    rw [← ee, detype_keptA σ kb]
    exact hy

/-- **A joint object that holds a word off the removed region is kept** (E0.3: the objects containing a kept frame
range; `ObjAllocA` makes every joint object off the region or inside its used prefix). -/
theorem utDrop_objKeptA {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S} {D : Set ObjRef} {p sb fi : U64}
    (hA : ObjAllocA (st := st) Z H OS s) (hD : ∀ z : U64, specPtr z ∈ D ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val)
    {x : U64} (hx : x ∈ OS) {d : Bool} (hc : capA st s x = .Untyped p sb fi d) (hfi : fi.val ≤ 2 ^ sb.val)
    {q : U64} {bytes : Nat} (hj : JointObjectA Z H q bytes) {a : U64} (h1 : q.val ≤ a.val)
    (h2 : a.val < q.val + bytes) (hoff : a.val < p.val ∨ p.val + 2 ^ sb.val ≤ a.val) : specPtr q ∉ D := fun hin => by
  have hq := (hD q).1 hin
  rcases hA q bytes hj x hx p sb fi d hc with o | o | o <;> omega

/-- **The top drop at any removed region** (module docstring): `UtDropG` and A64 P1's `SysL ∧ SymL` over the dropped
heap and slot set. -/
theorem utDrop_genA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (C : UtDropG st D Z H OS Ac N E Rp Bf stack nA s σ m p sb fi)
    (hsys : SysL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Z.Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s ∧
      SymL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Z.Cs s)
    :
    JStage3A st AR (dropZA D Z) (dropHA D H) (dropSetA D OS) U Ac (dropSetA D Pp) Tb Lv ia ie (dropSetA D N)
        (dropSetA D E) (dropSetA D Rp) (dropBfA D Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a (detype D σ)
        (dropMA D m) ∧
      SymL st (dropHA D H) Z.Cs s := by
  have hent := utDrop_entA J.sys.ent C.dropOK C.regionIn
  have hsq := SchedQueuesInv.drop C.dropOK J.sq
  have hfr0 := hsys.1.sys.fr
  rw [C.heapB, C.slotsB] at hent hsys
  rw [C.heapB] at hsq
  obtain ⟨eh, ebxi, eos, euser, eksw⟩ := hent
  obtain ⟨ssys, ssym⟩ := hsys
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have htr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have htree := utDrop_treeA (D := D) htr hsub hnul C.gone
  obtain ⟨xs, hxs, ds, hcs⟩ := C.src
  have hfis : fi.val ≤ 2 ^ sb.val := htr.ut.fib xs hxs p sb fi ds hcs
  -- the frame range of a kept frame cap lies in objects (heap, typed heap, spec page) kept by the drop
  have frKept : ∀ y ∈ dropSetA D OS, ∀ fp size rights x1 x2 x3 x4 bits,
      capA st s y = .Frame fp size rights false x1 x2 x3 x4 → size.bits = ok bits →
      fp.val < p.val ∨ p.val + 2 ^ sb.val ≤ fp.val := by
    intro y hy fp size rights x1 x2 x3 x4 bits hc hb
    have hy' : y ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by rw [C.slotsB]; exact hy
    obtain ⟨-, hoff⟩ := FrAt.undrop (hfr0 y hy' fp size rights x1 x2 x3 x4 hc bits hb)
    have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
    unfold MeetsR at hoff
    omega
  have hps : PoolSet st (dropSetA D Pp) s = PoolSet st Pp s := by
    ext p
    constructor
    · rintro ⟨hp, rest⟩
      exact ⟨hp.1, rest⟩
    · rintro ⟨hp, o, h1, h2, h8, hm, hn⟩
      refine ⟨⟨hp, ?_⟩, o, h1, h2, h8, hm, hn⟩
      have := C.tbl o h1 h2 h8 (hm ▸ hn)
      rwa [hm] at this
  have hvs : VsTyR st (L.ksb s) (PoolSet st (dropSetA D Pp) s) ∅ Tb Lv s := by
    rw [hps]
    exact J.sys.ent.vs
  have hsa := utDrop_slotApA (D := D) J.ap
  have hsv := utDrop_slotApVsA (D := D) J.ap
  have hth := utDrop_thTA (D := D) (m := m) J.j.1.thT J.j.1.scOffD
  have hsets := utDrop_heapSetsA (D := D) J.tcbs J.scs
  have hde := utDrop_deadExtA J.deadExt C.dead
  have hat : JAtZA (L := L) AR (dropZA D Z) s a (detype D σ) (dropMA D m) :=
    { st := utDrop_stateRelA J.j.1.st
      cdt := utDrop_cdtRelA J.j.1.cdt htree C.cdt C.par
      sch := utDrop_schedRelA J.j.1.sch C.anchor
      ar := J.j.1.ar
      place := utDrop_placeA J.j.1.place C.irqSlot
      irq := utDrop_irqRelA J.j.1.irq
      rest := utDrop_schedRestA J.j.1.rest C.anchor C.tcbSc
      thT := hth.1
      csN := J.j.1.csN
      idleT := utDrop_nodeRefsA _ J.j.1.idleT C.idleT
      idleC := utDrop_nodeRefsA _ J.j.1.idleC C.idleC
      curT := utDrop_nodeRefsA _ J.j.1.curT C.curT
      cscC := utDrop_nodeRefsA _ J.j.1.cscC C.curC
      ksFit := J.j.1.ksFit
      scOffD := hth.2
      cv := utDrop_capValidA J.j.1.cv C.noCap
      pml := utDrop_pmlA J.j.1.pml C.pmlN
      vs := utDrop_vsRelA J.j.1.vs C.vsClos
      ext := utDrop_extVsRelA J.j.1.ext C.vsClos
      vsu := utDrop_vsUniqA J.j.1.vs J.j.1.ext C.vsClos J.j.1.vsu }
  have j7' : J7A st (J7R2A st ar nA) (dropZA D Z) (dropHA D H) (dropSetA D OS) s (detype D σ) (dropMA D m) :=
    utDrop_J7A J.j7 rfl C.restr C.kinds C.frames C.arm C.omega C.vcpuN C.pages
  refine ⟨?_, ssym⟩
  exact
    { sys := ⟨⟨eh, ebxi, eos, euser, hvs, eksw⟩, ssys⟩
      j := ⟨hat, utDrop_vcpuCoreA J.j.2.1 C.noCap, utDrop_stage2CoreA J.j.2.2.1 C.eptN,
        utDrop_highCoreA J.j.2.2.2 C.hvN⟩
      tcbs := hsets.1
      scs := hsets.2
      sq := hsq
      ap := { sca := hsa.1, irqSt := hsa.2.1, vcAl := hsa.2.2.1, vc := hsa.2.2.2, vs := hsv.1, ext := hsv.2 }
      pp := by rw [← J.pp]; rfl
      s1 := fun q hq => J.s1 hq.1
      ko := utDrop_koA J.ko
      ptH := by
        have h := utDrop_ptHA J.ptH C.whole
        refine fun q hq => h q ?_
        rcases hq with m' | m'
        · exact ⟨Or.inl m'.1, m'.2⟩
        · exact ⟨Or.inr m'.1, m'.2⟩
      tabInj := utDrop_tabInjA J.tabInj
      poolOff := utDrop_poolOffA J.poolOff C.poolWords
      objAlloc := utDrop_objAllocA J.objAlloc
      idleAnchor := utDrop_idleAnchorA J.idleAnchor
      vsVc := utDrop_vsVcA J.vsVc
      sr := utDrop_schedSRA J.sr C.anchor C.spec C.tcbSc C.irqSlot C.queues C.releases C.curW C.curC C.act C.refills
      scCov := utDrop_scCovA J.scCov (utDrop_scRenKeptA C.ren)
      scSize := utDrop_scSizeA J.scSize
      ep := utDrop_epStateA J.ep (fun _ h => h.1) C.live C.recvReply
      ntfn := utDrop_ntfnStateA J.ntfn C.live C.bound
      reply := utDrop_replyStackA J.reply C.anchor C.stackKept C.links
      bufCover := utDrop_bufCoverA J.bufCover C.bufCover
      bufNative := utDrop_bufNativeA J.bufNative
      iplaced := utDrop_iplacedA J.iplaced (fun _ h => h.1)
      ipcPlace := utDrop_ipcPlaceA J.ipcPlace C.bufPlace
      idleNoFault := utDrop_idleNoFaultA J.idleNoFault C.idleOf
      mcp := utDrop_mcpA J.mcp
      yieldRel := utDrop_yieldA J.yieldRel C.anchor C.yieldTo C.yieldFrom
      sinv := utDrop_sinvA J.sinv C.spec C.anchor C.curThread C.curSc C.idleThread C.irqNode
      setsInH := utDrop_setsInHA J.setsInH C.whole
      utIpc := utDrop_utIpcA J.utIpc
      frBase := ⟨fun y hy z hz => J.frBase.1 y hy.1 z hz.1, fun y hy z hz => J.frBase.2.1 y hy.1 z hz.1,
        fun y hy p rt mp e asid va hc z hz pz => J.frBase.2.2 y hy.1 p rt mp e asid va hc z hz.1 pz⟩
      devFr := fun y hy q size rights mapped ept asid va hc k hk => by
        obtain ⟨kq, hq⟩ := dropHA_someA.1 hk
        obtain ⟨h1, dev, pg, h2⟩ := J.devFr y hy.1 q size rights mapped ept asid va hc k hq
        refine ⟨h1, dev, pg, ?_⟩
        show (if specPtr q ∈ D then none else σ.kheap (specPtr q)) = _
        rw [ite_eq_right kq]
        exact h2
      finCov := by
        have kept : ∀ q o, (detype D σ).kheap q = some o → q ∉ D ∧ σ.kheap q = some o := by
          intro q o h
          change (if q ∈ D then none else σ.kheap q) = some o at h
          split at h
          case isTrue => cases h
          case isFalse g => exact ⟨g, h⟩
        have th : ∀ q k, q ∉ D → Z.th (fl4Ptr q) = some k → dropThA D Z.th (fl4Ptr q) = some k :=
          fun q k g h => dropThA_someA.2 ⟨by rw [specPtr_fl4Ptr]; exact g, h⟩
        refine ⟨fun q r cs h w => ?_, fun q y h => ?_⟩
        · obtain ⟨g, h'⟩ := kept q _ h
          exact th q _ g (J.finCov.cnode q r cs h' w)
        · obtain ⟨g, h'⟩ := kept q _ h
          exact th q _ g (J.finCov.tcb q y h')
      idleAll := ⟨J.idleAll.tcb, J.idleAll.sc, J.idleAll.spec⟩
      ipcHeapCov :=
        { ntfn := fun q h => let ⟨k, h'⟩ := dropHA_someA.1 h; ⟨J.ipcHeapCov.ntfn q h', k⟩
          ep := fun q h => let ⟨k, h'⟩ := dropHA_someA.1 h; ⟨J.ipcHeapCov.ep q h', k⟩
          reply := fun q h => let ⟨k, h'⟩ := dropHA_someA.1 h; ⟨J.ipcHeapCov.reply q h', k⟩ }
      zombieNoVcpu := fun u hu => J.zombieNoVcpu u hu.1
      scCpu := fun c hc => J.scCpu c hc.1
      scNZ := fun c hc => J.scNZ c hc.1
      vcRun := utDrop_vcRunA J C
      heapWin := fun q k h => J.heapWin q k (dropHA_someA.1 h).2
      coresAll := J.coresAll
      ptCapIn := fun y hy q asid va hc => by
        have yO := hsub y (utIsSlot_dropA hy)
        have kq : specPtr q ∉ D := by
          have g := C.nkey y yO (by rw [show capA st s y = .PageTable q true asid va from hc]; exact RngKeyA.pt _ _ _ _)
          rwa [show capA st s y = .PageTable q true asid va from hc,
            show ptrA (.PageTable q true asid va) = q from
              okinj ((ptrA_eq _).symm.trans (by unfold capability.Cap.ptr; rfl))] at g
        exact (J.ptCapIn y (utIsSlot_dropA hy) q asid va hc).imp (fun g => ⟨⟨g.1, kq⟩, g.2⟩) (fun g => ⟨g, kq⟩)
      symL := ssym
      fhOK := fun t ht => by
        have yO := hsub _ (isSlot_fhA ((J.sr.thT t).2 ht.1))
        refine (J.fhOK t ht.1).imp id fun ⟨ep, b0, b1, b2, b3, b4, e, he⟩ => ⟨ep, b0, b1, b2, b3, b4, e, ?_⟩
        have rk : RngKeyA (.Endpoint ep b0 b1 b2 b3 b4) :=
          ⟨okinj ((physA_eq _).symm.trans (by unfold objects.cap_is_physical; rfl)), rfl, rfl⟩
        have g := C.nkey _ yO (by rw [e]; exact rk)
        rw [e, show ptrA (.Endpoint ep b0 b1 b2 b3 b4) = ep from
          okinj ((ptrA_eq _).symm.trans (by unfold capability.Cap.ptr; rfl))] at g
        exact dropHA_someA.2 ⟨g, he⟩
      vfh := fun t ht => J.vfh t ht.1
      zwf := fun y hy q zt k hc => by
        have kq : specPtr q ∉ D := by
          have g := C.nkey y (hsub y (utIsSlot_dropA hy)) (by rw [hc]; exact RngKeyA.zombie _ _ _)
          rwa [hc, ptrA_zombie] at g
        exact (J.zwf y (utIsSlot_dropA hy) q zt k hc).imp
          (fun g => ⟨g.1, dropThA_someA.2 ⟨kq, g.2.1⟩, g.2.2⟩) (fun g => ⟨g.1, dropThA_someA.2 ⟨kq, g.2.1⟩, g.2.2⟩)
      schedValid := by
        have act : ∀ q, q ∉ D → ScActiveAtA σ q → ScActiveAtA (detype D σ) q := fun q h ⟨y, k, e, g⟩ =>
          ⟨y, k, by rw [detype_keptA σ h]; exact e, g⟩
        refine ⟨fun d q t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_, fun t hm => ?_⟩
        · have tD := C.spec.rq d q t hm
          obtain ⟨⟨x, sc, e, es, g⟩, nr⟩ := J.schedValid.rq d q t hm
          exact ⟨⟨x, sc, by rw [detype_keptA σ tD]; exact e, es, act _ (C.spec.tcbSc t x sc tD e es) g⟩, nr⟩
        · obtain ⟨⟨x, sc, e, es, g⟩, nr⟩ := J.schedValid.act e1 e2
          exact ⟨⟨x, sc, (detype_keptA σ C.curThread).trans e, es,
            act _ (C.spec.tcbSc _ x sc C.curThread e es) g⟩, nr⟩
        · obtain ⟨tD, e⟩ := detype_someA.1 e1
          exact act _ (C.spec.tcbSc t x sc tD e e3) (J.schedValid.blk t x sc e e2 e3)
        · have tD := C.spec.rls t hm
          obtain ⟨x, sc, e, es, g⟩ := J.schedValid.rls t hm
          exact ⟨x, sc, by rw [detype_keptA σ tD]; exact e, es, act _ (C.spec.tcbSc t x sc tD e es) g⟩
      utWin := fun u hu => J.utWin u hu.1
      devWin := fun u hu => J.devWin u hu.1
      vcBack := fun v hv h => J.vcBack v hv.1 h
      runBack := fun t ht h => J.runBack t ht.1 h
      vcSnap := ⟨fun v hv x hx => J.vcSnap.snap v hv.1 x (detype_someA.1 hx).2,
        fun v hv x hx => J.vcSnap.mask v hv.1 x (detype_someA.1 hx).2⟩
      vcOS := fun b ⟨v, hv, r⟩ ⟨y, hy, g⟩ => J.vcOS b ⟨v, hv.1, r⟩ ⟨y, hy.1, g⟩
      userFr := fun y hy fp size rights mapped ept asid va hc => by
        obtain ⟨bits, hbits⟩ : ∃ bits, size.bits = ok bits := by cases size <;> exact ⟨_, rfl⟩
        have hfp := frKept y hy fp size rights mapped ept asid va bits hc hbits
        obtain ⟨b, pg, hHb, hk, g1, g2⟩ := J.userFr y hy.1 fp size rights mapped ept asid va hc
        have hpb : Fl4SpecA64.pageBitsForSize (frameSizeOfA size) = bits.val := by
          cases size <;> simp [frameSizeOfA, Fl4SpecA64.pageBitsForSize, capability.FrameSize.bits] at hbits ⊢ <;>
            cases hbits <;> decide
        have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
        rw [hpb] at g2
        have kb := utDrop_objKeptA J.objAlloc C.hD hxs hcs hfis (Or.inr (Or.inr (Or.inr ⟨_, hHb, rfl⟩))) g1
          (by simp only [HKind.bits]; omega) hfp
        exact ⟨b, pg, dropHA_someA.2 ⟨kb, hHb⟩, (detype_keptA σ kb).trans hk, g1, by rw [hpb]; exact g2⟩
      frTh := fun y hy fp size rights x1 x2 x3 x4 bits hc hb => by
        have hfp := frKept y hy fp size rights x1 x2 x3 x4 bits hc hb
        obtain ⟨b, len, hb0, g1, g2⟩ := J.frTh y hy.1 fp size rights x1 x2 x3 x4 bits hc hb
        have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
        have kb := utDrop_objKeptA J.objAlloc C.hD hxs hcs hfis (Or.inr (Or.inr (Or.inl ⟨_, hb0, rfl⟩))) g1
          (by show _ < _ + (ObjKindA.other len).size; simp [ObjKindA.size]; omega) hfp
        exact ⟨b, len, dropThA_someA.2 ⟨kb, hb0⟩, g1, g2⟩
      bfSpec := fun bp h => J.bfSpec bp h.1
      vcSym1 := fun t ht h => J.vcSym1 t ht.1 h
      runVcpu := fun t ht h => J.runVcpu t ht.1 h
      vcSym2 := fun v hv h => J.vcSym2 v hv.1 h
      blkQ := utDrop_blkQA J C
      capTy := fun u hu => by
        have ph : ∀ c : capability.Cap, objects.cap_is_physical c = ok true → isUtA c = false → isFrA c = false →
            RngKeyA c := fun c h a b => ⟨okinj ((physA_eq c).symm.trans h), a, b⟩
        have kept : ∀ (c : capability.Cap), capA st s u = c → RngKeyA c → ∀ q, capability.Cap.ptr c = ok q →
            ∀ k, H q = some k → dropHA D H q = some k := fun c e r q hq k h => by
          have eq : ptrA c = q := okinj ((ptrA_eq c).symm.trans hq)
          have kq := C.nkey u hu.1 (by rw [e]; exact r)
          rw [e, eq] at kq
          exact dropHA_someA.2 ⟨kq, h⟩
        refine ⟨fun q b x y z w hc => ?_, fun q b x y hc => ?_, fun q g hc => ?_, fun q sz hc => ?_,
          fun cpu hc => (J.capTy u hu.1).2.2.2.2 cpu hc⟩
        · exact kept _ hc (ph _ (by unfold objects.cap_is_physical; rfl) rfl rfl) _ (by unfold capability.Cap.ptr; rfl) _ ((J.capTy u hu.1).1 q b x y z w hc)
        · exact kept _ hc (ph _ (by unfold objects.cap_is_physical; rfl) rfl rfl) _ (by unfold capability.Cap.ptr; rfl) _ ((J.capTy u hu.1).2.1 q b x y hc)
        · exact kept _ hc (ph _ (by unfold objects.cap_is_physical; rfl) rfl rfl) _ (by unfold capability.Cap.ptr; rfl) _ ((J.capTy u hu.1).2.2.1 q g hc)
        · exact kept _ hc (RngKeyA.sc _ _) _ (by unfold capability.Cap.ptr; rfl) _ ((J.capTy u hu.1).2.2.2.1 q sz hc)
      zombieTcb := fun u hu q k hc => by
        have h := J.zombieTcb u hu.1 q k hc
        have kq : specPtr q ∉ D := by
          have := C.nkey u hu.1 (by rw [hc]; exact RngKeyA.zombie _ _ _)
          rwa [hc, ptrA_zombie] at this
        exact (show dropHA D H q = some .tcb from dropHA_someA.2 ⟨kq, h⟩)
      bufOff :=
        { os := fun b ⟨bp, hbp, e⟩ ⟨y, hy, g⟩ => J.bufOff.os b ⟨bp, hbp.1, e⟩ ⟨y, hy.1, g⟩
          vs := fun b ⟨bp, hbp, e⟩ h => J.bufOff.vs b ⟨bp, hbp.1, e⟩
            (utVsFoot_subA (Pp := Z.Pp) (Tb := Z.S1) (Y := Z.Y) (utDropSet_subA _) (utDropSet_subA _)
              (utDropSet_subA _) h)
          page := fun b ⟨bp, hbp, e⟩ q hq => J.bufOff.page b ⟨bp, hbp.1, e⟩ q
            (utSchedPage_subA (st := st) (Z := Z) (Z' := dropZA D Z) (OS := OS) (OS' := dropSetA D OS) (s := s)
              (utDropSet_subA _) (utDropSet_subA _) (utDropSet_subA _) (utDropSet_subA _) (utDropSet_subA _)
              (utDropSet_subA _) hq)
          vcw := fun b ⟨bp, hbp, e⟩ v hv => J.bufOff.vcw b ⟨bp, hbp.1, e⟩ v hv.1
          pin := fun bp hbp => (J.bufOff.pin bp hbp.1).keepF fun t ht hO _ _ r x1 x2 x3 x4 e => by
            have hs : IsSlotA Z.th (sbWordA t) :=
              ⟨t, Or.inr ⟨(J.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
            have hs' : IsSlotA (dropThA D Z.th) (sbWordA t) := by
              by_contra h
              have := C.gone _ hO hs h
              rw [e] at this
              cases this
            have kt : specPtr t ∉ D := by
              obtain ⟨q, k, hq, h1, h2⟩ := ut_ownerA J.j.1.place (fun q k h => (dropThA_someA.1 h).2) hs'
              have ht' : Z.th t = some .tcb := (J.j.1.thT t).2 ht
              have tfit := J.j.1.place.fit t _ ht'
              have : q = t := by
                by_contra ne
                have a := J.j.1.place.apart q t k .tcb (dropThA_someA.1 hq).2 ht' ne
                have v : (sbWordA t).val = t.val + 64 := by
                  rw [sbWordA_eq]; exact (wa_valP _ _).trans (Nat.mod_eq_of_lt (by
                    simp only [ObjKindA.size] at tfit; simp; omega))
                have z : (ObjKindA.tcb).size = 4096 := rfl
                omega
              exact this ▸ (dropThA_someA.1 hq).1
            exact ⟨⟨ht, kt⟩, ⟨hO, C.slotOff _ hs'⟩, r, x1, x2, x3, x4, e⟩ }
      deadExt :=
        { vcpu := hde.1
          reply := hde.2.1
          replyTcb := hde.2.2
          asid := utDrop_deadAsidA J.deadExt.asid C.asidPools C.dead
          tvcpu := utDrop_deadTVcpuA J.deadExt.tvcpu C.dead
          vcDeadRun := fun v hv hd => J.deadExt.vcDeadRun v hv.1 (C.dead _ v hv.2 hd) }
      specFree := utDrop_specFreeA J.specFree
      utBlk := utDrop_utBlkA J.utBlk
      unmPt := utDrop_unmPtA J.unmPt C.unmObj
      tabS1 := fun q hq => utDrop_tabOffA (J.tabS1 q hq.1)
      tabExt := utDrop_extTabOffA J.tabExt
      specZero := utDrop_specZeroA J.specZero
      thPos := utDrop_thPosA J.thPos
      origLive := utDrop_origLiveA J.origLive J.nullOrig C.nullSlots
      nullOrig := utDrop_nullOrigA J.nullOrig
      sidle := utDrop_sidleA J.sidle (fun c hc => C.idleOf c (lt_of_lt_of_le hc (Fact.out)))
      curVcpuNone := J.curVcpuNone
      domOK := { J.domOK with }
      ipiZero := J.ipiZero
      ipcSorted := (J.ipcSorted.mono (Set.image_mono (show dropSetA D E ⊆ E from fun _ h => h.1))
        (Set.image_mono (show dropSetA D N ⊆ N from fun _ h => h.1))).of_q
        (QKeepA.of_back (fun _ _ h => (detype_someA.1 h).2) (DomKeepA.ofKey rfl))
      activeReplyScs := J.activeReplyScs.of_q (QKeepA.of_back (fun _ _ h => (detype_someA.1 h).2) (DomKeepA.ofKey rfl))
      bufVs := fun b ⟨bp, hbp, e⟩ => by
        have eP : utVsPtA st (dropSetA D Pp) Tb Lv s = utVsPtA st Pp Tb Lv s := by
          unfold utVsPtA
          rw [hps]
        rw [eP]
        exact J.bufVs b ⟨bp, hbp.1, e⟩
      j5 := utDrop_J5A J.j5 C.slotOff C.own _ _
      j7 := j7'
      ipcTh := ⟨fun q h => dropThA_someA.2 ⟨h.2, J.ipcTh.1 q h.1⟩,
        fun q h => dropThA_someA.2 ⟨h.2, J.ipcTh.2.1 q h.1⟩, fun q h => dropThA_someA.2 ⟨h.2, J.ipcTh.2.2 q h.1⟩⟩
      vsOk := utVsOk_of_J7A j7' hvs
      bufAl := fun t ht y hk => by
        change (if specPtr t ∈ D then none else σ.kheap (specPtr t)) = some (.tcb y) at hk
        split at hk
        · cases hk
        exact J.bufAl t ht.1 y hk
      zombieBnd := fun y hy => J.zombieBnd y hy.1
      devUtOff := by
        have eJ : ∀ q bytes, JointObjectA (dropZA D Z) (dropHA D H) q bytes → JointObjectA Z H q bytes := by
          rintro q bytes (⟨e, h⟩ | ⟨e, h⟩ | ⟨kind, h, e⟩ | ⟨k, h, e⟩)
          · refine Or.inl ⟨e, ?_⟩
            rcases h with h | h | h | h | h
            · exact Or.inl h.1
            · exact Or.inr (Or.inl h.1)
            · exact Or.inr (Or.inr (Or.inl h.1))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inl ⟨e, h.imp (fun h => h.1) (fun h => h.1)⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨kind, (dropThA_someA.1 h).2, e⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨k, (dropHA_someA.1 h).2, e⟩))
        exact ⟨fun u hu q b fi hc p bytes hj => J.devUtOff.obj u hu.1 q b fi hc p bytes (eJ p bytes hj),
          fun u hu q b fi hc => J.devUtOff.ks u hu.1 q b fi hc,
          fun u hu q b fi hc => J.devUtOff.idle u hu.1 q b fi hc,
          fun u hu q b fi hc v hv q' b' fi' hc' => J.devUtOff.sep u hu.1 q b fi hc v hv.1 q' b' fi' hc'⟩ }

/-- **The top drop of a RAM untyped** (module docstring). -/
theorem utDrop_topA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (C : UtDropC st D Z H OS Ac N E Rp Bf stack nA s σ m p sb fi) :
    JStage3A st AR (dropZA D Z) (dropHA D H) (dropSetA D OS) U Ac (dropSetA D Pp) Tb Lv ia ie (dropSetA D N)
        (dropSetA D E) (dropSetA D Rp) (dropBfA D Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a (detype D σ)
        (dropMA D m) ∧
      SymL st (dropHA D H) Z.Cs s := by
  obtain ⟨Rq, Nt, extra, x, P, hcx, hnd⟩ := C.place
  have hsys := utDrop_syslA P C.blk J.sys.sysl C.symL C.dropOK C.run hcx hnd C.fiLe C.utZero
  exact utDrop_genA J C.toUtDropG ⟨hsys.1, hsys.2.1⟩

end

end

end Fl4ProofsA64.P3
