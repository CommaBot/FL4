/-
# P2 (AArch64): the words a declining VM-fault path reads (#110, Part A step 3)

From `VmPre` (`P2/VmPre.lean`) at the entry state `s`:

* readable words at `s` (`VmRS`): `VmPre.rdNode` (this core's node), `rdKs` (the kernel globals below 256),
  `rdGate` / `rdHome` (a TCB's gate fields; its home fields when homed here), `rdTd` (the earliest timer's
  deadline), `rdSc` / `rdHead` (an SC's refill head, `ScRd`), `rdEp` (a locked endpoint), `rdFh` (the current
  thread's fault-handler slot);
* `update_timestamp` (`utW`, two node words) keeps the other words: `utNode`, `utFar`, `utCur`, `utCsc`,
  `utRhead`;
* `VmRd R T X`: the words the decline-relevant checks read at the post-`update_timestamp` state `X`
  (`sufficient`, the fault-handler cap, the endpoint, the handler's fields, `schedulable_here`'s words, the
  bitmap, the kernel globals), all in `R`; **`vm_rdOf`**: `VmRd (VmRS K Locks s) T X` after the entry's
  `update_timestamp`.

Gen 8 (ruling 3): `VmPre.scRd_of`, `cscR`, `affSc`, `tmcT`, `rhR` (formerly fields) derived from `BXI` and
x86_64 `VmBase`'s fields; `vm_qf` (moved from `P2/AccessVmAcc.lean`, statement unchanged) and `vm_epPl` give
`epAt`'s endpoint facts from `VmFootHyps.cap`, `VmPre.hEp` and `BXI`.

Premises: `VmPre`'s (`VmLayA`, `VmGlue`, `csc`, `hSc`, `cscCore`, `tmc`, `hEp`, `hyp`; module docstring of
`P2/VmPre.lean`).
-/
import Fl4ProofsA64.P2.VmPre
import Fl4ProofsA64.P2.AccessRefill
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InNode InW fld TcbSlot RegionOK GateField TimerField GField
  tcbOwner)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}
  {s : S}

/-! ## Readable words at the entry state -/

theorem ut_nodeAt (n o : U64) {X : S} :
    L.nodeAt (utW (L := L) X n) (L.cpu (utW (L := L) X n)) o = L.nodeAt X (L.cpu X) o := by
  rw [utW_cpu, nodeAt_of_ksb (utW_ksb X n)]


section rd
variable (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
include P

theorem VmPre.cT : L.curW s ∈ T := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := P.bxi
  exact hSQ.curT

theorem VmPre.notUser {b : U64} (h : region K b ≠ .none) : b ∉ K.user := fun hu => h (P.lay.user b hu).1

/-! ## The decline's SC, timer and release-head facts (gen 8, ruling 3: derived from x86_64 `VmBase`'s fields) -/

/-- An active SC of `Scs` whose `CORE` is this core is read by the path (`ScRd`): `hSc`, `VmLayA.scw` and the
refill ring's bounds (`SCsOK`'s `RefillsWF`). -/
theorem VmPre.scRd_of {c : U64} (hc : c ∈ Scs) (ha : L.rmax s c ≠ 0#u64) (hcore : L.mem s (scCoreA c) = L.cpu s) :
    ScRd (st := st) K s c := by
  have hwf : RefillsWF st s c (Z c) := (P.bxi.2.2.2.2.all _ hc).1 ha
  have hA : ScAcc (fun b => Aligned b ∧ region K b = .sc c) (fun _ => True) c (Z c) :=
    ⟨fun b hb hi => ⟨hb, P.lay.scw c (Z c) (P.hSc c hc) b hi⟩, fun _ _ _ => trivial, trivial⟩
  obtain ⟨h1, h2, h3⟩ := hA.head (L := L) hwf
  have e : scCoreA c = fld c 16#u64 := by unfold scCoreA fld layout.sc.CORE; rfl
  refine ⟨by rw [← e]; exact hcore, ?_⟩
  rintro b (rfl | rfl | rfl)
  exacts [h1, h2, h3]

/-- (formerly a field) The current SC: `ScRd` (`csc`, `cscCore`). -/
theorem VmPre.cscR : ScRd (st := st) K s (L.cscW s) :=
  P.scRd_of P.bxi.2.2.1.2.2.cur ((P.bxi.2.2.2.2.act _ P.bxi.2.2.1.2.2.cur).1 P.csc) P.cscCore

/-- x86_64 `VmBase.affSc` (a field there), from `BXI`'s `ScExtra.aff`: a bound SC's `CORE` is its thread's
`AFFINITY`. -/
theorem VmPre.affSc : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 →
    L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t) :=
  P.bxi.2.2.1.2.2.aff

/-- (formerly the field `tmc`) The earliest timer's thread is a TCB of `T` with a set deadline, in this core's
timer tree (`tmc`, and `BXI`'s `TimerOK.min`). -/
theorem VmPre.tmcT (h0 : L.mem s (tmA (L := L) s) ≠ 0#u64) : L.mem s (tmA (L := L) s) ∈ T ∧
    L.mem s (tdA (L.mem s (tmA (L := L) s))) ≠ 0#u64 ∧
    OwnMap.treeCore (L.mem s (thA (L.mem s (tmA (L := L) s)))) = L.cpu s := by
  obtain ⟨⟨Q, Rq, hq⟩, -, ⟨-, -, hX⟩, -⟩ := P.bxi
  exact ⟨(hX.tm.min _ hq.cur).resolve_left h0, P.tmc h0⟩

/-- The release-queue head (when there is one): a TCB of `T` whose SC is an active SC of `Scs` with `CORE` = this
core (`BXI`'s release queue, bound SC, `BoundInv.sact` and `ScAff`). -/
theorem VmPre.rhSc (h0 : L.mem s (rhA (L := L) s) ≠ 0#u64) : L.mem s (rhA (L := L) s) ∈ T ∧
    L.mem s (scA (L.mem s (rhA (L := L) s))) ∈ Scs ∧ L.mem s (scA (L.mem s (rhA (L := L) s))) ∈ Ac ∧
    L.mem s (scCoreA (L.mem s (scA (L.mem s (rhA (L := L) s))))) = L.cpu s := by
  obtain ⟨⟨Q, Rq, hq⟩, hb, ⟨-, -, hX⟩, -, -⟩ := P.bxi
  have hrel := hq.release _ hq.cur
  have hm : L.mem s (rhA (L := L) s) ∈ Rq (L.cpu s) := by
    have hd : L.mem s (rhA (L := L) s) = (Rq (L.cpu s)).headD 0#u64 := hrel.head
    revert hd
    cases Rq (L.cpu s) with
    | nil => exact fun hd => absurd hd h0
    | cons r rs => exact fun hd => by rw [hd]; simp
  have hT := hrel.mem _ hm
  have hin := hq.inR _ hq.cur _ hm
  have hfl := (hq.released _ hT).2 (by rw [hin]; exact hm)
  have hne := hb.r _ hT hfl
  exact ⟨hT, (hX.bound _ hT hne).1, hb.sact _ hT (Or.inr (Or.inl hfl)) hne, by rw [hX.aff _ hT hne, hin]⟩

/-- (formerly a field) The release-queue head is a TCB of `T` whose SC the path reads (`ScRd`): `BXI`'s release
queue, bound SC and `ScAff`. -/
theorem VmPre.rhR (h0 : L.mem s (rhA (L := L) s) ≠ 0#u64) : L.mem s (rhA (L := L) s) ∈ T ∧
    ScRd (st := st) K s (L.mem s (scA (L.mem s (rhA (L := L) s)))) := by
  obtain ⟨hT, hsc, hac, hc⟩ := P.rhSc h0
  exact ⟨hT, P.scRd_of hsc ((P.bxi.2.2.2.2.act _ hsc).1 hac) hc⟩

theorem VmPre.rdNode (o : U64) (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    VmRS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) := by
  refine ⟨nodeAt_aligned P.np ho h8, P.notUser (by rw [P.lay.node _ _ (P.inNode o ho)]; simp), Or.inl ?_⟩
  show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) (L.nodeAt s (L.cpu s) o))
  rw [P.own_node o ho]; rfl

theorem VmPre.rdKs {o : U64} (ho : o.val < 256) (h8 : o.val % 8 = 0) :
    VmRS (st := st) K Locks s (core.num.U64.wrapping_add (L.ksb s) o) := by
  obtain ⟨k8, kf⟩ := P.lay.ksf
  rw [P.kb] at k8 kf
  have hv : (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have ha : Aligned (core.num.U64.wrapping_add (L.ksb s) o) := by unfold Aligned; omega
  have hr : region K (core.num.U64.wrapping_add (L.ksb s) o) = .none :=
    P.lay.ks _ ha (by rw [hv, P.kb]; omega) (by rw [hv, P.kb]; omega)
  refine ⟨ha, fun hu => (P.lay.user _ hu).2 ⟨by rw [hv, P.kb]; omega, by rw [hv, P.kb]; omega⟩, Or.inr ?_⟩
  show own K (L.mem s) _ = .gate
  simp only [own, hr]

theorem VmPre.fldv {t off : U64} (ht : K.heap t = some .tcb) (h2 : off.val < 4096) :
    (fld t off).val - t.val = off.val := by
  unfold fld; rw [tcb_wadd_val (P.lay.tcbA t ht) h2]; omega

theorem VmPre.own_tcb {t off : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (m : U64 → U64) : own K m (fld t off) = tcbOwner m t off.val := by
  simp only [own, P.lay.tcbw t ht off h1 h2, P.fldv ht h2]

theorem VmPre.rdTcb {t off : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (h8 : off.val % 8 = 0) (hp : RPerm (own K) (L.cpu s) (Locks s) (L.mem s) (fld t off)) :
    VmRS (st := st) K Locks s (fld t off) :=
  ⟨field_aligned (P.lay.tcbA t ht) h2 h8, P.notUser (by rw [P.lay.tcbw t ht off h1 h2]; simp), hp⟩

/-- A TCB's gate field. -/
theorem VmPre.rdGate {t off : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (h8 : off.val % 8 = 0) (hg : GateField off.val) : VmRS (st := st) K Locks s (fld t off) :=
  P.rdTcb ht h1 h2 h8 (Or.inr (by
    show own K (L.mem s) (fld t off) = .gate
    rw [P.own_tcb ht h1 h2]; simp only [tcbOwner, if_pos hg]))

/-- A home field of a TCB homed on this core. -/
theorem VmPre.rdHome {t off : U64} (ht : K.heap t = some .tcb) (haff : L.mem s (affA t) = L.cpu s)
    (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h8 : off.val % 8 = 0) (hg : ¬ GateField off.val)
    (htm : ¬ TimerField off.val) (hG : ¬ GField off.val) : VmRS (st := st) K Locks s (fld t off) :=
  P.rdTcb ht h1 h2 h8 (Or.inl (by
    show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) (fld t off))
    rw [P.own_tcb ht h1 h2]; simp only [tcbOwner, if_neg hg, if_neg htm, if_neg hG]; exact haff))

/-- The earliest timer's deadline (`tmc`: in this core's timer tree). -/
theorem VmPre.rdTd (h0 : L.mem s (tmA (L := L) s) ≠ 0#u64) :
    VmRS (st := st) K Locks s (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64) := by
  obtain ⟨hT, hd, hc⟩ := P.tmcT h0
  have ht := P.hT _ hT
  refine P.rdTcb (off := 3528#u64) ht (by simp) (by simp) (by simp) (Or.inl ?_)
  show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) (fld _ 3528#u64))
  rw [P.own_tcb ht (by simp) (by simp)]
  have hg : ¬ GateField (3528#u64 : U64).val := by simp [GateField]
  have htf : TimerField (3528#u64 : U64).val := by simp [TimerField]
  have hd' : (L.mem s (fld (L.mem s (tmA (L := L) s)) OwnMap.oTIMER_DEADLINE)).val ≠ 0 := by
    intro e; apply hd; apply UScalar.eq_of_val_eq
    show (L.mem s (fld (L.mem s (tmA (L := L) s)) OwnMap.oTIMER_DEADLINE)).val = _
    simp [e]
  simp only [tcbOwner, if_neg hg, if_pos htf, OwnMap.tOwner, if_pos hd']
  exact hc

/-- A word of an SC whose `CORE` is this core. -/
theorem VmPre.rdSc {c b : U64} (hc : L.mem s (fld c 16#u64) = L.cpu s) (ha : Aligned b)
    (hr : region K b = .sc c) : VmRS (st := st) K Locks s b := by
  refine ⟨ha, P.notUser (by rw [hr]; simp), ?_⟩
  by_cases h16 : b.val = c.val + 16
  · right; show own K (L.mem s) b = .gate; simp only [own, hr, if_pos h16]
  · left; show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) b); simp only [own, hr, if_neg h16]; exact hc

/-- (gen 9, x86_64 `VmBase.scacc`) An SC of `Scs` whose `CORE` is this core: every word readable, its ring and
`CONSUMED` writable (`hSc`, `VmLayA.scw`). -/
theorem VmPre.scacc {c : U64} (hc : c ∈ Scs) (hcore : L.mem s (scCoreA c) = L.cpu s) :
    ScAcc (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s) c (Z c) := by
  have e : scCoreA c = fld c 16#u64 := by unfold scCoreA fld layout.sc.CORE; rfl
  have hcf : L.mem s (fld c 16#u64) = L.cpu s := by rw [← e]; exact hcore
  have hr : ∀ b, InSC c (Z c) b → region K b = .sc c := fun b hb => P.lay.scw c (Z c) (P.hSc c hc) b hb
  obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc c hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hw : ∀ b, Aligned b → InSC c (Z c) b → b.val ≠ c.val + 16 → VmWS (st := st) K Locks s b := by
    intro b hb hin h16
    refine ⟨hb, ?_⟩
    show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) b)
    simp only [own, hr b hin, if_neg h16]; exact hcf
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  refine ⟨fun b hb hin => P.rdSc hcf hb (hr b hin), fun b hb hin => hw b hb ⟨by have := hin.1; omega, hin.2⟩
    (by have := hin.1; omega), hw _ (by unfold Aligned; rw [hv, hcv]; omega) ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩
    (by rw [hv, hcv]; omega)⟩

theorem VmPre.rdHead {c : U64} (h : ScRd (st := st) K s c) :
    RdHead (L := L) (VmRS (st := st) K Locks s) s c := by
  obtain ⟨hc, hw⟩ := h
  exact ⟨P.rdSc hc (hw _ (Or.inl rfl)).1 (hw _ (Or.inl rfl)).2,
    P.rdSc hc (hw _ (Or.inr (Or.inl rfl))).1 (hw _ (Or.inr (Or.inl rfl))).2,
    P.rdSc hc (hw _ (Or.inr (Or.inr rfl))).1 (hw _ (Or.inr (Or.inr rfl))).2⟩

/-- A word of a locked endpoint. -/
theorem VmPre.rdEp {p b : U64} (hp : K.heap p = some .ep) (hb : InW p 16 b) (ha : Aligned b)
    (hl : Locks s p) : VmRS (st := st) K Locks s b := by
  have hr := P.lay.epw p hp b hb
  refine ⟨ha, P.notUser (by rw [hr]; simp), Or.inl ?_⟩
  show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) b)
  simp only [own, hr]; exact hl

/-- A TCB's own slot `i < 6` (gate-owned): its two cap words. -/
theorem VmPre.rdTslot {y i sl : U64} (hy : K.heap y = some .tcb) (h : obj.Tcb.slot y i = ok sl) (hi : i.val < 6) :
    VmRS (st := st) K Locks s sl ∧ VmRS (st := st) K Locks s (core.num.U64.wrapping_add sl 8#u64) := by
  obtain ⟨hs, hts⟩ := P.lay.tslot _ hy _ sl h hi
  have h8 := P.lay.slot8 sl hs
  have hf := P.lay.slotf sl hs
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have k : ∀ b : U64, InW sl 16 b → Aligned b → VmRS (st := st) K Locks s b := fun b hb ha => by
    have hr := P.lay.slotw sl hs b ⟨hb.1, by have := hb.2; omega⟩
    refine ⟨ha, P.notUser (by rw [hr]; simp), Or.inr ?_⟩
    show own K (L.mem s) b = .gate
    have ho : ¬ 16 ≤ b.val - sl.val := by have := hb.2; have := hb.1; omega
    simp only [own, hr, OwnMap.slotOwner, if_neg ho, if_pos hts]
  exact ⟨k sl ⟨le_refl _, by omega⟩ h8, k _ ⟨by omega, by omega⟩ (by unfold Aligned; omega)⟩

/-- The current thread's fault-handler slot (a TCB slot: gate-owned). -/
theorem VmPre.rdFh {sl : U64} (h : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_FAULT_HANDLER = ok sl) :
    VmRS (st := st) K Locks s sl ∧ VmRS (st := st) K Locks s (core.num.U64.wrapping_add sl 8#u64) :=
  P.rdTslot (P.hT _ P.cT) h (by simp [layout.tcb.SLOT_FAULT_HANDLER])

/-! ## What `update_timestamp` keeps -/

theorem VmPre.utNode (n : U64) {o : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0)
    (h1 : o.val ≠ layout.node.CUR_TIME.val) (h2 : o.val ≠ layout.node.CONSUMED.val) :
    L.mem (utW (L := L) s n) (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
  have hN := P.np
  refine utW_mem hN n (nodeAt_aligned hN ho h8) (fun e => h1 ?_) (fun e => h2 ?_)
  · have := congrArg UScalar.val e
    unfold ctA at this
    rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.CUR_TIME])] at this
    omega
  · have := congrArg UScalar.val e
    unfold cnA at this
    rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.CONSUMED])] at this
    omega

/-- A word outside this core's node keeps its value. -/
theorem VmPre.utFar (n : U64) {b : U64} (ha : Aligned b) (hr : region K b ≠ .node (L.cpu s)) :
    L.mem (utW (L := L) s n) b = L.mem s b := by
  refine utW_mem P.np n ha (fun e => hr ?_) (fun e => hr ?_)
  · rw [e]; exact P.lay.node _ _ (P.inNode _ (by simp [layout.node.CUR_TIME]))
  · rw [e]; exact P.lay.node _ _ (P.inNode _ (by simp [layout.node.CONSUMED]))

theorem VmPre.utCur (n : U64) : L.curW (utW (L := L) s n) = L.curW s := by
  unfold LawfulStore.curW
  rw [ut_nodeAt]
  exact P.utNode n (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD, layout.node.CUR_TIME]) (by simp [layout.node.CUR_THREAD, layout.node.CONSUMED])

theorem VmPre.utCsc (n : U64) : L.cscW (utW (L := L) s n) = L.cscW s := by
  unfold LawfulStore.cscW LawfulStore.nodeA
  rw [ut_nodeAt]
  exact P.utNode n (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])

theorem VmPre.utRhead (n : U64) {c : U64} (h : ScRd (st := st) K s c) :
    L.rhead (utW (L := L) s n) c = L.rhead s c := by
  obtain ⟨ha, hr⟩ := h.2 _ (Or.inl rfl)
  unfold LawfulStore.rhead
  exact P.utFar n ha (by rw [hr]; simp)

theorem VmPre.utRdHead (n : U64) {R : U64 → Prop} {c : U64} (h : ScRd (st := st) K s c)
    (hR : RdHead (L := L) R s c) : RdHead (L := L) R (utW (L := L) s n) c := by
  unfold RdHead at *
  rw [P.utRhead n h]; exact hR

theorem VmPre.utTcb (n : U64) {t off : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val)
    (h2 : off.val < 4096) (h8 : off.val % 8 = 0) :
    L.mem (utW (L := L) s n) (fld t off) = L.mem s (fld t off) :=
  P.utFar n (field_aligned (P.lay.tcbA t ht) h2 h8) (by rw [P.lay.tcbw t ht off h1 h2]; simp)

end rd

/-- The fault-handler cap's words keep their values across `update_timestamp`. -/
theorem VmPre.utCap (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (n : U64) {sl : U64}
    (hsl : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_FAULT_HANDLER = ok sl) :
    obj.Slot.cap st sl (utW (L := L) s n) = obj.Slot.cap st sl s := by
  obtain ⟨h1, h2⟩ := P.rdFh hsl
  obtain ⟨hs, -⟩ := P.lay.tslot _ (P.hT _ P.cT) _ sl hsl (by simp [layout.tcb.SLOT_FAULT_HANDLER])
  have r1 : region K sl ≠ .node (L.cpu s) := fun e => by
    rw [P.lay.slotw sl hs sl ⟨le_refl _, by omega⟩] at e; cases e
  have r2 : region K (core.num.U64.wrapping_add sl 8#u64) ≠ .node (L.cpu s) := fun e => by
    have hf := P.lay.slotf sl hs
    have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    rw [P.lay.slotw sl hs _ ⟨by omega, by omega⟩] at e; cases e
  unfold obj.Slot.cap
  rw [L.read_pair_eq, L.read_pair_eq, P.utFar n h1.1 r1, P.utFar n h2.1 r2]

/-! ## The receive queue an accepted run dequeues (moved here from `P2/AccessVmAcc.lean` in gen 8) -/

/-- **The receive head of an endpoint in the receive state, and its successor**, are TCBs of `T` blocked on
receive on that endpoint (from `BXI`'s queue relation `EpsWit` and `EpTy`). -/
theorem vm_qf {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {X : S}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) {ptr dest : U64} (hpH : H ptr = some .ep)
    (hst : L.epState X ptr = obj.EP_RECV) (hhd : dest = L.mem X (epHeadA ptr)) :
    ∀ y, (y = dest ∨ ((L.epQ X ptr).end ≠ dest ∧ y = L.mem X (nextA .Ep dest))) →
      y ∈ T ∧ L.mem X (blockA y) = ptr ∧ L.mem X (stA y) = sched.TS_BLOCKED_ON_RECV := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := hI
  obtain ⟨E, EQ, w1, -, -, w4, -, w6⟩ := hSQ.eps
  have hpE : ptr ∈ E := (w6.2.2.1 ptr).2 (Or.inl hpH)
  have hR := (w1 ptr hpE).2.2
  have h2 : L.epState X ptr = 2#u64 := by rw [hst]; simp [obj.EP_RECV]
  -- the listed threads are members of the queue, and so is `dest`
  have hin : ∀ y, (y = dest ∨ ((L.epQ X ptr).end ≠ dest ∧ y = L.mem X (nextA .Ep dest))) →
      y ∈ EQ ptr ∧ dest ∈ EQ ptr := by
    intro y hy
    match hq : EQ ptr, hR with
    | [], _ =>
      have := (w6.2.2.2.2.2 ptr hpE hq).1 hpH
      rw [h2] at this; exact absurd this (by decide)
    | z :: zs, hR' =>
      have hz : dest = z := by rw [hhd]; simpa [LawfulStore.epQ] using hR'.head
      subst hz
      refine ⟨?_, List.mem_cons_self⟩
      rcases hy with rfl | ⟨hne, rfl⟩
      · exact List.mem_cons_self
      · obtain ⟨-, hnx, -⟩ := hR'.seg
        cases zs with
        | nil => exact absurd (by simpa using hR'.last : (L.epQ X ptr).end = dest) hne
        | cons w ws => rw [hnx]; simp
  intro y hy
  obtain ⟨hyQ, hdQ⟩ := hin y hy
  obtain ⟨-, hby, -⟩ := w4 ptr hpE y hyQ
  obtain ⟨-, hbd, hbl⟩ := w4 ptr hpE dest hdQ
  have hsame := w6.2.2.2.1 ptr hpE y hyQ dest hdQ
  obtain ⟨k1, -, k3⟩ := w6.2.2.2.2.1 ptr hpE dest hdQ
  refine ⟨hR.mem y hyQ, hby, ?_⟩
  rw [hsame]
  rcases hbl with e | e | e
  · exact absurd (k1 e) (by rw [h2]; decide)
  · exact e
  · exact absurd (k3 e) (by rw [h2]; decide)

/-- An endpoint of P1's heap is placed (`BXI`'s `EpsWit`). -/
theorem vm_epPl {Ω Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {X : S} {ptr : U64}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hpH : H ptr = some .ep) : EpPlaced T ptr := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := hI
  obtain ⟨E, EQ, w1, -, -, -, -, w6⟩ := hSQ.eps
  exact (w1 ptr ((w6.2.2.1 ptr).2 (Or.inl hpH))).1

/-- **The fault-handler endpoint after `update_timestamp`**: a `K.heap` endpoint, locked (`VmGlue`), its two
words aligned words of its region, and its receive head in `T`. -/
theorem VmPre.epAt (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {n : U64} {a a1 : A}
    (eu : sched.update_timestamp st ar s a = ok (utW (L := L) s n, a1)) {sl ptr badge : U64} {x y g gr : Bool}
    (hsl : obj.Tcb.slot (L.curW (utW (L := L) s n)) layout.tcb.SLOT_FAULT_HANDLER = ok sl)
    (hcap : obj.Slot.cap st sl (utW (L := L) s n) = ok (capability.Cap.Endpoint ptr badge x y g gr)) :
    K.heap ptr = some .ep ∧ Locks s ptr ∧ Aligned (epTSA ptr) ∧ Aligned (epHeadA ptr) ∧
      region K (epTSA ptr) = .obj ptr ∧ region K (epHeadA ptr) = .obj ptr ∧
      (L.epState s ptr = obj.EP_RECV → L.mem s (epHeadA ptr) ∈ T) := by
  have hl : Locks s ptr := P.glue a _ a1 sl ptr badge x y g gr eu hsl hcap
  have hpH : H ptr = some .ep := by
    have h1 := (P.hyp a _ a1 eu).cap
    rw [hsl, WP.spec_ok, hcap, WP.spec_ok] at h1
    exact h1.1 ptr badge x y g gr rfl
  have hK := P.hEp ptr hpH
  obtain ⟨h16, hfit, -⟩ := vm_epPl P.bxi hpH
  have hhd : L.epState s ptr = obj.EP_RECV → L.mem s (epHeadA ptr) ∈ T := fun hst =>
    (vm_qf P.bxi hpH hst rfl _ (Or.inl rfl)).1
  have hts : (epTSA ptr).val = ptr.val + 8 := by
    unfold epTSA
    have : layout.ep.TAIL_STATE.val = 8 := by unfold layout.ep.TAIL_STATE; rfl
    rw [core.num.U64.wrapping_add_val_eq, this]
    simp [U64.size_def, U64.numBits]; omega
  have hhv : (epHeadA ptr).val = ptr.val := epHeadA_val
  exact ⟨hK, hl, by unfold Aligned; omega, by unfold Aligned; omega, P.lay.epw ptr hK _ ⟨by omega, by omega⟩,
    P.lay.epw ptr hK _ ⟨by omega, by omega⟩, hhd⟩

/-! ## The decline's reads after `update_timestamp` -/

/-- **The words a declining VM-fault path reads** at its post-`update_timestamp` state `X` (current thread
`L.curW X`), all in `R`; `T` the threads its queues hold. -/
structure VmRd (R : U64 → Prop) (T : Set U64) (X : S) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X (L.cpu X) o)
  ks : ∀ o : U64, o.val < 256 → o.val % 8 = 0 → R (core.num.U64.wrapping_add (L.ksb X) o)
  fh : ∀ sl, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)
  ep : ∀ sl ptr badge x y g gr, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    obj.Slot.cap st sl X = ok (capability.Cap.Endpoint ptr badge x y g gr) →
    R (epTSA ptr) ∧ R (epHeadA ptr) ∧ (L.epState X ptr = obj.EP_RECV → L.mem X (epHeadA ptr) ∈ T)
  gate : ∀ d ∈ T, ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → GateField off.val →
    R (fld d off)
  home : ∀ d ∈ T, L.mem X (affA d) = L.cpu X → ∀ off : U64, 192 ≤ off.val → off.val < 4096 →
    off.val % 8 = 0 → ¬ GateField off.val → ¬ TimerField off.val → ¬ GField off.val → R (fld d off)
  td : L.mem X (tmA (L := L) X) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem X (tmA (L := L) X)) 3528#u64)
  rs : L.mem X (rhA (L := L) X) ≠ 0#u64 → R (scA (L.mem X (rhA (L := L) X))) ∧
    RdHead (L := L) R X (L.mem X (scA (L.mem X (rhA (L := L) X))))
  suf : RdHead (L := L) R X (L.cscW X)

/-- **`VmRd` after the entry's `update_timestamp`**, for the entry state's read set. -/
theorem vm_rdOf (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {a a1 : A}
    {X : S} (eu : sched.update_timestamp st ar s a = ok (X, a1)) :
    VmRd (st := st) (VmRS (st := st) K Locks s) T X := by
  have eu0 := eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  have eS := (Prod.mk.inj (ok_inj_ff eu)).1
  subst eS
  have etm : L.mem (utW (L := L) s n) (tmA (L := L) (utW (L := L) s n)) = L.mem s (tmA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.TIMER_MIN) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have erh : L.mem (utW (L := L) s n) (rhA (L := L) (utW (L := L) s n)) = L.mem s (rhA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.RELEASE_HEAD) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
  refine
    { nd := fun o ho h8 => by rw [ut_nodeAt]; exact P.rdNode o ho h8
      ks := fun o ho h8 => by rw [utW_ksb]; exact P.rdKs ho h8
      fh := fun sl hsl => by rw [P.utCur n] at hsl; exact P.rdFh hsl
      ep := ?_
      gate := fun d hd off h1 h2 h8 hg => P.rdGate (P.hT d hd) h1 h2 h8 hg
      home := fun d hd haff off h1 h2 h8 hg htm hG => by
        have e : L.mem (utW (L := L) s n) (affA d) = L.mem s (affA d) :=
          P.utTcb n (off := 3520#u64) (P.hT d hd) (by simp) (by simp) (by simp)
        rw [e, utW_cpu] at haff
        exact P.rdHome (P.hT d hd) haff h1 h2 h8 hg htm hG
      td := fun h0 => by rw [etm] at h0 ⊢; exact P.rdTd h0
      rs := ?_
      suf := by rw [P.utCsc n]; exact P.utRdHead n P.cscR (P.rdHead P.cscR) }
  · intro sl ptr badge x y g gr hsl hcap
    obtain ⟨-, hl, aTS, aHd, rTS, rHd, hhd⟩ := P.epAt eu0 hsl hcap
    refine ⟨⟨aTS, P.notUser (by rw [rTS]; simp), Or.inl (by
        show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) _); simp only [own, rTS]; exact hl)⟩,
      ⟨aHd, P.notUser (by rw [rHd]; simp), Or.inl (by
        show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) _); simp only [own, rHd]; exact hl)⟩, fun hst => ?_⟩
    have e1 : L.epState (utW (L := L) s n) ptr = L.epState s ptr := by
      unfold LawfulStore.epState; rw [P.utFar n aTS (by rw [rTS]; simp)]
    rw [e1] at hst
    rw [P.utFar n aHd (by rw [rHd]; simp)]
    exact hhd hst
  · intro h0
    rw [erh] at h0 ⊢
    obtain ⟨hT, hsc⟩ := P.rhR h0
    have esc : L.mem (utW (L := L) s n) (scA (L.mem s (rhA (L := L) s))) =
        L.mem s (scA (L.mem s (rhA (L := L) s))) :=
      P.utTcb n (off := 3464#u64) (P.hT _ hT) (by simp) (by simp) (by simp)
    rw [esc]
    exact ⟨P.rdGate (off := 3464#u64) (P.hT _ hT) (by simp) (by simp) (by simp) (by simp [GateField]),
      P.utRdHead n hsc (P.rdHead hsc)⟩

end

end Fl4ProofsA64.P2.PathObl
