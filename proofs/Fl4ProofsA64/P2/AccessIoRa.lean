-- GENERATED from Fl4Proofs/P2/AccessIoRa.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathSide.read_aligned` for the I/O port path's declines (line p2io)

A run that declines at the entry `s` reads only aligned words at every alternative `s'`.
At `s'` the CSpace walk may meet a slot whose cap differs from `s` (a non-TCB slot held
`Null` / `Frame` at `s` changes only to `Null` / `Frame`, `Alt.clsEq`), and that slot can lie
outside `IoRS`; but it is a slot of `K.slots`, hence aligned, and the walk stops there. A CNode
cap met at `s'` was there at `s` (`slot_back`), so the walk stays in the entry's CNode set `C`.

* `IoMidD`: the words the checks between the prefix and the invocation read (`IoMid`
  without the invocation's facts, the looked-up slot for every lookup);
* `ioTail.guardD`: a declining `ioTail` on the guarded store ends as the real run
  (every decline happens before `handle_invocation`);
* `io_alt_midD`: `IoMidD` for `R = Aligned` at an alternative's post-prefix state:
  addresses fixed by `IoPre`, the walk's slots in `K.slots`, memory-dependent addresses
  (current SC, timer, release head) through the prefix (`prefix_writes`) and `Alt.read`;
* `io_ra_dec`: **`PathSide.read_aligned` from a declining entry** (formerly the premise
  `hra` of `io_pathSide`).

Premises: those of `IoPre`.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoDecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW GateField TimerField)

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- The words the checks between the prefix and the invocation read at the
post-prefix state `s2` (entry `s`, current thread `t`, `C` the CNodes the walk may
enter, `sl` the CTABLE slot), for a run that may decline at any check. -/
structure IoMidD (R : U64 → Prop) (s s2 : S) (t : U64) (C : U64 → U64 → Prop) (sl : U64) : Prop where
  k : L.ksb s2 = L.ksb s
  c : L.cpu s2 = L.cpu s
  cur : L.curW s2 = t
  r10 : R (regA t layout.reg.X2)
  cap : R (regA t layout.reg.CAP)
  yld : R (core.num.U64.wrapping_add t 3472#u64)
  hsl : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl
  hR0 : R sl
  hR8 : R (core.num.U64.wrapping_add sl 8#u64)
  hRc : WalkRc (st := st) R s2 C
  hcl : WalkCl (st := st) s2 C
  hroot : ∀ p r gs g, obj.Slot.cap st sl s2 = ok (.CNode p r gs g) → C p r
  hRf : ∀ cptr x, cspace.lookup_slot st s2 t cptr = ok (.Ok x) →
    R x.slot ∧ R (core.num.U64.wrapping_add x.slot 8#u64)
  ib : R (core.num.U64.wrapping_add t 3512#u64)
  bs : ∀ bsl, obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok bsl → R bsl ∧ R (core.num.U64.wrapping_add bsl 8#u64)
  rh : RdHead (L := L) R s2 (L.cscW s2)
  td : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem s2 (tmA (L := L) s2)) 3528#u64)
  rs : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → R (scA (L.mem s2 (rhA (L := L) s2))) ∧
    RdHead (L := L) R s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))
  dt : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.DOMAIN_TIME)
  cd : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.CUR_DOMAIN)
  af : R (affA t)
  dom : R (core.num.U64.wrapping_add t 3432#u64)
  sc : R (scA t)
  inq : R (inqA t)

-- a64: not ported ioTail.guardD

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}

/-- **`IoMidD` (aligned reads) at an alternative's post-prefix state.** -/
theorem io_alt_midD {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {nx : U64} {s1' s2' : S} {a1 : A}
    (hs1 : obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1')  -- a64: 2#u64->4#u64
    (hu : sched.update_timestamp st ar s1' a = ok (s2', a1)) :
    ∃ C sl, IoMidD (L := L) (fun b => Aligned b) s' s2' (L.curW s) C sl := by
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have nC := (P.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD])).1
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]; exact G.m _ nC
  obtain ⟨⟨Q, Rq, hq⟩, -, ⟨hO, -, -⟩, -, hS⟩ := P.bxi
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [Al.cpu]; exact P.np.ksb Al.ksb
  have hcT' : L.curW s' ∈ T := by rw [hcur]; exact P.cT
  have hcC' : L.cpu s' ∈ Cs := by rw [Al.cpu]; exact hq.cur
  rw [← hcur] at hs1
  have w := prefix_writes ar hA P.tp hN' hcT' hs1 hu
  -- words kept through the prefix and equal at the alternative
  have nk : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.CUR_TIME.val →
      o.val ≠ layout.node.CONSUMED.val →
      L.mem s2' (L.nodeAt s2' (L.cpu s2') o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o h1 h2 h3 h4
    rw [w.2.1, nodeAt_of_ksb w.1, pre_node w P.tp hN' hcT' h1 h2 h3 h4, G.node]
    exact G.m _ (P.nd (Locks := Locks) o h1 h2).1
  have po : ∀ b, OutsideObjs st T Cs s b → IoRS (st := st) K Locks s b → L.mem s2' b = L.mem s b := by
    intro b hb hr
    rw [pre_out w hN' hcC' hcT' P.tp (hb.ksb Al.ksb)]
    exact G.m _ hr
  have tk : ∀ u ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →  -- a64: 392->528
      L.mem s2' (core.num.U64.wrapping_add u K) = L.mem s' (core.num.U64.wrapping_add u K) := by
    intro u hu K hK h8 h392
    have hx := P.tp u hu
    refine w.2.2 _ (field_aligned hx hK h8) ?_
    rintro (⟨K', hK', e⟩ | e | e)
    · exact tcb_word_ne hx (P.tp _ hcT') hK (by omega) (fun _ => by omega) e
    · exact tcb_node_ne hN' hu hx hK (by simp [layout.node.CUR_TIME]) e
    · exact tcb_node_ne hN' hu hx hK (by simp [layout.node.CONSUMED]) e
  have slA : ∀ sl ∈ K.slots, Aligned sl ∧ Aligned (core.num.U64.wrapping_add sl 8#u64) := by
    intro sl hsl
    have h8 := P.lay.slot8 sl hsl
    have hf := P.lay.slotf sl hsl  -- a64: `VmLayA` splits x86_64 `slot8`
    have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    exact ⟨h8, by unfold Aligned; omega⟩
  -- the prefix keeps every capability slot
  have sk : ∀ sl ∈ K.slots, obj.Slot.cap st sl s2' = obj.Slot.cap st sl s' := by
    intro sl hsl
    have h8 := P.lay.slot8 sl hsl
    have hf := P.lay.slotf sl hsl  -- a64: `VmLayA` splits x86_64 `slot8`
    have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have np : ∀ b, InW sl 32 b → Aligned b → L.mem s2' b = L.mem s' b := by
      intro b hb ha
      obtain ⟨p1, p2, p3⟩ := prefix_slot P hsl hb
      refine w.2.2 _ ha ?_
      rintro (⟨K', hK', e⟩ | e | e)
      · obtain ⟨k, hk, e2⟩ := regA_eq P.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
        have ek : K' = k := UScalar.eq_of_val_eq (by rw [hK', hk]; simp [layout.reg.FAULT_IP])
        exact p1 (by rw [e2, e, hcur, ek])
      · exact p2 (e.trans (G.node _))
      · exact p3 (e.trans (G.node _))
    unfold obj.Slot.cap
    rw [L.read_pair_eq, L.read_pair_eq, np sl ⟨le_refl _, by omega⟩ h8,
      np _ ⟨by omega, by omega⟩ (slA sl hsl).2]
  -- the walk
  obtain ⟨C, hroot, hcl, hC⟩ := P.walk
  have hcl2 : WalkCl (st := st) s2' C := by
    intro p r m y p' r' gs' g' hp hm hc
    have hs := (hC p r m y hp hm).1
    rw [sk _ hs] at hc
    exact hcl p r m y p' r' gs' g' hp hm (slot_back P Al hs hc (Or.inl ⟨_, _, _, _, rfl⟩))
  have hsl0 := (P.lay.tslot _ (P.hT _ P.cT) layout.tcb.SLOT_CTABLE _ (tcb_slot_ctable _)
    (by simp [layout.tcb.SLOT_CTABLE])).1
  have hroot2 : ∀ p r gs g, obj.Slot.cap st (L.curW s) s2' = ok (.CNode p r gs g) → C p r := by
    intro p r gs g hc
    rw [sk _ hsl0] at hc
    exact hroot p r gs g (slot_back P Al hsl0 hc (Or.inl ⟨_, _, _, _, rfl⟩))
  have hRf : ∀ cptr (x : cspace.Resolved), cspace.lookup_slot st s2' (L.curW s) cptr = ok (.Ok x) →
      Aligned x.slot ∧ Aligned (core.num.U64.wrapping_add x.slot 8#u64) := by
    intro cptr x h
    unfold cspace.lookup_slot at h
    rw [tcb_slot_ctable] at h; simp only [bind_ok] at h
    obtain ⟨root, er, h⟩ := bind_eq_ok h
    obtain ⟨p, r, m, y, hp, hm, e⟩ := rab_loop_slot st C hcl2 66 root _ 65#u64 x (by simp)
      (fun p r gs g e => hroot2 p r gs g (e ▸ er)) h
    rw [e]; exact slA _ (hC p r m y hp hm).1
  -- the SC head words
  have hd : ∀ {c : U64}, c ∈ Scs → OutsideObjs st T Cs s (headA c) := fun {c} hc => by
    obtain ⟨hP, hz⟩ := hO.sc _ hc
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hh := headA_val' hP hz
    exact hq.omega _ (hS.sub _ ((hS.all _ hc).2.2 _ (by unfold Aligned; omega) ⟨by omega, by omega⟩))
  have rdT : ∀ sc, OutsideObjs st T Cs s (headA sc) → RdHead (L := L) (IoRS (st := st) K Locks s) s sc →
      RdHead (L := L) (fun b => Aligned b) s2' sc := by
    intro sc ho h
    have e := po _ ho h.1
    unfold RdHead LawfulStore.rhead at h ⊢
    rw [e]; exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
  have ecs : L.cscW s2' = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    exact nk _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
  have etm : L.mem s2' (tmA (L := L) s2') = L.mem s (tmA (L := L) s) :=
    nk _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have erh : L.mem s2' (rhA (L := L) s2') = L.mem s (rhA (L := L) s) :=
    nk _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
  have ecur : L.curW s2' = L.curW s := by
    unfold LawfulStore.curW
    exact nk _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD, layout.node.CUR_TIME]) (by simp [layout.node.CUR_THREAD, layout.node.CONSUMED])
  have hsl : ∀ i sl, obj.Tcb.slot (L.curW s) i = ok sl → i.val < 6 →
      Aligned sl ∧ Aligned (core.num.U64.wrapping_add sl 8#u64) := fun i sl h hi =>
    slA _ (P.lay.tslot _ (P.hT _ P.cT) i sl h hi).1
  refine ⟨C, L.curW s,
    { k := w.1
      c := w.2.1
      cur := ecur
      r10 := (P.reg (Locks := Locks) (by simp [layout.reg.X2])).1.1
      cap := (P.reg (Locks := Locks) (by simp [layout.reg.CAP])).1.1
      yld := (P.home (Locks := Locks) (off := 3472#u64) (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField])).1.1
      hsl := tcb_slot_ctable _
      hR0 := (slA _ hsl0).1
      hR8 := (slA _ hsl0).2
      hRc := fun p r m y _ _ _ _ hp hm _ => slA _ (hC p r m y hp hm).1
      hcl := hcl2
      hroot := hroot2
      hRf := hRf
      ib := (P.gate (Locks := Locks) (off := 3512#u64) P.cT (by simp) (by simp) (by simp) (by simp [GateField])).1
      bs := fun bsl h => hsl _ bsl h (by simp [layout.tcb.SLOT_BUFFER])
      rh := by rw [ecs]; exact rdT _ (hd P.cscS) ((P.cscacc (Locks := Locks)).head P.cscwf)
      td := by rw [etm]; exact fun h0 => (P.td (Locks := Locks) h0).1
      rs := by
        rw [erh]; intro h0
        obtain ⟨r1, r2⟩ := P.rs (Locks := Locks) h0
        obtain ⟨hxT, hxS, -⟩ := bxi_rh P.bxi h0
        have e1 : L.mem s2' (scA (L.mem s (rhA (L := L) s))) = L.mem s (scA (L.mem s (rhA (L := L) s))) :=
          (tk _ hxT 3464#u64 (by decide) (by decide) (by decide)).trans (G.m _ r1)
        rw [e1]
        exact ⟨r1.1, rdT _ (hd hxS) r2⟩
      dt := by
        rw [w.1, Al.ksb]
        exact (P.ksw (Locks := Locks) (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])).1
      cd := by
        rw [w.1, Al.ksb]
        exact (P.ksw (Locks := Locks) (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])).1
      af := (P.gate (Locks := Locks) (off := 3520#u64) P.cT (by simp) (by simp) (by simp) (by simp [GateField])).1
      dom := (P.gate (Locks := Locks) (off := 3432#u64) P.cT (by simp) (by simp) (by simp) (by simp [GateField])).1
      sc := (P.gate (Locks := Locks) (off := 3464#u64) P.cT (by simp) (by simp) (by simp) (by simp [GateField])).1
      inq := (P.home (Locks := Locks) (off := 3592#u64) (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField])).1.1 }⟩

-- a64: not ported io_ra_dec

end

end Fl4ProofsA64.P2.PathObl
