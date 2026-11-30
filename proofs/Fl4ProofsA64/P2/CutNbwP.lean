/-
# P2 (AArch64 integration, P2-A64X gen 18): **the NBWait local path at the joint cut** (`nbw_cutOKE`)

The Architect's ruling of 05:59Z, step 2, first slot: `CutOKE Ex` (`P2/E2EPCutVA.lean`) for `nbw_localPathG`, i.e.
`P2/CutNbwA.lean`'s `nbw_avoidW7` / `nbw_avDecA` with the read cut `NvA` replaced by `NvP Ex` (`NvA ∧ ¬ Ex`,
`P2/AvoidPA.lean`), from the same set-generic walks (`nbw_accN`, `nbw_dec_on`), no new walk:

* `nbw_ioNarP`, `nbw_nbwNarP`: P2-NBW's narrowing bundles `IoNar` / `NbwNar` at `NvP Ex` (read) / `NcW` (written);
* `nbw_midCutP`: `nbw_midCut` at `NvP Ex` (same proof, the `P` word lemmas);
* **`nbw_cutOKE`**: `CutOKE Ex` for the path (`ds` from `nbw_avoidW7`, `acc` by `nbw_accN`, `dec` by `nbw_dec_on` at
  `R := NvP Ex`, `prog` by `IsProg.on`, `vqU` from `NbwPremVA`); **`nbw_cutOKP`**: its PTE instance at a rule-9
  layout (`exOKA_pte`: `RegionOKP`, `KsNoEA`).

The words the walks read and are checked off `Ex`: the caller's TCB words (region `.tcb` / slot 6), this core's node,
the capability slots (region `.slot`), the current / release-head SC words (region `.sc`), the timer and release-head
threads' words (region `.tcb`), the notification `n` (region `.ntfn`) and the kernel globals below 256 (`ExOKA.ks`).

Premises: `nbw_cutOK`'s (`VcNone` [J], `VcEnt.ctub` [P] / `VcOut` [J] at the entry, `VcUF` [J]), plus `ExOKA Ex`
[J] (PTE instance: `RegionOKP` [J] and `KsNoEA` [J], an obligation of the epoch contract at `KLayoutP`, step 3). No
[W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.AvoidPA
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx CutOKE)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64} {n : U64} {Ex : U64 → Prop}

/-- **`IoNar` at the joint cut** (`NvP Ex` read, `NcW` written): `nbw_ioNar`'s words, each also off `Ex`. -/
theorem nbw_ioNarP (hVn : VcNone K Vc) (hXe : ExOKA Ex K) (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) :
    IoNar (L := L) K Z (NvP K Vc vcpuOf Ex) (NcW K Vc vcpuOf) s := by
  have B := ioBase P
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  obtain ⟨⟨Qs, Rq, hq⟩, -, ⟨-, -, hX⟩, -, -⟩ := P.bxi
  have oR : ∀ {o : U64}, o.val < 4096 → 1672 ≤ o.val → ¬ RegOffA o.val := fun h1 h2 => by
    unfold RegOffA FpOffA; omega
  exact
  { nd := fun o h1 _ => ⟨rb_nvNodeP hVn hXe B h1, rb_ncNode hVn B h1⟩
    cur := fun off h1 h2 => rb_nvTP hVn hXe B (off := off) P.cT h1 h2 ct0
    curW := fun off h1 h2 _ => rb_ncT hVn B (off := off) P.cT h1 h2 ct0
    slot := fun sl h => nv_slotP hVn hXe P.lay h
    ks := fun o ho h8 => rb_nvKsP B hO hXe ho h8
    csc := fun _ => rb_scCutP hVn hXe B P.cscS
    td := fun h0 => rb_nvP hVn hXe B (off := 3528#u64) ((hX.tm.min _ hq.cur).resolve_left h0) (by simp) (by simp)
      (Or.inr (oR (by simp) (by simp)))
    rs := fun h0 => by
      obtain ⟨hrT, hsc, -⟩ := bxi_rh P.bxi h0
      exact ⟨rb_nvP hVn hXe B (off := 3464#u64) hrT (by simp) (by simp) (Or.inr (oR (by simp) (by simp))),
        fun b _ hb => nvd_rscP hVn hXe (rb_scReg B hsc hb)⟩ }

/-- **`NbwNar` at the joint cut**: the notification's words. -/
theorem nbw_nbwNarP (hVn : VcNone K Vc) (hXe : ExOKA Ex K) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwNar (L := L) (NvP K Vc vcpuOf Ex) (NcW K Vc vcpuOf) n s := by
  obtain ⟨-, nf⟩ := P.nfit
  exact ⟨nv_ntfnWP hVn hXe P.nreg nf (by simp [layout.ntfn.BOUND_TCB]), fun _ =>
    ⟨nv_ntfnWP hVn hXe P.nreg nf (by simp [layout.ntfn.SC]), nv_ntfnWP hVn hXe P.nreg nf (by simp [layout.ntfn.TAIL_STATE]),
      nc_ntfnW hVn P.nreg nf (by simp [layout.ntfn.TAIL_STATE]),
      nv_ntfnWP hVn hXe P.nreg nf (by simp [layout.ntfn.BADGE])⟩⟩

variable {A : Type} {ar : machine.Arch A} {m0 : U64 → U64} {s' : S}

set_option maxHeartbeats 4000000 in
/-- **`NbwMidD` outside the joint cut at an alternative's post-prefix state** (`nbw_midCut` at `NvP`). -/
theorem nbw_midCutP (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hXe : ExOKA Ex K) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {nx : U64} {s1' s2' : S} {a1 : A}
    (hs1 : obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1')
    (hu : sched.update_timestamp st ar s1' a = ok (s2', a1)) :
    ∃ C sl, NbwMidD (L := L) (NvP K Vc vcpuOf Ex) s2' (L.curW s) n C sl := by
  have Pi := P.io
  have B := ioBase Pi
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have oR : ∀ {o : U64}, o.val < 4096 → 1672 ≤ o.val → ¬ RegOffA o.val := fun h1 h2 => by
    unfold RegOffA FpOffA; omega
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  obtain ⟨C1, sl1, M⟩ := io_alt_midR hA Pi Al hs1 hu
  have nC := (Pi.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD])).1
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]; exact G.m _ nC
  obtain ⟨⟨Q, Rq, hq⟩, -, ⟨hO', -, hX⟩, -, hS⟩ := Pi.bxi
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [Al.cpu]; exact Pi.np.ksb Al.ksb
  have hcT' : L.curW s' ∈ T := by rw [hcur]; exact Pi.cT
  have hcC' : L.cpu s' ∈ Cs := by rw [Al.cpu]; exact hq.cur
  have hs1' := hs1
  rw [← hcur] at hs1'
  have w := prefix_writes ar hA Pi.tp hN' hcT' hs1' hu
  have nk : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.CUR_TIME.val →
      o.val ≠ layout.node.CONSUMED.val →
      L.mem s2' (L.nodeAt s2' (L.cpu s2') o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o h1 h2 h3 h4
    rw [w.2.1, nodeAt_of_ksb w.1, pre_node w Pi.tp hN' hcT' h1 h2 h3 h4, G.node]
    exact G.m _ (Pi.nd (Locks := Locks) o h1 h2).1
  have po : ∀ b, OutsideObjs st T Cs s b → IoRS (st := st) K Locks s b → L.mem s2' b = L.mem s b := by
    intro b hb hr
    rw [pre_out w hN' hcC' hcT' Pi.tp (hb.ksb Al.ksb)]
    exact G.m _ hr
  have rdT : ∀ sc, OutsideObjs st T Cs s (headA sc) → IoRS (st := st) K Locks s (headA sc) →
      RdHead (L := L) (NvP K Vc vcpuOf Ex) s sc → RdHead (L := L) (NvP K Vc vcpuOf Ex) s2' sc := by
    intro sc ho hr h
    have e := po _ ho hr
    unfold RdHead LawfulStore.rhead at h ⊢
    rw [e]; exact h
  have hd : ∀ {c : U64}, c ∈ Scs → OutsideObjs st T Cs s (headA c) := fun hc => bxi_headOut Pi.bxi hc
  -- the capability slots: kept by the alternative's prefix, CNode values back to the entry (`slot_back`)
  have hL : Slot8 K := fun q hq' => ⟨Pi.lay.slot8 q hq', Pi.lay.slotf q hq'⟩
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2' b = L.mem s' b := by
    rintro b ⟨q, hq', hbq⟩ ha
    obtain ⟨p1, p2, p3⟩ := prefix_slot Pi hq' hbq
    refine w.2.2 _ ha ?_
    rintro (⟨K', hK', e⟩ | e | e)
    · obtain ⟨k, hk, e2⟩ := regA_eq Pi.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
      have ek : K' = k := UScalar.eq_of_val_eq (by rw [hK', hk]; simp [layout.reg.FAULT_IP])
      exact p1 (by rw [e2, e, hcur, ek])
    · exact p2 (e.trans (G.node _))
    · exact p3 (e.trans (G.node _))
  have sk : ∀ sl ∈ K.slots, obj.Slot.cap st sl s2' = obj.Slot.cap st sl s' := fun sl hsl => cap_agree hL hsl ag
  obtain ⟨C, hroot, hcl, hC⟩ := Pi.walk
  have hsl0 := (Pi.lay.tslot _ (Pi.hT _ Pi.cT) layout.tcb.SLOT_CTABLE _ (tcb_slot_ctable _)
    (by simp [layout.tcb.SLOT_CTABLE])).1
  -- the entry's prefix with the same `FAULT_IP` value, for the found slot
  rw [set_reg_ok'] at hs1
  obtain rfl := ok_inj_ff hs1
  obtain ⟨⟨s2, a2⟩, eu, -⟩ := spec_ex_fd (P0.sched.update_timestamp.p0 st ar
    (L.wr s (regA (L.curW s) layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 4#u64)) a L.total hA)
  obtain ⟨-, G2⟩ := Pi.ag_prefix G eu hu
  have w0 := prefix_writes ar hA Pi.tp Pi.np Pi.cT
    (set_reg_ok' (L := L) s (L.curW s) layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64)) eu
  have keep' := Pi.keep_alt G hcur w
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
  obtain ⟨-, nf⟩ := P.nfit
  refine ⟨C, L.curW s,
    { nd := fun o h1 h2 => by
        rw [w.2.1, nodeAt_of_ksb w.1, G.node]; exact rb_nvNodeP hVn hXe B h1
      cur := M.cur
      cap := rb_nvRegP hVn hXe B Pi.cT ct0 (by simp [layout.reg.CAP])
      yld := rb_nvP hVn hXe B (off := 3472#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      hsl := tcb_slot_ctable _
      hR0 := (nv_slotP hVn hXe Pi.lay hsl0).1
      hR8 := (nv_slotP hVn hXe Pi.lay hsl0).2
      hRc := fun p r m y _ _ _ _ hp hm _ => nv_slotP hVn hXe Pi.lay (hC p r m y hp hm).1
      hcl := fun p r m y p' r' gs' g' hp hm hc => by
        have hs := (hC p r m y hp hm).1
        rw [sk _ hs] at hc
        exact hcl p r m y p' r' gs' g' hp hm (slot_back Pi Al hs hc (Or.inl ⟨_, _, _, _, rfl⟩))
      hroot := fun p r gs g hc => by
        rw [sk _ hsl0] at hc
        exact hroot p r gs g (slot_back Pi Al hsl0 hc (Or.inl ⟨_, _, _, _, rfl⟩))
      hRf := fun y hy => by
        rw [G2.m _ (Pi.reg (Locks := Locks) (by simp [layout.reg.CAP])).1] at hy
        exact nv_slotP hVn hXe Pi.lay (nbw_found_in P w0 (Pi.lookup_alt Al G2 w0 keep' hy))
      rh := fun _ => by
        rw [ecs]
        exact rdT _ (hd Pi.cscS) ((Pi.cscacc (Locks := Locks)).head Pi.cscwf).1
          ((rb_scCutP hVn hXe B Pi.cscS).head Pi.cscwf)
      af := rb_nvP hVn hXe B (off := 3520#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      dom := rb_nvP hVn hXe B (off := 3432#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      sc := rb_nvP hVn hXe B (off := 3464#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      inq := rb_nvP hVn hXe B (off := 3592#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      td := fun h0 => by
        rw [etm] at h0 ⊢
        exact rb_nvP hVn hXe B (off := 3528#u64) ((hX.tm.min _ hq.cur).resolve_left h0) (by simp) (by simp)
          (Or.inr (oR (by simp) (by simp)))
      rs := fun h0 => by
        rw [erh] at h0 ⊢
        obtain ⟨r1, r2⟩ := Pi.rs (Locks := Locks) h0
        obtain ⟨hxT, hxS, ha⟩ := bxi_rh Pi.bxi h0
        obtain ⟨hW, -⟩ := bxi_scin Pi.bxi hxS ha
        have e1 : L.mem s2' (scA (L.mem s (rhA (L := L) s))) = L.mem s (scA (L.mem s (rhA (L := L) s))) := by
          rw [show scA (L.mem s (rhA (L := L) s)) = core.num.U64.wrapping_add (L.mem s (rhA (L := L) s)) 3464#u64
            from rfl]
          have h3464 : (3464#u64 : U64).val = 3464 := by simp
          refine (w.2.2 _ (field_aligned (Pi.tp _ hxT) (by simp) (by simp)) ?_).trans (G.m _ r1)
          rintro (⟨K', hK', e⟩ | e | e)
          · exact tcb_word_ne (Pi.tp _ hxT) (Pi.tp _ hcT') (by simp) (by omega) (fun _ => by omega) e
          · exact tcb_node_ne hN' hxT (Pi.tp _ hxT) (by simp) (by simp [layout.node.CUR_TIME]) e
          · exact tcb_node_ne hN' hxT (Pi.tp _ hxT) (by simp) (by simp [layout.node.CONSUMED]) e
        rw [e1]
        exact ⟨rb_nvP hVn hXe B (off := 3464#u64) hxT (by simp) (by simp) (Or.inr (oR (by simp) (by simp))),
          rdT _ (hd hxS) r2.1 ((rb_scCutP hVn hXe B hxS).head hW)⟩
      dt := by
        rw [w.1, Al.ksb]
        exact rb_nvKsP B hO hXe (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
      cd := by
        rw [w.1, Al.ksb]
        exact rb_nvKsP B hO hXe (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
      bt := nv_ntfnWP hVn hXe P.nreg nf (by simp [layout.ntfn.BOUND_TCB])
      ns := fun _ => nv_ntfnWP hVn hXe P.nreg nf (by simp [layout.ntfn.SC]) }⟩


end

/-! ## The path at the joint cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **`CutOKE Ex` for the NBWait local path** (module docstring). Premises: `nbw_cutOK`'s and `ExOKA Ex` [J]. No
[W]. -/
theorem nbw_cutOKE (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64)
    (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (Pm : NbwPremVA (st := st) K Vc vcpuOf P) (hXe : ExOKA Ex K) :
    CutOKE Ex K Vc vcpuOf (nbw_localPathG ar hA hK hU hLA number n hm hPE hmA huf) where
  ds := (nbw_avoidW7 ar hA hK hU hLA number n hm hPE hmA huf Pm.vn).ds
  acc := fun s a r hE hQ hO h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_nbwait_local st ar s a number n = ok (true, s', a') at h
    change syscall.handle_nbwait_local (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (IoRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (IoWS (st := st) K Locks s))) ar s a number n = ok (true, s', a')
    have e : E2EVA.rsE (VEx K Vc vcpuOf Ex) (IoRS (st := st) K Locks) s =
        fun b => IoRS (st := st) K Locks s b ∧ NvP K Vc vcpuOf Ex b := rsE_nvP _ s
    refine (congrArg (fun R => syscall.handle_nbwait_local (guard st R (wsW K Vc vcpuOf (IoWS (st := st) K Locks s)))
      ar s a number n) e).trans ?_
    exact nbw_accN hA (hPE s hE) (nbw_ioNarP Pm.vn hXe (hPE s hE).io hQ hO) (nbw_nbwNarP Pm.vn hXe (hPE s hE)) h
  dec := by
    intro s a r hE hQ hO h hr s' r' hAlt h'
    have Pn := hPE s hE
    have hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s) := hQ
    have hO' : VcOut Vc (L.ksb s) (L.mem s) := hO
    have B := ioBase Pn.io
    have ct0 : vcpuOf (L.curW s) = 0#u64 := hQ'.ctub
    have hVn := Pm.vn
    change syscall.handle_nbwait_local st ar s a number n = ok r at h
    change syscall.handle_nbwait_local st ar s' a number n = ok r' at h'
    change syscall.handle_nbwait_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a
      number n = ok r'
    rw [nvP_eq]
    have hAlt' : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
    exact nbw_dec_on hA Pn hAlt' h hr h' (R := NvP K Vc vcpuOf Ex) (W := fun _ => True)
      (fun o h1 _ => ⟨rb_nvNodeP hVn hXe B h1, trivial⟩)
      (rb_nvP hVn hXe B (off := 3456#u64) Pn.io.cT (by simp) (by simp) (Or.inl ct0))
      (rb_nvRegP hVn hXe B Pn.io.cT ct0 (by simp [layout.reg.NEXT_IP])) trivial
      (fun nx s1 s2 a1 e1 e2 => nbw_midCutP hA hVn hXe Pn hQ' hO' hAlt' e1 e2)
  prog := IsProg.on (nbw_isProg S number n) _ _ _
  vqU := fun s b v hp hq hb ha => Pm.vqU s b v hp hq.1 hq.2 hb ha

/-- **`nbw_cutOKE` at the PTE words** of a rule-9 layout (`exOKA_pte`). Premises: `nbw_cutOK`'s, `RegionOKP` [J],
`KsNoEA` [J]. -/
theorem nbw_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp)
    (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout) (hA : P0.ArchTotal ar) (hK : RegionOK Kp.toKLayout)
    (hU : E2E.UserOK Kp.toKLayout) (hLA : IoLayA Kp.toKLayout) (number : I64) (n : U64) (hm : E2E.MasksWr st)
    {m0 : U64 → U64} {P : S → Prop}
    (hPE : ∀ s, P s → NbwPre st Kp.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, Kp.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ Kp.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) Kp.toKLayout Locks (L.wr s b v) = IoRS (st := st) Kp.toKLayout Locks s ∧
        IoWS (st := st) Kp.toKLayout Locks (L.wr s b v) = IoWS (st := st) Kp.toKLayout Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (Pm : NbwPremVA (st := st) Kp.toKLayout Kp.vcpus Kp.vcpuOf P) :
    CutOKE (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (nbw_localPathG (m0 := m0) ar hA hK hU hLA number n hm hPE hmA huf) :=
  nbw_cutOKE ar hA hK hU hLA number n hm hPE hmA huf Pm (exOKA_pte hKp hks)

end path

end
end Fl4ProofsA64.P2.AvoidWA
