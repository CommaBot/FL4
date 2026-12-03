/-
# P2 (AArch64 cut-lift): **the NBWait local path at the rule-7/8 cut** (`nbw_avoidW7`, `nbw_avDecA`, `nbw_cutV`)

`AvoidW7` / `AvDecA` (`P2/AvoidW7A.lean`, `P2/AvDecA.lean`) for `nbw_localPathG` (`syscall.handle_nbwait_local`,
P2-A64NB). The run touches the caller (no bound VCPU: `VcEnt.ctub` [P]), this core's node, the kernel globals, the
caller's CSpace slots, the notification `n`, the current SC and the release head / earliest timer thread's gate
words; no other thread's register. So:

* `ioBase`: `IoPre`'s `VmBase` part (the `rb_*` word lemmas of `P2/CutRrA.lean` apply);
* `nbw_ioNar`, `nbw_nbwNar`: P2-NBW's narrowing bundles `IoNar` / `NbwNar` at `NvA` (read) / `NcW` (written);
* **`nbw_avoidW7`**: `nbw_accN` (the set-generic accepted walk) at those bundles, no new walk;
* `nbw_found_in`: the slot the post-prefix lookup finds is a capability slot (`NbwPre.found_lk`'s walk back to the
  entry, ending in `IoPre.fin`); `nbw_midCut`: `NbwMidD` at `NvA` at an alternative's post-prefix state (the entry's
  CNode set `C` of `IoPre.walk`, kept at the alternative as in `io_alt_midR`; the memory-dependent addresses —
  current SC, earliest timer thread, release head — read back to the entry's by `prefix_writes`);
* **`nbw_avDecA`**: `nbw_dec_on` (the set-generic decline walk) at `R := NvA`, `W := ⊤`;
* **`NbwPremVA`**, **`nbw_cutOK`**, **`nbw_cutV`**.

(P2-A64X gen 19) The word bundles and the decline are stated once over a read cut `R` (`RdCutA`, `P2/AvDecA.lean`):
`nv_slotR`, `nbw_ioNarR`, `nbw_nbwNarR`, `nbw_midCutR`, `nbw_decR`; `nbw_ioNar` / `nbw_nbwNar` / `nbw_midCut` (same
statements) are their instances at `R := NvA` (`rdCutA_nvA`), `P2/CutNbwP.lean`'s at the joint cut `NvP Ex`.

Premises: `VcNone` [J], `VcEnt.ctub` [P] and `VcOut` [J] at the entry, `VcUF` [J]; `nbw_localPathG`'s own. `vof` and
`hTT` are not used (no other thread's register is read; no `Ω` word is read). No [W].
-/
import Fl4ProofsA64.P2.CutRrA
import Fl4ProofsA64.P2.AccessNbwLP
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-- A word of a notification's 64 bytes is rule-7/8 free. -/
theorem nc_ntfnW {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} (hVn : VcNone K Vc) {p : U64}
    (hreg : ∀ b, InW p 64 b → region K b = .ntfn p) (hfit : p.val + 64 ≤ 2 ^ 64) {o : U64} (ho : o.val < 64) :
    NcW K Vc vcpuOf (core.num.U64.wrapping_add p o) := by
  have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hr := hreg _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  exact ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64} {n : U64} {R : U64 → Prop}

/-- `IoPre`'s `VmBase` part. -/
theorem ioBase (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s :=
  { bxi := P.bxi, csc := P.csc, hcsc := P.hcsc, run := P.run, lay := P.lay, kb := P.kb, nc := P.nc, hT := P.hT
    hSc := P.hSc, curAff := P.curAff, cscCore := P.cscCore, affSc := P.affSc, tmc := P.tmc }

/-- A capability slot's two cap words are outside the cut. -/
theorem nv_slot (hVn : VcNone K Vc) (hl : VmLayA K) {sl : U64} (h : sl ∈ K.slots) :
    NvA K Vc vcpuOf sl ∧ NvA K Vc vcpuOf (core.num.U64.wrapping_add sl 8#u64) := by
  have hf := hl.slotf sl h
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact ⟨nvd_rslot hVn (hl.slotw sl h sl ⟨le_refl _, by omega⟩),
    nvd_rslot hVn (hl.slotw sl h _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩)⟩

/-- A capability slot's two cap words are in a read cut `R` (`RdCutA`). -/
theorem nv_slotR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (hl : VmLayA K) {sl : U64} (h : sl ∈ K.slots) :
    R sl ∧ R (core.num.U64.wrapping_add sl 8#u64) := by
  have hf := hl.slotf sl h
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  obtain ⟨n0, n8⟩ := nv_slot (vcpuOf := vcpuOf) hVn hl h
  exact ⟨hR.reg _ n0 (by rw [hl.slotw sl h sl ⟨le_refl _, by omega⟩]; intro e; cases e),
    hR.reg _ n8 (by rw [hl.slotw sl h _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩]; intro e; cases e)⟩

/-- **`IoNar` at a read cut `R`** (`RdCutA`; `NcW` written): the caller's words (no bound VCPU), node, slot,
kernel-global, SC and timer / release-head words by region. -/
theorem nbw_ioNarR (hVn : VcNone K Vc) (hR : RdCutA K Vc vcpuOf R) (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) :
    IoNar (L := L) K Z R (NcW K Vc vcpuOf) s := by
  have B := ioBase P
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  obtain ⟨⟨Qs, Rq, hq⟩, -, ⟨-, -, hX⟩, -, -⟩ := P.bxi
  have oR : ∀ {o : U64}, o.val < 4096 → 1672 ≤ o.val → ¬ RegOffA o.val := fun h1 h2 => by
    unfold RegOffA FpOffA; omega
  exact
  { nd := fun o h1 _ => ⟨rb_nvNodeR hR hVn B h1, rb_ncNode hVn B h1⟩
    cur := fun off h1 h2 => rb_nvTR hR hVn B (off := off) P.cT (by omega) h2 ct0
    curW := fun off h1 h2 _ => rb_ncT hVn B (off := off) P.cT (by omega) h2 ct0
    slot := fun sl h => nv_slotR hR hVn P.lay h
    ks := fun o ho h8 => rb_nvKsR hR B hO ho h8
    csc := fun _ => rb_scCutR hR hVn B P.cscS
    td := fun h0 => rb_nvR hR hVn B (off := 3528#u64) ((hX.tm.min _ hq.cur).resolve_left h0) (by simp) (by simp)
      (Or.inr (oR (by simp) (by simp)))
    rs := fun h0 => by
      obtain ⟨hrT, hsc, -⟩ := bxi_rh P.bxi h0
      exact ⟨rb_nvR hR hVn B (off := 3464#u64) hrT (by simp) (by simp) (Or.inr (oR (by simp) (by simp))),
        fun b _ hb => nvd_rscR hR hVn (rb_scReg B hsc hb)⟩ }

/-- **`IoNar` at the cut** (`NvA` read, `NcW` written): the caller's words (no bound VCPU), node, slot, kernel-global,
SC and timer / release-head words by region. -/
theorem nbw_ioNar (hVn : VcNone K Vc) (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) :
    IoNar (L := L) K Z (NvA K Vc vcpuOf) (NcW K Vc vcpuOf) s :=
  nbw_ioNarR hVn rdCutA_nvA P hE hO

/-- **`NbwNar` at a read cut `R`**: the notification's words. -/
theorem nbw_nbwNarR (hVn : VcNone K Vc) (hR : RdCutA K Vc vcpuOf R) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwNar (L := L) R (NcW K Vc vcpuOf) n s := by
  obtain ⟨-, nf⟩ := P.nfit
  exact ⟨nv_ntfnWR hR hVn P.nreg nf (by simp [layout.ntfn.BOUND_TCB]), fun _ =>
    ⟨nv_ntfnWR hR hVn P.nreg nf (by simp [layout.ntfn.SC]), nv_ntfnWR hR hVn P.nreg nf (by simp [layout.ntfn.TAIL_STATE]),
      nc_ntfnW hVn P.nreg nf (by simp [layout.ntfn.TAIL_STATE]), nv_ntfnWR hR hVn P.nreg nf (by simp [layout.ntfn.BADGE])⟩⟩

/-- **`NbwNar` at the cut**: the notification's words. -/
theorem nbw_nbwNar (hVn : VcNone K Vc) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwNar (L := L) (NvA K Vc vcpuOf) (NcW K Vc vcpuOf) n s :=
  nbw_nbwNarR hVn rdCutA_nvA P

/-- **The slot the post-prefix lookup of the caller's `CAP` register finds is a capability slot** (`NbwPre.found_lk`'s
walk back to the entry, then `IoPre.fin`). -/
theorem nbw_found_in (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {s2 : S}
    (w : WritesIn st s s2 (PreW (L := L) s (L.curW s))) {y : cspace.Resolved}
    (el : cspace.lookup_slot st s2 (L.curW s) (L.mem s2 (regA (L.curW s) layout.reg.CAP)) = ok (.Ok y)) :
    y.slot ∈ K.slots := by
  obtain ⟨C, hroot, hcl, hC⟩ := P.io.walk
  have hL : Slot8 K := fun q hq' => ⟨P.io.lay.slot8 q hq', P.io.lay.slotf q hq'⟩
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq', hbq⟩ := hs; exact P.io.slot_keep w hq' hbq hb
  have hts := P.io.lay.tslot _ (P.io.hT _ P.io.cT) _ _ (tcb_slot_ctable _) (by simp [layout.tcb.SLOT_CTABLE])
  obtain ⟨KC, hKC, eKC⟩ := regA_eq P.io.tA (r := layout.reg.CAP) (by simp [layout.reg.CAP])
  have hK1 : KC.val < 4096 := by rw [hKC]; simp [layout.reg.CAP]
  have hK8 : KC.val % 8 = 0 := by rw [hKC]; simp [layout.reg.CAP]
  have ecap : L.mem s2 (regA (L.curW s) layout.reg.CAP) = L.mem s (regA (L.curW s) layout.reg.CAP) := by
    rw [eKC]
    exact w.2.2 _ (field_aligned P.io.tA hK1 hK8) (preW_tcb P.io.tA P.io.np P.io.cT hK1 (by rw [hKC]; simp [layout.reg.CAP]))
  rw [ecap] at el
  exact (P.io.fin y (lookup_slot_back (tcb_slot_ctable _) (cap_agree hL hts.1 ag)
    (fun p r m y hp hm => cap_agree hL (hC p r m y hp hm).1 ag) hcl hroot el)).1

variable {A : Type} {ar : machine.Arch A} {m0 : U64 → U64} {s' : S}

set_option maxHeartbeats 4000000 in
/-- **`NbwMidD` in a read cut `R` at an alternative's post-prefix state** (module docstring; `RdCutA`). -/
theorem nbw_midCutR (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hR : RdCutA K Vc vcpuOf R)
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {nx : U64} {s1' s2' : S} {a1 : A}
    (hs1 : obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1')
    (hu : sched.update_timestamp st ar s1' a = ok (s2', a1)) :
    ∃ C sl, NbwMidD (L := L) R s2' (L.curW s) n C sl := by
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
      RdHead (L := L) R s sc → RdHead (L := L) R s2' sc := by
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
        rw [w.2.1, nodeAt_of_ksb w.1, G.node]; exact rb_nvNodeR hR hVn B h1
      cur := M.cur
      cap := rb_nvRegR hR hVn B Pi.cT ct0 (by simp [layout.reg.CAP])
      yld := rb_nvR hR hVn B (off := 3472#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      hsl := tcb_slot_ctable _
      hR0 := (nv_slotR hR hVn Pi.lay hsl0).1
      hR8 := (nv_slotR hR hVn Pi.lay hsl0).2
      hRc := fun p r m y _ _ _ _ hp hm _ => nv_slotR hR hVn Pi.lay (hC p r m y hp hm).1
      hcl := fun p r m y p' r' gs' g' hp hm hc => by
        have hs := (hC p r m y hp hm).1
        rw [sk _ hs] at hc
        exact hcl p r m y p' r' gs' g' hp hm (slot_back Pi Al hs hc (Or.inl ⟨_, _, _, _, rfl⟩))
      hroot := fun p r gs g hc => by
        rw [sk _ hsl0] at hc
        exact hroot p r gs g (slot_back Pi Al hsl0 hc (Or.inl ⟨_, _, _, _, rfl⟩))
      hRf := fun y hy => by
        rw [G2.m _ (Pi.reg (Locks := Locks) (by simp [layout.reg.CAP])).1] at hy
        exact nv_slotR hR hVn Pi.lay (nbw_found_in P w0 (Pi.lookup_alt Al G2 w0 keep' hy))
      rh := fun _ => by
        rw [ecs]
        exact rdT _ (hd Pi.cscS) ((Pi.cscacc (Locks := Locks)).head Pi.cscwf).1
          ((rb_scCutR hR hVn B Pi.cscS).head Pi.cscwf)
      af := rb_nvR hR hVn B (off := 3520#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      dom := rb_nvR hR hVn B (off := 3432#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      sc := rb_nvR hR hVn B (off := 3464#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      inq := rb_nvR hR hVn B (off := 3592#u64) Pi.cT (by simp) (by simp) (Or.inl ct0)
      td := fun h0 => by
        rw [etm] at h0 ⊢
        exact rb_nvR hR hVn B (off := 3528#u64) ((hX.tm.min _ hq.cur).resolve_left h0) (by simp) (by simp)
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
        exact ⟨rb_nvR hR hVn B (off := 3464#u64) hxT (by simp) (by simp) (Or.inr (oR (by simp) (by simp))),
          rdT _ (hd hxS) r2.1 ((rb_scCutR hR hVn B hxS).head hW)⟩
      dt := by
        rw [w.1, Al.ksb]
        exact rb_nvKsR hR B hO (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
      cd := by
        rw [w.1, Al.ksb]
        exact rb_nvKsR hR B hO (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
      bt := nv_ntfnWR hR hVn P.nreg nf (by simp [layout.ntfn.BOUND_TCB])
      ns := fun _ => nv_ntfnWR hR hVn P.nreg nf (by simp [layout.ntfn.SC]) }⟩

/-- **`NbwMidD` outside the cut at an alternative's post-prefix state** (module docstring). -/
theorem nbw_midCut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {nx : U64} {s1' s2' : S} {a1 : A}
    (hs1 : obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1')
    (hu : sched.update_timestamp st ar s1' a = ok (s2', a1)) :
    ∃ C sl, NbwMidD (L := L) (NvA K Vc vcpuOf) s2' (L.curW s) n C sl :=
  nbw_midCutR hA hVn rdCutA_nvA P hE hO Al hs1 hu

/-- **A declining NBWait run at an alternative, on the guard to a read cut `R`** (`RdCutA`): `nbw_dec_on` at
`W := ⊤` with `nbw_midCutR`. -/
theorem nbw_decR (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hR : RdCutA K Vc vcpuOf R)
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {number : I64} {a : A} {r0 r : Bool × S × A} (h0 : syscall.handle_nbwait_local st ar s a number n = ok r0)
    (hr0 : r0.1 ≠ true) (h : syscall.handle_nbwait_local st ar s' a number n = ok r) :
    syscall.handle_nbwait_local (guard st R (fun _ => True)) ar s' a number n = ok r := by
  have B := ioBase P.io
  exact nbw_dec_on hA P Al h0 hr0 h (R := R) (W := fun _ => True)
    (fun o h1 _ => ⟨rb_nvNodeR hR hVn B h1, trivial⟩)
    (rb_nvR hR hVn B (off := 3456#u64) P.io.cT (by simp) (by simp) (Or.inl hE.ctub))
    (rb_nvRegR hR hVn B P.io.cT hE.ctub (by simp [layout.reg.NEXT_IP])) trivial
    (fun nx s1 s2 a1 e1 e2 => nbw_midCutR hA hVn hR P hE hO Al e1 e2)

end

/-! ## The path at the cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} (ar : machine.Arch A)

/-- **`AvoidW7` for the NBWait local path** (module docstring): `nbw_accN` at `nbw_ioNar` / `nbw_nbwNar`. Premises:
`VcNone` [J], the path's own; at each entry `VcEnt.ctub` [P] and `VcOut` [J]. No [W]. -/
theorem nbw_avoidW7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64)
    (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (hVn : VcNone K Vc) :
    AvoidW7 K Vc vcpuOf (nbw_localPathG ar hA hK hU hLA number n hm hPE hmA huf) where
  acc := fun s a r hE hQ hO h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_nbwait_local st ar s a number n = ok (true, s', a') at h
    change syscall.handle_nbwait_local (guard st (rs7 Vc (rsW K vcpuOf (IoRS (st := st) K Locks s)))
      (wsW K Vc vcpuOf (IoWS (st := st) K Locks s))) ar s a number n = ok (true, s', a')
    rw [E2EVA.rs7_rsW_eq]
    exact nbw_accN hA (hPE s hE) (nbw_ioNar hVn (hPE s hE).io hQ hO) (nbw_nbwNar hVn (hPE s hE)) h
  ds := fun s x hE hQ hx => by
    have B := ioBase (hPE s hE).io
    have hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s) := hQ
    rcases (hx : IoDS (st := st) s x) with rfl | rfl | rfl
    · exact rb_ncReg hVn B (hPE s hE).io.cT hQ'.ctub (by simp [layout.reg.FAULT_IP])
    · exact rb_ncNode hVn B (by simp [layout.node.CUR_TIME])
    · exact rb_ncNode hVn B (by simp [layout.node.CONSUMED])

/-- **`AvDecA` for the NBWait local path** (module docstring): `nbw_dec_on` at `R := NvA`, `W := ⊤`, with
`nbw_midCut`. Premises: `VcNone` [J], the path's own; at each entry `VcEnt.ctub` [P] and `VcOut` [J]. No [W]. -/
theorem nbw_avDecA (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64)
    (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (hVn : VcNone K Vc) :
    AvDecA K Vc vcpuOf (nbw_localPathG ar hA hK hU hLA number n hm hPE hmA huf) := by
  intro s a r hE hQ hO h hr s' r' hAlt h'
  change syscall.handle_nbwait_local st ar s a number n = ok r at h
  change syscall.handle_nbwait_local st ar s' a number n = ok r' at h'
  exact nbw_decR hA hVn rdCutA_nvA (hPE s hE) hQ hO hAlt h hr h'

/-- **The NBWait path's stage-2 premises** (beside `nbw_localPathG`'s own). -/
structure NbwPremVA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Pre : S → Prop) : Prop where
  /-- [J] P2-A64V's `RegionOKV.none`. -/
  vn : VcNone K Vc
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes. -/
  vqU : E2EVA.VcUF st K Vc vcpuOf Pre

/-- **What `cutLiftVA` takes of the NBWait path** (`CutOK`: no [W]). -/
theorem nbw_cutOK (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64)
    (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (Pm : NbwPremVA (st := st) K Vc vcpuOf P) :
    E2EVA.CutOK K Vc vcpuOf (nbw_localPathG ar hA hK hU hLA number n hm hPE hmA huf) where
  av := nbw_avoidW7 ar hA hK hU hLA number n hm hPE hmA huf Pm.vn
  dec := nbw_avDecA ar hA hK hU hLA number n hm hPE hmA huf Pm.vn
  prog := IsProg.on (nbw_isProg S number n) _ _ _
  vqU := fun s b v hp hq hb ha => Pm.vqU s b v hp hq.1 hq.2 hb ha

/-- **The NBWait path fed to `cutLiftVA`**: a local path for every map of `OwnVSpec`'s shape. -/
def nbw_cutV {ow : (U64 → U64) → U64 → Owner U64 U64} (hS : OwnVSpec K Vc vcpuOf ow) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64) (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (Pm : NbwPremVA (st := st) K Vc vcpuOf P) :
    E2E.LocalPath ow (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  E2EVA.LocalPath.cutLiftVA hS hK hU Pm.vn (fun _ hx => ko_vdataA hK Pm.vn hx m0) _
    (nbw_cutOK ar hA hK hU hLA number n hm hPE hmA huf Pm).av (nbw_cutOK ar hA hK hU hLA number n hm hPE hmA huf Pm).dec
    (nbw_cutOK ar hA hK hU hLA number n hm hPE hmA huf Pm).prog
    (nbw_cutOK ar hA hK hU hLA number n hm hPE hmA huf Pm).vqU

end path

end
end Fl4ProofsA64.P2.AvoidWA
