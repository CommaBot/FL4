/-
# P2 (AArch64 cut-lift): **the VM ReplyRecv local path at the rule-7/8 cut** (`rr_avoidW7`, `rr_avDecA`, `rr_cutV`)

`LocalPath.cutLiftVA` (`P2/E2EVCutA.lean`) lifts an `own`-level path to the rule-7/8 map from `AvoidW7` (the accepted
runs at the cut sets) and `AvDecA` (the declines read no cut word). Here both for `rr_localPathG2`
(`syscall.handle_reply_recv_vm_local`, P2-A64S):

* **Does the run read a bound guest's register?** No. The only registers the accepted run touches are the
  caller's (`MSG_INFO`, `NEXT_IP` read, `FAULT_IP` written; the caller has no bound VCPU, `VcEnt.ctub` [P]) and
  the receiver's `FAULT_IP` (read) and `NEXT_IP` (written by `switch_to`); a VM fault's reply copies no message
  register (`faults.handle_fault_reply.guardVm`). The receiver is checked unbound before any of its registers is
  touched: `fastpath_vm::reply_recv_vm_found` declines at `vcpu::bound(s, u) != 0` (`fastpath_vm.rs:133`), the
  `RRChecksG.vcpu` leaf, so with `VcEnt.vof` [J] `vcpuOf u = 0` (`rr_ub`). A declining run reads no register of the
  receiver at all (`RrDR`: gate / home fields at offsets ≥ 3328 only).
* `rb_*`: words of `VmBase`'s layout outside the cut (`NvA` = `¬ VDataA`) or rule-7/8 free (`NcW`): node, TCB (by
  offset, or of an unbound thread), kernel globals (`VcOut`), SC, notification, object words;
* `RrCutV` / `rr_cutOf`: the words `RrAccV` names are `NvA` (read) / `NcW` (written), for the receiver of the checks;
  `rr_vrCut`: `set_vm_root u`'s words are `NvA` (the ASID table and pools by `hTT` [J] and `VcOut`);
  `rrAccV_cutA`: `RrAccV` at the meet;
* **`rr_acc_cut`**: an accepted run is the same run on `guard st (VmRS s ∧ NvA) (VmWS s ∧ NcW)`
  (`rr_vm_accG`'s walk, `hW` replaced by the pairs; `rrSW_cut`: the `STATE` / `BLOCK_OBJ` writes of the unbound
  caller and receiver are `NcW`);
* **`rr_avoidW7`** (`AvoidW7`; `ds`: `RrDS`'s words are the caller's `FAULT_IP` and node words);
* `rr_drCut`, `rrDR_meet`, **`rr_dec_cut`** (`rr_dec_tr` at `R'' := NvA`, `W := ⊤`), **`rr_avDecA`** (`AvDecA`);
* **`RrPremVA`** (premise record: `vn` [J] `VcNone`, `tt` [J] `hTT`, `vqU` [J] `VcUF`), **`rr_cutOK`**
  (`CutOK`: `av`, `dec`, `prog` = `IsProg.on rr_isProg`, `vqU`) and **`rr_cutV`** (the path fed to `cutLiftVA`).

Premises: `VcNone` [J], `hTT` [J] (`vm_avoidW`'s: the layout's TCBs are P1's `T`), `VcEnt` (`vof` [J], `ctub` [P])
and `VcOut` [J] at the entry, `VcUF` [J]; `rr_localPathG2`'s own. No [W].
(P2-A64X gen 20) The decline is stated once over a read cut `R` (`RdCutA`): **`rr_drCutR`**, **`rr_dec_cutR`**;
`rr_drCut` / `rr_dec_cut` are their `NvA` instances (statements unchanged). `P2/CutRrP.lean` takes the joint cut.
-/
import Fl4ProofsA64.P2.RrOnce
import Fl4ProofsA64.P2.SlOnceR1
import Fl4ProofsA64.P2.E2EFamVA
import Fl4ProofsA64.P2.E2EFl4A
import Fl4ProofsA64.P2.AvoidW7AVm
import Fl4ProofsA64.P2.AvoidW7Fire
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-- A word outside the cut (no rule-7 / rule-8 lock word). -/
abbrev NvA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (b : U64) : Prop := ¬ VDataA K Vc vcpuOf b

theorem nvA_of_ncW {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {b : U64} (h : NcW K Vc vcpuOf b) :
    NvA K Vc vcpuOf b :=
  nvd_of (ngR_of_ncW h) (n7_of_ncW h)

/-! ## Words of `VmBase`'s layout outside the cut -/

section base
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {s : S}

theorem rb_fldv (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T) (h2 : off.val < 4096) :
    (fld y off).val - y.val = off.val := by
  unfold fld; rw [tcb_wadd_val (P.tp y hy) h2]; omega

/-- A TCB word from offset 224 (past the seven cap slots) is in the TCB's region. -/
theorem rb_reg (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T) (h1 : 224 ≤ off.val)
    (h2 : off.val < 4096) : region K (fld y off) = .tcb y :=
  P.lay.tcbw y (P.hT y hy) off h1 h2

/-- (224 ruling) A TCB word at offsets 192–223 is a word of slot 6 (`SLOT_HIGH_VSPACE`). -/
theorem rb_hv (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T) (h1 : 192 ≤ off.val)
    (h2 : off.val < 224) : region K (fld y off) = .slot (hvA y) := by
  obtain ⟨hs, -⟩ := P.lay.tslot y (P.hT y hy) layout.tcb.SLOT_HIGH_VSPACE (hvA y) (slot_hv y)
    (by simp [layout.tcb.SLOT_HIGH_VSPACE])
  have e1 : (fld y off).val = y.val + off.val := by unfold fld; exact tcb_wadd_val (P.tp y hy) (by omega)
  have e2 : (hvA y).val = y.val + 192 := by
    rw [hvA_eq, tcb_wadd_val (o := 192#u64) (P.tp y hy) (by simp)]
    simp
  exact P.lay.slotw _ hs _ ⟨by rw [e1, e2]; omega, by rw [e1, e2]; omega⟩

/-- A TCB word outside rule 8's lock offsets, or of a thread with no bound VCPU, is outside the cut. -/
theorem rb_nv (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T)
    (h1 : 224 ≤ off.val) (h2 : off.val < 4096) (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA off.val) :
    NvA K Vc vcpuOf (fld y off) :=
  nvd_of (ngR_of_tcb (rb_reg P hy h1 h2) (by rw [rb_fldv P hy h2]; exact h))
    (n7_of_ne hVn (by rw [rb_reg P hy h1 h2]; intro e; cases e))

/-- A TCB word outside rule 8's offsets, or of a thread with no bound VCPU, is rule-7/8 free. -/
theorem rb_nc (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T)
    (h1 : 224 ≤ off.val) (h2 : off.val < 4096) (h : vcpuOf y = 0#u64 ∨ ¬ GuestOffA off.val) :
    NcW K Vc vcpuOf (fld y off) :=
  ncW_of_tcb hVn (rb_reg P hy h1 h2) (by rw [rb_fldv P hy h2]; exact h)

/-- An unbound thread's word from offset 192 is outside the cut (slot 6's words below 224, TCB words above). -/
theorem rb_nvT (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T)
    (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h0 : vcpuOf y = 0#u64) : NvA K Vc vcpuOf (fld y off) := by
  by_cases h : off.val < 224
  · exact nvd_rslot hVn (rb_hv P hy h1 h)
  · exact rb_nv hVn P hy (by omega) h2 (Or.inl h0)

/-- An unbound thread's word from offset 192 is rule-7/8 free. -/
theorem rb_ncT (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64} (hy : y ∈ T)
    (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h0 : vcpuOf y = 0#u64) : NcW K Vc vcpuOf (fld y off) := by
  by_cases h : off.val < 224
  · have hr := rb_hv P hy h1 h
    exact ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)
  · exact rb_nc hVn P hy (by omega) h2 (Or.inl h0)

theorem rb_nvReg (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y r : U64} (hy : y ∈ T)
    (h0 : vcpuOf y = 0#u64) (hr : r.val < 384) : NvA K Vc vcpuOf (regA y r) := by
  obtain ⟨k, hk, e⟩ := regA_eq (P.tp y hy) hr
  rw [e]; exact rb_nv hVn P (off := k) hy (by omega) (by omega) (Or.inl h0)

theorem rb_ncReg (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y r : U64} (hy : y ∈ T)
    (h0 : vcpuOf y = 0#u64) (hr : r.val < 384) : NcW K Vc vcpuOf (regA y r) := by
  obtain ⟨k, hk, e⟩ := regA_eq (P.tp y hy) hr
  rw [e]; exact rb_nc hVn P (off := k) hy (by omega) (by omega) (Or.inl h0)

theorem rb_nvNode (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {o : U64} (ho : o.val < 4288) :
    NvA K Vc vcpuOf (L.nodeAt s (L.cpu s) o) :=
  nvd_rnode hVn (P.lay.node _ _ (P.inNode o ho))

theorem rb_ncNode (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {o : U64} (ho : o.val < 4288) :
    NcW K Vc vcpuOf (L.nodeAt s (L.cpu s) o) :=
  ncW_rnode hVn (P.lay.node _ _ (P.inNode o ho))

/-- A kernel global below 256 is outside the cut (region `.none`, and `VcOut`). -/
theorem rb_nvKs (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s)) {o : U64}
    (ho : o.val < 256) (h8 : o.val % 8 = 0) : NvA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) := by
  have hf := P.lay.ksf
  rw [P.kb] at hf
  have hv : (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have ha : Aligned (core.num.U64.wrapping_add (L.ksb s) o) := by unfold Aligned; rw [hv]; omega
  exact nvd_of (ngR_none (P.lay.ks _ ha (by rw [hv, P.kb]; omega) (by rw [hv, P.kb]; omega))) (hO.n7 (by omega))

theorem rb_scReg (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c b : U64} (hc : c ∈ Scs)
    (hb : InSC c (Z c) b) : region K b = .sc c :=
  P.lay.scw c (Z c) (P.hSc c hc) b hb

/-- An SC of `Scs`: its words are outside the cut, its ring and `CONSUMED` rule-7/8 free. -/
theorem rb_scCut (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64} (hc : c ∈ Scs) :
    ScAcc (NvA K Vc vcpuOf) (NcW K Vc vcpuOf) c (Z c) := by
  obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc c hc
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  exact ⟨fun b _ hb => nvd_rsc hVn (rb_scReg P hc hb), fun b _ hb => ncW_rsc hVn (rb_scReg P hc hb.inSC),
    ncW_rsc hVn (rb_scReg P hc ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩)⟩

theorem rb_nvScw (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c b : U64} (hc : c ∈ Scs)
    (hb : b ∈ SCW Z c) : NvA K Vc vcpuOf b :=
  nvd_rsc hVn (rb_scReg P hc hb.2)

end base

/-- A word of a notification's 64 bytes is outside the cut. -/
theorem nv_ntfnW {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} (hVn : VcNone K Vc) {p : U64}
    (hreg : ∀ b, InW p 64 b → region K b = .ntfn p) (hfit : p.val + 64 ≤ 2 ^ 64) {o : U64} (ho : o.val < 64) :
    NvA K Vc vcpuOf (core.num.U64.wrapping_add p o) := by
  have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hr := hreg _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  exact nvd_of (ngR_of_ne fun t => by rw [hr]; intro e; cases e) (n7_of_ne hVn (by rw [hr]; intro e; cases e))

/-! ## The same words in a read cut `R` (`RdCutA`, P2-A64X gen 19)

Each `rb_*R` / `nv*R` lemma is its `NvA` counterpart's word placed in `R` by the region (or kernel-global) fact
behind it; at `R := NvA` (`rdCutA_nvA`) it is the counterpart, at `R := NvP Ex` (`P2/AvoidPA.lean`) the joint cut. -/

theorem rdCutA_nvA {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} : RdCutA K Vc vcpuOf (NvA K Vc vcpuOf) :=
  rdCutA_nv

section baseR
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {s : S} {R : U64 → Prop}

theorem rb_nvR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {y off : U64} (hy : y ∈ T) (h1 : 224 ≤ off.val) (h2 : off.val < 4096)
    (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA off.val) : R (fld y off) :=
  hR.reg _ (rb_nv hVn P hy h1 h2 h) (by rw [rb_reg P hy h1 h2]; intro e; cases e)

theorem rb_nvTR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {y off : U64} (hy : y ∈ T) (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h0 : vcpuOf y = 0#u64) :
    R (fld y off) := by
  by_cases h : off.val < 224
  · exact hR.reg _ (rb_nvT hVn P hy h1 h2 h0) (by rw [rb_hv P hy h1 h]; intro e; cases e)
  · exact rb_nvR hR hVn P hy (by omega) h2 (Or.inl h0)

theorem rb_nvRegR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {y r : U64} (hy : y ∈ T) (h0 : vcpuOf y = 0#u64) (hr : r.val < 384) : R (regA y r) := by
  obtain ⟨k, hk, e⟩ := regA_eq (P.tp y hy) hr
  rw [e]; exact rb_nvR hR hVn P (off := k) hy (by omega) (by omega) (Or.inl h0)

theorem rb_nvNodeR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {o : U64} (ho : o.val < 4288) : R (L.nodeAt s (L.cpu s) o) :=
  hR.reg _ (rb_nvNode hVn P ho) (by rw [P.lay.node _ _ (P.inNode o ho)]; intro e; cases e)

theorem rb_nvKsR (hR : RdCutA K Vc vcpuOf R) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hO : VcOut Vc (L.ksb s) (L.mem s)) {o : U64} (ho : o.val < 256) (h8 : o.val % 8 = 0) :
    R (core.num.U64.wrapping_add (L.ksb s) o) := by
  rw [← P.kb]; exact hR.ks o (by omega) (by rw [P.kb]; exact rb_nvKs P hO ho h8)

theorem rb_scCutR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {c : U64} (hc : c ∈ Scs) : ScAcc R (NcW K Vc vcpuOf) c (Z c) :=
  have Sa := rb_scCut hVn P hc
  ⟨fun b ha hb => hR.reg _ (Sa.rd b ha hb) (by rw [rb_scReg P hc hb]; intro e; cases e), Sa.wr, Sa.cons⟩

end baseR

section wordsR
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {R : U64 → Prop}

theorem nvd_rscR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) {b p : U64} (hr : region K b = .sc p) : R b :=
  hR.reg _ (nvd_rsc hVn hr) (by rw [hr]; intro e; cases e)

theorem nv_ntfnWR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) {p : U64}
    (hreg : ∀ b, InW p 64 b → region K b = .ntfn p) (hfit : p.val + 64 ≤ 2 ^ 64) {o : U64} (ho : o.val < 64) :
    R (core.num.U64.wrapping_add p o) := by
  have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hr := hreg _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  exact hR.reg _ (nv_ntfnW hVn hreg hfit ho) (by rw [hr]; intro e; cases e)

end wordsR

/-! ## The accepted run's words at the cut -/

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The cut facts of `RrAccV`'s words** (`RrAccV` at `NvA` / `NcW`, without `set_vm_root`'s words, `rr_vrCut`). -/
structure RrCutV (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Z : U64 → Nat) (X0 : S)
    (t rptr ep u usc : U64) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
    NvA K Vc vcpuOf (L.nodeAt X0 (L.cpu X0) o) ∧ NcW K Vc vcpuOf (L.nodeAt X0 (L.cpu X0) o)
  dt : NvA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb X0) layout.ks.DOMAIN_TIME)
  cd : NvA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb X0) layout.ks.CUR_DOMAIN)
  tSt : NvA K Vc vcpuOf (stA t)
  tSc : NvA K Vc vcpuOf (scA t)
  tMx : NvA K Vc vcpuOf (maxA (L.mem X0 (scA t)))
  tIq : NvA K Vc vcpuOf (inqA t)
  tMi : NvA K Vc vcpuOf (regA t layout.reg.MSG_INFO)
  tBn : NvA K Vc vcpuOf (core.num.U64.wrapping_add t 3368#u64)
  tPr : NvA K Vc vcpuOf (prioA t)
  ntf : ∀ n, obj.Tcb.bound_ntfn st t X0 = ok n → (n != 0#u64) = true →
    NvA K Vc vcpuOf (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧
      NvA K Vc vcpuOf (core.num.U64.wrapping_add n layout.ntfn.SC)
  wRp : NcW K Vc vcpuOf (replyA t)
  wEn : NcW K Vc vcpuOf (nextA .Ep t)
  wEp : NcW K Vc vcpuOf (prevA .Ep t)
  rRt : NvA K Vc vcpuOf (rTcbA rptr)
  rNx : NvA K Vc vcpuOf (rNextA rptr)
  rPv : NvA K Vc vcpuOf (rPrevA rptr)
  wNx : NcW K Vc vcpuOf (rNextA rptr)
  wPv : NcW K Vc vcpuOf (rPrevA rptr)
  wRt : NcW K Vc vcpuOf (rTcbA rptr)
  uSt : NvA K Vc vcpuOf (stA u)
  uFt : NvA K Vc vcpuOf (core.num.U64.wrapping_add u 3376#u64) ∧ NcW K Vc vcpuOf (core.num.U64.wrapping_add u 3376#u64)
  uSc : NvA K Vc vcpuOf (scA u)
  uPr : NvA K Vc vcpuOf (prioA u)
  uAf : NvA K Vc vcpuOf (affA u)
  uDo : NvA K Vc vcpuOf (core.num.U64.wrapping_add u 3432#u64)
  uIq : NvA K Vc vcpuOf (inqA u)
  uMx : NvA K Vc vcpuOf (maxA usc)
  uNi : NcW K Vc vcpuOf (regA u layout.reg.NEXT_IP)
  uYt : NvA K Vc vcpuOf (yieldA u)
  uFi : NvA K Vc vcpuOf (regA u layout.reg.FAULT_IP)
  uVc : NvA K Vc vcpuOf (core.num.U64.wrapping_add u 3664#u64)
  eTS : NvA K Vc vcpuOf (epTSA ep)
  wEh : NcW K Vc vcpuOf (epHeadA ep)
  wEt : NcW K Vc vcpuOf (epTSA ep)
  spo : NvA K Vc vcpuOf (sporA usc)
  cor : NvA K Vc vcpuOf (core.num.U64.wrapping_add usc layout.sc.CORE)
  ccs : NvA K Vc vcpuOf (L.nodeAt X0 (L.mem X0 (core.num.U64.wrapping_add usc layout.sc.CORE)) layout.node.CUR_SC)
  uHd : RdHead (L := L) (NvA K Vc vcpuOf) X0 usc
  uscA : ScAcc (NvA K Vc vcpuOf) (NcW K Vc vcpuOf) usc (Z usc)
  csc : ScAcc (NvA K Vc vcpuOf) (NcW K Vc vcpuOf) (L.cscW X0) (Z (L.cscW X0))
  tm : L.mem X0 (tmA (L := L) X0) ≠ 0#u64 →
    NvA K Vc vcpuOf (core.num.U64.wrapping_add (L.mem X0 (tmA (L := L) X0)) 3528#u64)
  rh : L.mem X0 (rhA (L := L) X0) ≠ 0#u64 → NvA K Vc vcpuOf (scA (L.mem X0 (rhA (L := L) X0))) ∧
    (∀ b, Aligned b → InSC (L.mem X0 (scA (L.mem X0 (rhA (L := L) X0))))
      (Z (L.mem X0 (scA (L.mem X0 (rhA (L := L) X0))))) b → NvA K Vc vcpuOf b) ∧
    RdHead (L := L) (NvA K Vc vcpuOf) X0 (L.mem X0 (scA (L.mem X0 (rhA (L := L) X0))))

/-- **`RrAccV` at the meet with the cut** (`RrCutV`; `set_vm_root`'s words given at the meet, `vmRootR_cut`). -/
theorem rrAccV_cutA {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {Z : U64 → Nat} {R W : U64 → Prop}
    {X0 : S} {t rptr ep u usc : U64}
    (K1 : RrAccV (L := L) Z R W X0 t rptr ep u usc) (K2 : RrCutV (L := L) K Vc vcpuOf Z X0 t rptr ep u usc)
    (hvr : VmRootR (L := L) (fun q => R q ∧ NvA K Vc vcpuOf q) X0 u) :
    RrAccV (L := L) Z (fun q => R q ∧ NvA K Vc vcpuOf q) (fun q => W q ∧ NcW K Vc vcpuOf q) X0 t rptr ep u usc where
  nd o h1 h2 := ⟨⟨(K1.nd o h1 h2).1, (K2.nd o h1 h2).1⟩, ⟨(K1.nd o h1 h2).2, (K2.nd o h1 h2).2⟩⟩
  dt := ⟨K1.dt, K2.dt⟩
  cd := ⟨K1.cd, K2.cd⟩
  tSt := ⟨K1.tSt, K2.tSt⟩
  tSc := ⟨K1.tSc, K2.tSc⟩
  tMx := ⟨K1.tMx, K2.tMx⟩
  tIq := ⟨K1.tIq, K2.tIq⟩
  tMi := ⟨K1.tMi, K2.tMi⟩
  tBn := ⟨K1.tBn, K2.tBn⟩
  tPr := ⟨K1.tPr, K2.tPr⟩
  ntf n h1 h2 := ⟨⟨(K1.ntf n h1 h2).1, (K2.ntf n h1 h2).1⟩, ⟨(K1.ntf n h1 h2).2, (K2.ntf n h1 h2).2⟩⟩
  wRp := ⟨K1.wRp, K2.wRp⟩
  wEn := ⟨K1.wEn, K2.wEn⟩
  wEp := ⟨K1.wEp, K2.wEp⟩
  rRt := ⟨K1.rRt, K2.rRt⟩
  rNx := ⟨K1.rNx, K2.rNx⟩
  rPv := ⟨K1.rPv, K2.rPv⟩
  wNx := ⟨K1.wNx, K2.wNx⟩
  wPv := ⟨K1.wPv, K2.wPv⟩
  wRt := ⟨K1.wRt, K2.wRt⟩
  uSt := ⟨K1.uSt, K2.uSt⟩
  uFt := ⟨⟨K1.uFt.1, K2.uFt.1⟩, ⟨K1.uFt.2, K2.uFt.2⟩⟩
  uSc := ⟨K1.uSc, K2.uSc⟩
  uPr := ⟨K1.uPr, K2.uPr⟩
  uAf := ⟨K1.uAf, K2.uAf⟩
  uDo := ⟨K1.uDo, K2.uDo⟩
  uIq := ⟨K1.uIq, K2.uIq⟩
  uMx := ⟨K1.uMx, K2.uMx⟩
  uNi := ⟨K1.uNi, K2.uNi⟩
  uYt := ⟨K1.uYt, K2.uYt⟩
  uFi := ⟨K1.uFi, K2.uFi⟩
  uVr := hvr
  uVc := ⟨K1.uVc, K2.uVc⟩
  eTS := ⟨K1.eTS, K2.eTS⟩
  wEh := ⟨K1.wEh, K2.wEh⟩
  wEt := ⟨K1.wEt, K2.wEt⟩
  spo := ⟨K1.spo, K2.spo⟩
  cor := ⟨K1.cor, K2.cor⟩
  ccs := ⟨K1.ccs, K2.ccs⟩
  uHd := RdHead.meet K1.uHd K2.uHd
  uscA := ScAcc.meet K1.uscA K2.uscA
  csc := ScAcc.meet K1.csc K2.csc
  tm h := ⟨K1.tm h, K2.tm h⟩
  rh h := ⟨⟨(K1.rh h).1, (K2.rh h).1⟩, fun b ha hb => ⟨(K1.rh h).2.1 b ha hb, (K2.rh h).2.1 b ha hb⟩,
    RdHead.meet (K1.rh h).2.2 (K2.rh h).2.2⟩

variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **The receiver of an accepted VM ReplyRecv has no bound VCPU** (the `RRChecksG.vcpu` decline, `VcEnt.vof`). -/
theorem rr_ub {rptr ep : U64} (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) {a2 : A} {v n u usc : U64}
    (Pl : RRPl (L := L) T Cs Ω Sg Rp Scs Nt Z (rrX (L := L) s v n) (L.curW s) rptr ep u usc)
    (C : RRChecksG st ar fl4_abi.consts.fault.VMFault (rrX (L := L) s v n) a2 (L.curW s) rptr ep u usc) :
    vcpuOf u = 0#u64 := by
  have P := Q.base
  obtain ⟨i, hi, hi0⟩ := C.vcpu
  rw [eq_of_spec_fd (vcpu.bound.spec _ u)] at hi
  have e0 : L.mem (rrX (L := L) s v n) (core.num.U64.wrapping_add u 3664#u64) = 0#u64 := by
    rw [ok_inj_ff hi]; exact UScalar.eq_of_val_eq (by simpa using hi0)
  have e1 := rrX_tcb P.np P.tp P.cT v n Pl.hu (Kx := 3664#u64) (by simp) (by simp) (fun h => absurd h Pl.hut)
  rw [← hE.vof u (P.hT u Pl.hu)]
  show L.mem s (core.num.U64.wrapping_add u 3664#u64) = 0#u64
  rw [← e1]
  exact e0

set_option maxHeartbeats 4000000 in
/-- **`RrCutV` at the dispatch state** for the receiver of the checks (unbound, `hu0`). -/
theorem rr_cutOf (hVn : VcNone K Vc) {rptr ep : U64} (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) {a2 : A} {v n u usc : U64}
    (Pl : RRPl (L := L) T Cs Ω Sg Rp Scs Nt Z (rrX (L := L) s v n) (L.curW s) rptr ep u usc)
    (C : RRChecksG st ar fl4_abi.consts.fault.VMFault (rrX (L := L) s v n) a2 (L.curW s) rptr ep u usc)
    (hu0 : vcpuOf u = 0#u64) :
    RrCutV (L := L) K Vc vcpuOf Z (rrX (L := L) s v n) (L.curW s) rptr ep u usc := by
  have P := Q.base
  have hN := P.np
  have hT := P.tp
  have hcT := P.cT
  have hc := P.tA
  obtain ⟨⟨Qs, Rq, hq⟩, -, ⟨hO', -, hX⟩, -, -⟩ := P.bxi
  have hcC : L.cpu s ∈ Cs := hq.cur
  have hu := Pl.hu
  have hut : u ≠ L.curW s := Pl.hut
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  obtain ⟨haff, -⟩ := rr_u_home P Pl C
  have escu : L.mem (rrX (L := L) s v n) (scA u) = L.mem s (scA u) :=
    rrX_tcb hN hT hcT v n hu (Kx := 3464#u64) (by simp) (by simp) (fun h => absurd h hut)
  have husc : L.mem s (scA u) = usc := by rw [← escu]; exact Pl.husc
  have hcore : L.mem s (scCoreA usc) = L.cpu s := by
    rw [← husc, P.affSc u hu (by rw [husc]; exact Pl.hsc0), haff]
  obtain ⟨b0, hsch0, hb0⟩ := C.sch
  subst hb0
  have hsp := sched.is_schedulable.spec' (L := L) (rrX (L := L) s v n) (L.curW s)
  rw [hsch0, WP.spec_ok] at hsp
  obtain ⟨-, hts0, -, -⟩ := hsp rfl
  have esct : L.mem (rrX (L := L) s v n) (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    rrX_tcb hN hT hcT v n hcT (Kx := 3464#u64) (by simp) (by simp) (fun _ => by simp)
  have ecsc : L.cscW s = L.mem s (scA (L.curW s)) := P.hcsc (by rw [← esct]; exact hts0)
  have rp := Pl.hO.rp rptr Pl.hrR
  have hrK := Q.hRp rptr Pl.hrR
  have rpo : ∀ b, InW rptr 32 b → NvA K Vc vcpuOf b ∧ NcW K Vc vcpuOf b := fun b hb =>
    ⟨nvd_robj hVn (P.lay.rpw rptr hrK b hb), ncW_robj hVn (P.lay.rpw rptr hrK b hb)⟩
  have epo : ∀ b, InW ep 16 b → NvA K Vc vcpuOf b ∧ NcW K Vc vcpuOf b := fun b hb =>
    ⟨nvd_robj hVn (P.lay.epw ep Q.hEp b hb), ncW_robj hVn (P.lay.epw ep Q.hEp b hb)⟩
  have oR : ∀ {o : U64}, o.val < 4096 → 1672 ≤ o.val → ¬ RegOffA o.val := fun h1 h2 => by
    unfold RegOffA FpOffA; omega
  have oG : ∀ {o : U64}, o.val < 4096 → 3336 ≤ o.val → ¬ GuestOffA o.val := fun h1 h2 => by
    unfold GuestOffA RegOffA FpOffA; omega
  have etm : L.mem (rrX (L := L) s v n) (tmA (L := L) (rrX (L := L) s v n)) = L.mem s (tmA (L := L) s) :=
    rrX_tm hN hc hcT v n
  have erh : L.mem (rrX (L := L) s v n) (rhA (L := L) (rrX (L := L) s v n)) = L.mem s (rhA (L := L) s) :=
    rrX_rh hN hc hcT v n
  refine
  { nd := fun o ho h8 => by rw [rrX_nodeAt]; exact ⟨rb_nvNode hVn P ho, rb_ncNode hVn P ho⟩
    dt := by rw [rrX_ksb]; exact rb_nvKs P hO (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
    cd := by rw [rrX_ksb]; exact rb_nvKs P hO (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
    tSt := by rw [stA_eq]; exact rb_nv hVn P (off := 3328#u64) hcT (by simp) (by simp) (Or.inl ct0)
    tSc := rb_nv hVn P (off := 3464#u64) hcT (by simp) (by simp) (Or.inl ct0)
    tMx := by
      rw [esct, ← ecsc]
      exact rb_nvScw hVn P P.cscS (sc_word_in hO' P.cscS (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
        (by simp [layout.sc.REFILL_MAX]))
    tIq := rb_nv hVn P (off := 3592#u64) hcT (by simp) (by simp) (Or.inl ct0)
    tMi := rb_nvReg hVn P hcT ct0 (by simp [layout.reg.MSG_INFO])
    tBn := rb_nv hVn P (off := 3368#u64) hcT (by simp) (by simp) (Or.inl ct0)
    tPr := rb_nv hVn P (off := 3448#u64) hcT (by simp) (by simp) (Or.inl ct0)
    ntf := ?_
    wRp := rb_nc hVn P (off := 3360#u64) hcT (by simp) (by simp) (Or.inl ct0)
    wEn := rb_nc hVn P (off := 3496#u64) hcT (by simp) (by simp) (Or.inl ct0)
    wEp := rb_nc hVn P (off := 3504#u64) hcT (by simp) (by simp) (Or.inl ct0)
    rRt := by
      have h := rTcbA_val0 rptr; have := rp.1; have := rp.2
      exact (rpo (rTcbA rptr) ⟨by omega, by omega⟩).1
    rNx := by
      have h := rNextA_val rp; have := rp.1; have := rp.2
      exact (rpo (rNextA rptr) ⟨by omega, by omega⟩).1
    rPv := by
      have h := rPrevA_val rp; have := rp.1; have := rp.2
      exact (rpo (rPrevA rptr) ⟨by omega, by omega⟩).1
    wNx := by
      have h := rNextA_val rp; have := rp.1; have := rp.2
      exact (rpo (rNextA rptr) ⟨by omega, by omega⟩).2
    wPv := by
      have h := rPrevA_val rp; have := rp.1; have := rp.2
      exact (rpo (rPrevA rptr) ⟨by omega, by omega⟩).2
    wRt := by
      have h := rTcbA_val0 rptr; have := rp.1; have := rp.2
      exact (rpo (rTcbA rptr) ⟨by omega, by omega⟩).2
    uSt := by rw [stA_eq]; exact rb_nv hVn P (off := 3328#u64) hu (by simp) (by simp) (Or.inl hu0)
    uFt := ⟨rb_nv hVn P (off := 3376#u64) hu (by simp) (by simp) (Or.inl hu0),
      rb_nc hVn P (off := 3376#u64) hu (by simp) (by simp) (Or.inl hu0)⟩
    uSc := rb_nv hVn P (off := 3464#u64) hu (by simp) (by simp) (Or.inl hu0)
    uPr := rb_nv hVn P (off := 3448#u64) hu (by simp) (by simp) (Or.inl hu0)
    uAf := rb_nv hVn P (off := 3520#u64) hu (by simp) (by simp) (Or.inl hu0)
    uDo := rb_nv hVn P (off := 3432#u64) hu (by simp) (by simp) (Or.inl hu0)
    uIq := rb_nv hVn P (off := 3592#u64) hu (by simp) (by simp) (Or.inl hu0)
    uMx := rb_nvScw hVn P Pl.hcS (sc_word_in hO' Pl.hcS (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
      (by simp [layout.sc.REFILL_MAX]))
    uNi := rb_ncReg hVn P hu hu0 (by simp [layout.reg.NEXT_IP])
    uYt := rb_nv hVn P (off := 3472#u64) hu (by simp) (by simp) (Or.inl hu0)
    uFi := rb_nvReg hVn P hu hu0 (by simp [layout.reg.FAULT_IP])
    uVc := rb_nv hVn P (off := 3664#u64) hu (by simp) (by simp) (Or.inl hu0)
    eTS := by
      have h := Fl4ProofsA64.P1.epTSA_val Pl.hE; have := Pl.hE.fits; have := Pl.hE.align
      exact (epo (epTSA ep) ⟨by omega, by omega⟩).1
    wEh := by
      have h := epHeadA_val (ep := ep); have := Pl.hE.fits; have := Pl.hE.align
      exact (epo (epHeadA ep) ⟨by omega, by omega⟩).2
    wEt := by
      have h := Fl4ProofsA64.P1.epTSA_val Pl.hE; have := Pl.hE.fits; have := Pl.hE.align
      exact (epo (epTSA ep) ⟨by omega, by omega⟩).2
    spo := rb_nvScw hVn P Pl.hcS (sc_word_in hO' Pl.hcS (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
      (by simp [layout.sc.SPORADIC]))
    cor := rb_nvScw hVn P Pl.hcS (sc_word_in hO' Pl.hcS (o := layout.sc.CORE) (by simp [layout.sc.CORE])
      (by simp [layout.sc.CORE]))
    ccs := ?_
    uHd := (rb_scCut hVn P Pl.hcS).head Pl.hWF
    uscA := rb_scCut hVn P Pl.hcS
    csc := by rw [rrX_csc hN hc hcT v n]; exact rb_scCut hVn P P.cscS
    tm := fun h0 => by
      rw [etm] at h0 ⊢
      exact rb_nv hVn P (off := 3528#u64) ((hX.tm.min _ hq.cur).resolve_left h0) (by simp) (by simp)
        (Or.inr (oR (by simp) (by simp)))
    rh := fun h0 => by
      rw [erh] at h0 ⊢
      obtain ⟨hrT, hsc, ha⟩ := bxi_rh P.bxi h0
      obtain ⟨hW, -⟩ := bxi_scin P.bxi hsc ha
      have e1 : L.mem (rrX (L := L) s v n) (scA (L.mem s (rhA (L := L) s))) =
          L.mem s (scA (L.mem s (rhA (L := L) s))) :=
        rrX_tcb hN hT hcT v n hrT (Kx := 3464#u64) (by simp) (by simp) (fun _ => by simp)
      rw [e1]
      exact ⟨rb_nv hVn P (off := 3464#u64) hrT (by simp) (by simp) (Or.inr (oR (by simp) (by simp))),
        fun b _ hb => nvd_rsc hVn (rb_scReg P hsc hb),
        rdHead_rrX hN hc hcT hcC v n (bxi_headOut P.bxi hsc) ((rb_scCut hVn P hsc).head hW)⟩ }
  · -- the bound notification
    intro nn hnn hne
    have hv := obj.Tcb.bound_ntfn.val (L := L) (rrX (L := L) s v n) (L.curW s)
    rw [hnn, WP.spec_ok] at hv
    subst hv
    have h0 : L.mem (rrX (L := L) s v n) (boundA (L.curW s)) ≠ 0#u64 := bne_iff_ne.mp hne
    obtain ⟨hNn, -⟩ := Pl.hNt h0
    obtain ⟨-, -, hfit, hreg⟩ := Q.hNt _ hNn
    exact ⟨nv_ntfnW hVn hreg hfit (by simp [layout.ntfn.TAIL_STATE]), nv_ntfnW hVn hreg hfit (by simp [layout.ntfn.SC])⟩
  · -- the current SC word of `usc`'s core: this node's
    have hw := sc_word_in hO' Pl.hcS (o := layout.sc.CORE) (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])
    have eo : OutsideObjs st T Cs s (scCoreA usc) :=
      (Pl.hΩ _ (Pl.hSg.sub _ (Pl.scSg _ hw.1 hw.2))).ksb (rrX_ksb s v n).symm
    have e1 : L.mem (rrX (L := L) s v n) (core.num.U64.wrapping_add usc layout.sc.CORE) =
        L.cpu (rrX (L := L) s v n) := by
      rw [rrX_cpu]; exact (rrX_out hN hc hcT hcC v n eo).trans hcore
    rw [e1, rrX_nodeAt]
    exact rb_nvNode hVn P (by simp [layout.node.CUR_SC])

/-- **`set_vm_root u`'s words at the dispatch state are outside the cut**, for an unbound thread `u` of `T` (the
ASID table and pool words: `Ω` words, outside every TCB by `hTT` [J], no VCPU word by `VcOut`). -/
theorem rr_vrCut (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) {rptr ep : U64}
    (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {v n u : U64} (hu : u ∈ T) (hu0 : vcpuOf u = 0#u64) (hAs : AsidOff (L := L) Ω Sg (rrX (L := L) s v n)) :
    ∀ b, VmRdW (L := L) (rrX (L := L) s v n) u b → NvA K Vc vcpuOf b := by
  have P := Q.base
  obtain ⟨⟨Qs, Rq, hq⟩, -, -, -, -⟩ := P.bxi
  have hN := P.np
  have hc := P.tA
  have hcT := P.cT
  have hcC : L.cpu s ∈ Cs := hq.cur
  have hdA := P.tp u hu
  have hdh := P.hT u hu
  have tw : ∀ o : U64, 224 ≤ o.val → o.val < 4096 → NvA K Vc vcpuOf (fld u o) := fun o h1 h2 =>
    rb_nv hVn P hu h1 h2 (Or.inl hu0)
  have hv8 : core.num.U64.wrapping_add (hvA u) 8#u64 = fld u 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
  obtain ⟨hs, -⟩ := P.lay.tslot u hdh layout.tcb.SLOT_VTABLE (vtA u) (slot_vt u) (by simp [layout.tcb.SLOT_VTABLE])
  have hf := P.lay.slotf _ hs
  have hv : (core.num.U64.wrapping_add (vtA u) 8#u64).val = (vtA u).val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have kX := rrX_ksb (L := L) s v n
  rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
  · exact tw 3664#u64 (by simp) (by simp)
  · exact nvd_rslot hVn (P.lay.slotw _ hs _ ⟨le_refl _, by omega⟩)
  · exact nvd_rslot hVn (P.lay.slotw _ hs _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩)
  · rw [hvA_eq]; exact nvd_rslot hVn (rb_hv P hu (off := 192#u64) (by simp) (by simp))
  · rw [hv8]; exact nvd_rslot hVn (rb_hv P hu (off := 200#u64) (by simp) (by simp))
  · unfold krA; rw [kX]
    exact rb_nvKs P hO (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
  · rw [stA_eq]; exact tw 3328#u64 (by simp) (by simp)
  · exact tw 3672#u64 (by simp) (by simp)
  · have h1 := (hAs hi hhi).1
    rw [kX] at h1 ⊢
    exact nvd_of (ngR_out hTT (hq.omega _ h1)) (hO.n7at hhi)
  · have hΩ1 := (hAs hi hhi).1
    have h1 := ((hAs hi hhi).2.2 hne0 lo hlo).1
    rw [kX] at hΩ1 hne0 h1 ⊢
    have e : L.mem (rrX (L := L) s v n) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) :=
      rrX_out hN hc hcT hcC v n (hq.omega _ hΩ1)
    rw [e] at hne0 h1 ⊢
    exact nvd_of (ngR_out hTT (hq.omega _ h1)) (hO.n7pool hhi hne0 hlo)

/-- **The `STATE` / `BLOCK_OBJ` writes on the cut store** (`rr_vm_acc`'s, for an unbound homed receiver). -/
theorem rrSW_cut (hVn : VcNone K Vc) {rptr ep : U64} (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) {u : U64} (hu : u ∈ T) (haff : L.mem s (affA u) = L.cpu s)
    (hu0 : vcpuOf u = 0#u64) :
    RrSW (L := L) (PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) (L.curW s) ep u := by
  have P := Q.base
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have hst : VmWS (st := st) K Locks s (stA (L.curW s)) ∧ NcW K Vc vcpuOf (stA (L.curW s)) :=
    ⟨(P.stw (Locks := Locks)).2, by
      rw [stA_eq]; exact rb_nc hVn P (off := 3328#u64) P.cT (by simp) (by simp) (Or.inl ct0)⟩
  have hbo : VmWS (st := st) K Locks s (fld (L.curW s) 3336#u64) ∧ NcW K Vc vcpuOf (fld (L.curW s) 3336#u64) :=
    ⟨(P.home (Locks := Locks) (off := 3336#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField])).2, rb_nc hVn P (off := 3336#u64) P.cT (by simp) (by simp) (Or.inl ct0)⟩
  have e : core.num.U64.wrapping_add u layout.tcb.STATE = core.num.U64.wrapping_add u 3328#u64 := stA_eq u
  have hsu : VmWS (st := st) K Locks s (core.num.U64.wrapping_add u layout.tcb.STATE) ∧
      NcW K Vc vcpuOf (core.num.U64.wrapping_add u layout.tcb.STATE) := by
    rw [e]
    exact ⟨(P.homeOf (Locks := Locks) (off := 3328#u64) hu haff (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField])).2, rb_nc hVn P (off := 3328#u64) hu (by simp) (by simp) (Or.inl hu0)⟩
  exact ⟨SWr.of_W (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) hst,
    SWr.of_W (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) hst,
    fun _ _ => gst_write hst, fun _ => gst_write hbo,
    SWr.of_W (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) hsu,
    SWr.of_W (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) hsu,
    SWr.of_W (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) hsu⟩

set_option maxHeartbeats 4000000 in
/-- **The accepted VM ReplyRecv local path on the cut store** (`rr_vm_accG`'s walk on
`guard st (VmRS s ∧ NvA) (VmWS s ∧ NcW)`; module docstring). -/
theorem rr_acc_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T)
    {s' : S} {a a' : A} {rptr ep : U64}
    (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hTab : TabRd (L := L) (VmRS (st := st) K Locks s) s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (h : syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok (true, s', a')) :
    syscall.handle_reply_recv_vm_local (PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) ar s a (rptr, ep) = ok (true, s', a') := by
  have P := Q.base
  have hN := P.np
  have hcT := P.cT
  have hc := P.tA
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have hcC : L.cpu s ∈ Cs := by obtain ⟨⟨Qs, Rq, hq⟩, -, -, -, -⟩ := P.bxi; exact hq.cur
  have hnode : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      (VmRS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) ∧ NvA K Vc vcpuOf (L.nodeAt s (L.cpu s) o)) ∧
      (VmWS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) ∧ NcW K Vc vcpuOf (L.nodeAt s (L.cpu s) o)) :=
    fun o ho h8 => ⟨⟨(P.nd o ho h8).1, rb_nvNode hVn P ho⟩, ⟨(P.nd o ho h8).2, rb_ncNode hVn P ho⟩⟩
  have hpre : ∀ v s1 s2 a1, obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v = ok s1 →
      sched.update_timestamp st ar s1 a = ok (s2, a1) → ∃ n, s2 = rrX (L := L) s v n := by
    intro v s1 s2 a1 e1 eu
    rw [set_reg_ok'] at e1
    obtain rfl := ok_inj_ff e1
    exact rr_pre_eq hA hN eu
  refine syscall.handle_reply_recv_vm_local.guard_acc
    (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q)) ar
    (hnode _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).1
    ⟨(P.home (Locks := Locks) (off := 3456#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField])).1, rb_nv hVn P (off := 3456#u64) hcT (by simp) (by simp) (Or.inl ct0)⟩
    ⟨(P.reg (Locks := Locks) (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])).1,
      rb_nvReg hVn P hcT ct0 (by simp [layout.reg.NEXT_IP])⟩
    ⟨(P.reg (Locks := Locks) (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])).2,
      rb_ncReg hVn P hcT ct0 (by simp [layout.reg.FAULT_IP])⟩ ?_ ?_ ?_ ?_ h
  · intro v s1 e1
    rw [set_reg_ok'] at e1
    obtain rfl := ok_inj_ff e1
    rw [ctA_wr, cnA_wr]
    exact ⟨(hnode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1,
      (hnode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2,
      (hnode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1,
      (hnode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2⟩
  · intro v s1 s2 a1 e1 eu
    obtain ⟨n, rfl⟩ := hpre v s1 s2 a1 e1 eu
    rw [rrX_nodeAt, rrX_nodeAt]
    exact ⟨(hnode _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1,
      (hnode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1⟩
  · intro v s1 s2 a1 csc e1 eu ecsc
    obtain ⟨n, rfl⟩ := hpre v s1 s2 a1 e1 eu
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) _)] at ecsc
    have e : csc = L.cscW s := by
      rw [← rrX_csc hN hc hcT v n]; exact (ok_inj_ff ecsc).symm
    subst e
    exact rdHead_rrX hN hc hcT hcC v n (bxi_headOut P.bxi P.cscS)
      (RdHead.meet ((P.cscacc (Locks := Locks)).head P.cscwf) ((rb_scCut hVn P P.cscS).head P.cscwf))
  · intro nx s1 s2 a1 enx e1 eu h'
    have hLP : LocalPre (st := st) ar s a (s2, a1) := ⟨L.curW s, nx, s1, cur_thread_ok s, enx, e1, eu⟩
    obtain ⟨n, rfl⟩ := hpre _ s1 s2 a1 e1 eu
    obtain ⟨hI2, hAs2, hP2⟩ := Q.mid a _ a1 hLP
    obtain ⟨u0, usc0, C0, -⟩ := reply_recv_vm_found_acc st ar h'
    have Pl0 := (hP2 u0 usc0 C0).1
    have keep : ∀ b ∈ Ω, L.mem (rrX (L := L) s (core.num.U64.wrapping_sub nx 4#u64) n) b = L.mem s b :=
      fun b hb => rrX_out hN hc hcT hcC _ n ((Pl0.hΩ b hb).ksb (rrX_ksb s _ n).symm)
    have hrz : L.mem (rrX (L := L) s (core.num.U64.wrapping_sub nx 4#u64) n) (rNextA rptr) &&& ~~~1#u64 = 0#u64 ∧
        L.mem (rrX (L := L) s (core.num.U64.wrapping_sub nx 4#u64) n) (rPrevA rptr) &&& ~~~1#u64 = 0#u64 :=
      ⟨by rw [keep _ (Pl0.hSg.sub _ (Pl0.hO.nextW Pl0.hrR)), Q.nb.2]; exact zero_and_not1,
       by rw [keep _ (Pl0.hSg.sub _ (Pl0.hO.prevW Pl0.hrR)), Q.nb.1]; exact zero_and_not1⟩
    refine fastpath_vm.reply_recv_vm_found.guard
      (gS := PathObl.guard st (fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
        (fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q))
      (R := fun q => VmRS (st := st) K Locks s q ∧ NvA K Vc vcpuOf q)
      (W := fun q => VmWS (st := st) K Locks s q ∧ NcW K Vc vcpuOf q) ar hA hI2
      (fun u usc C => (hP2 u usc C).1) hrz (fun u usc C => (hP2 u usc C).2)
      (fun u usc C => Q.rrRv (hP2 u usc C).1 C) hAs2 (fun u usc C => ?_) (fun u usc C => ?_) h'
    · have Pl := (hP2 u usc C).1
      have hu0 := rr_ub Q hE Pl C
      have K1 := Q.rrAccV Pl C hAs2 hTab (W := VmWS (st := st) K Locks s) (fun _ _ hb => hb)
      exact rrAccV_cutA K1 (rr_cutOf hVn Q hE hO Pl C hu0)
        (vmRootR_cut (G := VDataA K Vc vcpuOf) K1.uVr (Q.rrRv Pl C) (rr_vrCut hVn hTT Q hO Pl.hu hu0 hAs2))
    · have Pl := (hP2 u usc C).1
      exact rrSW_cut hVn Q hE Pl.hu (rr_u_home P Pl C).1 (rr_ub Q hE Pl C)

end acc

/-! ## The declines at the cut -/

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `RrDR` for two read sets gives it for the meet. -/
theorem rrDR_meet {R1 R2 : U64 → Prop} {X : S} {t rptr ep : U64} (D1 : RrDR (L := L) R1 X t rptr ep)
    (D2 : RrDR (L := L) R2 X t rptr ep) : RrDR (L := L) (fun q => R1 q ∧ R2 q) X t rptr ep where
  nd o h1 h2 := ⟨D1.nd o h1 h2, D2.nd o h1 h2⟩
  dt := ⟨D1.dt, D2.dt⟩
  cd := ⟨D1.cd, D2.cd⟩
  tm h := ⟨D1.tm h, D2.tm h⟩
  rh h := ⟨⟨(D1.rh h).1, (D2.rh h).1⟩, RdHead.meet (D1.rh h).2 (D2.rh h).2⟩
  tSt := ⟨D1.tSt, D2.tSt⟩
  tSc := ⟨D1.tSc, D2.tSc⟩
  tMx h := ⟨D1.tMx h, D2.tMx h⟩
  tIq := ⟨D1.tIq, D2.tIq⟩
  tMi := ⟨D1.tMi, D2.tMi⟩
  tBn := ⟨D1.tBn, D2.tBn⟩
  tPr := ⟨D1.tPr, D2.tPr⟩
  ntf h := ⟨⟨(D1.ntf h).1, (D2.ntf h).1⟩, ⟨(D1.ntf h).2, (D2.ntf h).2⟩⟩
  rRt := ⟨D1.rRt, D2.rRt⟩
  rNx := ⟨D1.rNx, D2.rNx⟩
  eTS := ⟨D1.eTS, D2.eTS⟩
  uG u hu hu0 := ⟨⟨(D1.uG u hu hu0).1, (D2.uG u hu hu0).1⟩, ⟨(D1.uG u hu hu0).2.1, (D2.uG u hu hu0).2.1⟩,
    ⟨(D1.uG u hu hu0).2.2.1, (D2.uG u hu hu0).2.2.1⟩, ⟨(D1.uG u hu hu0).2.2.2, (D2.uG u hu hu0).2.2.2⟩⟩
  uH u hu hu0 ha := ⟨⟨(D1.uH u hu hu0 ha).1, (D2.uH u hu hu0 ha).1⟩,
    ⟨(D1.uH u hu hu0 ha).2.1, (D2.uH u hu hu0 ha).2.1⟩, ⟨(D1.uH u hu hu0 ha).2.2, (D2.uH u hu hu0 ha).2.2⟩⟩
  uS u hu hu0 ha hs hc := RdHead.meet (D1.uS u hu hu0 ha hs hc) (D2.uS u hu hu0 ha hs hc)
  uV u hu hu0 := ⟨D1.uV u hu hu0, D2.uV u hu hu0⟩

variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`RrDR` in a read cut `R` at the state after the prefix** (P2-A64X gen 20; `rr_drCut` is the `NvA` instance) (`rr_dr`'s words, each placed: the receiver's words are
gate / home fields at offsets ≥ 3328, outside rule 8's whatever its binding; the caller's `MSG_INFO` by `ctub`). -/
theorem rr_drCutR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) {rptr ep : U64}
    (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) (hrR : rptr ∈ Rp)
    (hpE : H ep = some .ep) (v n : U64) :
    RrDR (L := L) R (rrX (L := L) s v n) (L.curW s) rptr ep := by
  have P := Q.base
  have hN := P.np
  have hT := P.tp
  have hcT := P.cT
  have hc := P.tA
  obtain ⟨⟨Qs, Rq, hq⟩, hB, hX, hSg, hS⟩ := P.bxi
  have hO' := hX.1
  have hX0 : ScExtra0 st T Cs Scs Nt s := hX.2.2.toScExtra0
  have hcC : L.cpu s ∈ Cs := hq.cur
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have oR : ∀ {o : U64}, o.val < 4096 → 1672 ≤ o.val → ¬ RegOffA o.val := fun h1 h2 => by
    unfold RegOffA FpOffA; omega
  obtain ⟨eRt, hRtT⟩ := rr_uX P hrR v n
  have uI : ∀ u, L.mem (rrX (L := L) s v n) (rTcbA rptr) = u → u ≠ 0#u64 → u ∈ T := by
    intro u hu hu0
    rw [eRt] at hu
    subst hu
    exact hRtT hu0
  have tv : ∀ {y : U64} (o : U64), y ∈ T → 1672 ≤ o.val → o.val < 4096 → R (fld y o) :=
    fun o hy h1 h2 => rb_nvR hR hVn P hy (by omega) h2 (Or.inr (oR h2 h1))
  have esct : L.mem (rrX (L := L) s v n) (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    rrX_tcb hN hT hcT v n hcT (Kx := 3464#u64) (by simp) (by simp) (fun _ => by simp)
  have etm : L.mem (rrX (L := L) s v n) (tmA (L := L) (rrX (L := L) s v n)) = L.mem s (tmA (L := L) s) :=
    rrX_tm hN hc hcT v n
  have erh : L.mem (rrX (L := L) s v n) (rhA (L := L) (rrX (L := L) s v n)) = L.mem s (rhA (L := L) s) :=
    rrX_rh hN hc hcT v n
  have rp := hO'.rp rptr hrR
  have hrK := Q.hRp rptr hrR
  have hEp := vm_epP P.bxi hpE
  refine
  { nd := fun o ho h8 => by rw [rrX_nodeAt]; exact rb_nvNodeR hR hVn P ho
    dt := by rw [rrX_ksb]; exact rb_nvKsR hR P hO (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
    cd := by rw [rrX_ksb]; exact rb_nvKsR hR P hO (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
    tm := fun h0 => by
      rw [etm] at h0 ⊢
      exact tv 3528#u64 ((hX.2.2.tm.min _ hq.cur).resolve_left h0) (by simp) (by simp)
    rh := fun h0 => by
      rw [erh] at h0 ⊢
      obtain ⟨hrT, hsc, ha⟩ := bxi_rh P.bxi h0
      obtain ⟨hW, -⟩ := bxi_scin P.bxi hsc ha
      have e1 : L.mem (rrX (L := L) s v n) (scA (L.mem s (rhA (L := L) s))) =
          L.mem s (scA (L.mem s (rhA (L := L) s))) :=
        rrX_tcb hN hT hcT v n hrT (Kx := 3464#u64) (by simp) (by simp) (fun _ => by simp)
      rw [e1]
      exact ⟨tv 3464#u64 hrT (by simp) (by simp),
        rdHead_rrX hN hc hcT hcC v n (bxi_headOut P.bxi hsc) ((rb_scCutR hR hVn P hsc).head hW)⟩
    tSt := by rw [stA_eq]; exact tv 3328#u64 hcT (by simp) (by simp)
    tSc := tv 3464#u64 hcT (by simp) (by simp)
    tMx := fun h0 => by
      rw [esct] at h0 ⊢
      rw [← P.hcsc h0]
      exact nvd_rscR hR hVn (rb_scReg P P.cscS (sc_word_in hO' P.cscS (o := layout.sc.REFILL_MAX)
        (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).2)
    tIq := tv 3592#u64 hcT (by simp) (by simp)
    tMi := rb_nvRegR hR hVn P hcT ct0 (by simp [layout.reg.MSG_INFO])
    tBn := tv 3368#u64 hcT (by simp) (by simp)
    tPr := tv 3448#u64 hcT (by simp) (by simp)
    ntf := fun h0 => by
      have eb : L.mem (rrX (L := L) s v n) (boundA (L.curW s)) = L.mem s (boundA (L.curW s)) :=
        rrX_tcb hN hT hcT v n hcT (Kx := 3368#u64) (by simp) (by simp) (fun _ => by simp)
      rw [eb] at h0 ⊢
      have hnN := hX0.bnd (L.curW s) hcT h0
      obtain ⟨-, -, hfit, hreg⟩ := Q.hNt _ hnN
      exact ⟨nv_ntfnWR hR hVn hreg hfit (by simp [layout.ntfn.TAIL_STATE]),
        nv_ntfnWR hR hVn hreg hfit (by simp [layout.ntfn.SC])⟩
    rRt := by
      have h := rTcbA_val0 rptr; have := rp.1; have := rp.2
      exact hR.reg _ (nvd_robj hVn (P.lay.rpw rptr hrK (rTcbA rptr) ⟨by omega, by omega⟩))
        (by rw [P.lay.rpw rptr hrK (rTcbA rptr) ⟨by omega, by omega⟩]; intro e; cases e)
    rNx := by
      have h := rNextA_val rp; have := rp.1; have := rp.2
      exact hR.reg _ (nvd_robj hVn (P.lay.rpw rptr hrK (rNextA rptr) ⟨by omega, by omega⟩))
        (by rw [P.lay.rpw rptr hrK (rNextA rptr) ⟨by omega, by omega⟩]; intro e; cases e)
    eTS := by
      have h := Fl4ProofsA64.P1.epTSA_val hEp; have := hEp.fits; have := hEp.align
      exact hR.reg _ (nvd_robj hVn (P.lay.epw ep Q.hEp (epTSA ep) ⟨by omega, by omega⟩))
        (by rw [P.lay.epw ep Q.hEp (epTSA ep) ⟨by omega, by omega⟩]; intro e; cases e)
    uG := fun u hu hu0 => by
      have huT := uI u hu hu0
      exact ⟨tv 3464#u64 huT (by simp) (by simp), tv 3520#u64 huT (by simp) (by simp),
        tv 3432#u64 huT (by simp) (by simp), tv 3448#u64 huT (by simp) (by simp)⟩
    uH := fun u hu hu0 _ => by
      have huT := uI u hu hu0
      exact ⟨by rw [stA_eq]; exact tv 3328#u64 huT (by simp) (by simp), tv 3376#u64 huT (by simp) (by simp),
        tv 3592#u64 huT (by simp) (by simp)⟩
    uS := fun u hu hu0 haff hst hsc => by
      have huT := uI u hu hu0
      have ea : L.mem (rrX (L := L) s v n) (affA u) = L.mem s (affA u) :=
        rrX_tcb hN hT hcT v n huT (Kx := 3520#u64) (by simp) (by simp) (fun _ => by simp)
      rw [ea, rrX_cpu] at haff
      have est : L.mem (rrX (L := L) s v n) (stA u) = L.mem s (stA u) :=
        rrX_tcb hN hT hcT v n huT (Kx := layout.tcb.STATE) (by rw [st_val]; omega) (by rw [st_val])
          (fun _ => by rw [st_val]; omega)
      have esc : L.mem (rrX (L := L) s v n) (scA u) = L.mem s (scA u) :=
        rrX_tcb hN hT hcT v n huT (Kx := 3464#u64) (by simp) (by simp) (fun _ => by simp)
      rw [est] at hst
      rw [esc] at hsc ⊢
      have hcS : L.mem s (scA u) ∈ Scs := (hX0.bound u huT hsc).1
      have hact : L.mem s (scA u) ∈ Ac :=
        hB.sact u huT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hst)))))) hsc
      have hWF := (hS.all _ hcS).1 ((hS.act _ hcS).1 hact)
      exact rdHead_rrX hN hc hcT hcC v n (bxi_headOut P.bxi hcS) ((rb_scCutR hR hVn P hcS).head hWF)
    uV := fun u hu hu0 => tv 3664#u64 (uI u hu hu0) (by simp) (by simp) }

/-- **`RrDR` outside the cut at the state after the prefix** (`rr_drCutR` at `NvA`). -/
theorem rr_drCut (hVn : VcNone K Vc) {rptr ep : U64} (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) (hrR : rptr ∈ Rp)
    (hpE : H ep = some .ep) (v n : U64) :
    RrDR (L := L) (NvA K Vc vcpuOf) (rrX (L := L) s v n) (L.curW s) rptr ep :=
  rr_drCutR rdCutA_nvA hVn Q hE hO hrR hpE v n

set_option maxHeartbeats 4000000 in
/-- **A run declining at an alternative runs the same on `guard st R ⊤`**, `R` a read cut (P2-A64X gen 20; `rr_dec_tr` at `R'' := R`: the
prefix's words placed, then `RrDR` at the meet transported to the alternative, `hrep` by offsets). -/
theorem rr_dec_cutR {R : U64 → Prop} (hR : RdCutA K Vc vcpuOf R) (hA : P0.ArchTotal ar) (hVn : VcNone K Vc)
    {rptr ep : U64}
    (E : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {x : S} (G : Ag st (VmRS (st := st) K Locks s) s x) {a : A}
    {r' : Bool × S × A} (h' : syscall.handle_reply_recv_vm_local st ar x a (rptr, ep) = ok r') (hn : r'.1 ≠ true) :
    syscall.handle_reply_recv_vm_local (PathObl.guard st R (fun _ => True)) ar x a (rptr, ep) =
      ok r' := by
  have Q := E.1
  have P := Q.base
  have hN := P.np
  have hT := P.tp
  have hcT := P.cT
  have ct0 : vcpuOf (L.curW s) = 0#u64 := hE.ctub
  have hcC : L.cpu s ∈ Cs := by obtain ⟨⟨Qs, Rq, hq⟩, -, -, -, -⟩ := P.bxi; exact hq.cur
  have nC := (P.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD])).1
  have rT := (P.nd (Locks := Locks) layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
    (by simp [layout.node.CUR_TIME])).1
  have rN := (P.nd (Locks := Locks) layout.node.CONSUMED (by simp [layout.node.CONSUMED])
    (by simp [layout.node.CONSUMED])).1
  have hcur : L.curW x = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]; exact G.m _ nC
  obtain ⟨k, hk, ek⟩ := fip_eqV (L := L) P.tA
  have aF : Aligned (regA (L.curW s) layout.reg.FAULT_IP) := by
    rw [ek]; exact field_aligned P.tA (by omega) (by omega)
  refine rr_local_guard_dec (gS := PathObl.guard st R (fun _ => True))
    (by rw [G.node]; exact rb_nvNodeR hR hVn P (by simp [layout.node.CUR_THREAD]))
    (by rw [hcur]; exact rb_nvR hR hVn P (off := 3456#u64) hcT (by simp) (by simp) (Or.inl ct0))
    (by rw [hcur]; exact rb_nvRegR hR hVn P hcT ct0 (by simp [layout.reg.NEXT_IP]))
    trivial
    ⟨(by show R (L.nodeAt x (L.cpu x) layout.node.CUR_TIME); rw [G.node]; exact rb_nvNodeR hR hVn P (by simp [layout.node.CUR_TIME])), trivial,
      (by show R (L.nodeAt x (L.cpu x) layout.node.CONSUMED); rw [G.node]; exact rb_nvNodeR hR hVn P (by simp [layout.node.CONSUMED])), trivial⟩
    ?_ h' hn
  intro v X2 a2 eu'
  rw [hcur] at eu' ⊢
  obtain ⟨⟨n, a3⟩, hn3, -⟩ := spec_ex_fd (hA.now a)
  have hN1 : NodePlaced st T (L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)
      (L.cpu (L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)) := by
    rw [LawfulStore.cpu_wr]; exact hN.wr
  have eu := update_timestamp_ok ar hN1 hn3
  have G0 := G.wr (fun _ hb => hb.1) (a := regA (L.curW s) layout.reg.FAULT_IP) (v := v) aF
  obtain ⟨-, G1⟩ := vm_ag_upd (fun _ hb => hb.1) G0 (by rw [ctA_wr]; exact rT) (by rw [cnA_wr]; exact rN) eu eu'
  replace G1 : Ag st (VmRS (st := st) K Locks s) (rrX (L := L) s v n) X2 := G1
  have G1' : Ag st (fun q => VmRS (st := st) K Locks s q ∧ R q) (rrX (L := L) s v n) X2 :=
    ⟨G1.k, G1.c, fun b hb => G1.m b hb.1⟩
  have D := rrDR_meet (rr_dr Q E.2.1 E.2.2.1 v n) (rr_drCutR hR hVn Q hE hO E.2.1 E.2.2.1 v n)
  have nd1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X2 (L.cpu X2) o) :=
    fun o ho h8 => by rw [G1.node]; exact (D.nd o ho h8).2
  have ecsc : L.cscW X2 = L.cscW (rrX (L := L) s v n) := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [G1.node]; exact G1.m _ (D.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1
  have hs0 : RdHead (L := L) R (rrX (L := L) s v n) (L.cscW (rrX (L := L) s v n)) := by
    rw [rrX_csc P.np P.tA P.cT v n]
    exact rdHead_rrX P.np P.tA P.cT hcC v n (bxi_headOut P.bxi P.cscS) ((rb_scCutR hR hVn P P.cscS).head P.cscwf)
  have hs := G1'.rdHead (RdHead.meet (rr_suf (Locks := Locks) P v n) hs0)
  rw [← ecsc] at hs
  obtain ⟨eRt, hRtT⟩ := rr_uX P E.2.1 v n
  refine ⟨nd1 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]),
    nd1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]), ?_, D.alt G1' (fun b hb => hb.2), ?_⟩
  · unfold RdHead at hs ⊢
    exact ⟨hs.1.2, hs.2.1.2, hs.2.2.2⟩
  · intro u hu hu0 _
    rw [G1.m _ D.rRt.1, eRt] at hu
    subst hu
    have huT := hRtT hu0
    have oR : ¬ RegOffA (3328#u64 : U64).val ∧ ¬ RegOffA (3376#u64 : U64).val := by
      unfold RegOffA FpOffA; simp
    exact ⟨by rw [stA_eq]; exact rb_nvR hR hVn P (off := 3328#u64) huT (by simp) (by simp) (Or.inr oR.1),
      rb_nvR hR hVn P (off := 3376#u64) huT (by simp) (by simp) (Or.inr oR.2)⟩

/-- **A run declining at an alternative runs the same on `guard st NvA ⊤`** (`rr_dec_cutR` at `NvA`). -/
theorem rr_dec_cut (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {rptr ep : U64}
    (E : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s)
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    {x : S} (G : Ag st (VmRS (st := st) K Locks s) s x) {a : A}
    {r' : Bool × S × A} (h' : syscall.handle_reply_recv_vm_local st ar x a (rptr, ep) = ok r') (hn : r'.1 ≠ true) :
    syscall.handle_reply_recv_vm_local (PathObl.guard st (NvA K Vc vcpuOf) (fun _ => True)) ar x a (rptr, ep) =
      ok r' :=
  rr_dec_cutR rdCutA_nvA hA hVn E hE hO G h' hn

end dec

/-! ## The path at the cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} (ar : machine.Arch A)

/-- **`AvoidW7` for the VM ReplyRecv local path** (module docstring). Premises: `VcNone` [J], `hTT` [J], and the
path's own; at each entry `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut` [J]. No [W]. -/
theorem rr_avoidW7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) :
    AvoidW7 K Vc vcpuOf (rr_localPathG2 ar hA hK hU hm hmA huf) where
  acc := fun s a r hE hQ hO h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok (true, s', a') at h
    change syscall.handle_reply_recv_vm_local (guard st (rs7 Vc (rsW K vcpuOf (VmRS (st := st) K Locks s)))
      (wsW K Vc vcpuOf (VmWS (st := st) K Locks s))) ar s a (rptr, ep) = ok (true, s', a')
    rw [E2EVA.rs7_rsW_eq]
    exact rr_acc_cut hA hVn hTT (hE : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s).1 hE.2.2.2 hQ hO h
  ds := fun s x hE hQ hx => by
    have P := (hE : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s).1.base
    have hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s) := hQ
    rcases (hx : RrDS (st := st) s x) with rfl | rfl | rfl
    · exact rb_ncReg hVn P P.cT hQ'.ctub (by simp [layout.reg.FAULT_IP])
    · exact rb_ncNode hVn P (by simp [layout.node.CUR_TIME])
    · exact rb_ncNode hVn P (by simp [layout.node.CONSUMED])

/-- **`AvDecA` for the VM ReplyRecv local path** (module docstring): the alternative declines (`rr_alt_not_acc`)
and runs on `guard st NvA ⊤` (`rr_dec_cut`). Premises: `VcNone` [J], the path's own; at each entry `VcEnt`
(`ctub` [P]) and `VcOut` [J]. No [W]. -/
theorem rr_avDecA (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (hVn : VcNone K Vc) :
    AvDecA K Vc vcpuOf (rr_localPathG2 ar hA hK hU hm hmA huf) := by
  intro s a r hE hQ hO h hr s' r' hAlt h'
  have E : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s := hE
  change syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok r at h
  change syscall.handle_reply_recv_vm_local st ar s' a (rptr, ep) = ok r' at h'
  change syscall.handle_reply_recv_vm_local (guard st (fun b => ¬ VDataA K Vc vcpuOf b) (fun _ => True)) ar s' a
    (rptr, ep) = ok r'
  have hAlt' : Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
  have G : Ag st (VmRS (st := st) K Locks s) s s' := ⟨hAlt'.ksb, hAlt'.cpu, hAlt'.read⟩
  have hr' : r.1 ≠ true := hr
  have hn : r'.1 ≠ true := by
    obtain ⟨b, z, c⟩ := r'
    intro hb
    change b = true at hb
    subst hb
    exact rr_alt_not_acc hA E G h hr' h'
  exact rr_dec_cut hA hVn E hQ hO G h' hn

/-- **The VM ReplyRecv path's stage-2 premises** (beside `rr_localPathG2`'s own). -/
structure RrPremVA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (T : Set U64) (Pre : S → Prop) : Prop where
  /-- [J] P2-A64V's `RegionOKV.none`. -/
  vn : VcNone K Vc
  /-- [J] the layout's TCBs are P1's (`vm_avoidW`'s `hTT`). -/
  tt : ∀ t, K.heap t = some .tcb → t ∈ T
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes. -/
  vqU : E2EVA.VcUF st K Vc vcpuOf Pre

/-- **What `cutLiftVA` takes of the VM ReplyRecv path** (`CutOK`: no [W]). -/
theorem rr_cutOK (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (Pm : RrPremVA (st := st) K Vc vcpuOf T (VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep)) :
    E2EVA.CutOK K Vc vcpuOf (rr_localPathG2 ar hA hK hU hm hmA huf) where
  av := rr_avoidW7 ar hA hK hU hm hmA huf Pm.vn Pm.tt
  dec := rr_avDecA ar hA hK hU hm hmA huf Pm.vn
  prog := IsProg.on (rr_isProg S rptr ep) _ _ _
  vqU := fun s b v hp hq hb ha => Pm.vqU s b v hp hq.1 hq.2 hb ha

/-- **The VM ReplyRecv path fed to `cutLiftVA`**: a local path for every map of `OwnVSpec`'s shape. -/
def rr_cutV {ow : (U64 → U64) → U64 → Owner U64 U64} (hS : OwnVSpec K Vc vcpuOf ow) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (Pm : RrPremVA (st := st) K Vc vcpuOf T (VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep)) :
    E2E.LocalPath ow (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  E2EVA.LocalPath.cutLiftVA hS hK hU Pm.vn (fun _ hx => ko_vdataA hK Pm.vn hx m0) _
    (rr_cutOK ar hA hK hU hm hmA huf Pm).av (rr_cutOK ar hA hK hU hm hmA huf Pm).dec
    (rr_cutOK ar hA hK hU hm hmA huf Pm).prog (rr_cutOK ar hA hK hU hm hmA huf Pm).vqU

end path

end
end Fl4ProofsA64.P2.AvoidWA
