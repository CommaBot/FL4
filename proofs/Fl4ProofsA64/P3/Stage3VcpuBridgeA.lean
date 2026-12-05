/-
P3 (aarch64, A64-P3 S4 VCPU): **record-level bridge (`JSyscallA` ↔ `VcpuDecCtxA` ↔ `JStage3A`)**
and Plan B `hpin`-compatible decode pinning for the VCPU invocation arms and VM-exit entries.

* **`Vcpu8bCA`**: the 3 residual `#8b-C` premises kept named until record edit #8b-C lands
  (`vcOwner`: `mem(v+8) ≤ 128`, `runOutMask`: `runOutMask &&& ~~~smAll = 0`, `bind_run_disj`).
* **Derived lemmas (zero new record fields, Architect ruling 2026-12-04):**
  - `JStage3A.vcpuLiveCapA`: `VcpuLiveCapA` from `DeadExtA.vcpu` + `DeadExtA.vcDeadRun`.
  - `JStage3A.idleNoVcpuA`: `idle_no_vcpu` from `SIdleA.idleBound` (#8b-A) + `RunVcpuInv` + `SIdleA.f3`.
  - `JStage3A.vcPlacedA`: `VcPlacedA` from `J7UnpA` + `JStage3A.vcOS` + `HeapOK` + `J5A`.
  - `JStage3A.tcbRegsRelA`: `TcbRegsRelA` from `JStage3A.ep` (`TcbRelE.regs`).
  - `JStage3A.ubUserA`: `∀ q ∈ Ub, inUserFrame (specPtr q) σ` from `UbFr` + `UserFrSpecA`.
  - `JStage3A.vcpuRelA` / `JSyscallA.vcpuDecCtxA`: assemble `VcpuRelA` and `VcpuDecCtxA` from `JSyscallA`.
* **Plan B `hpin`-compatible front-end & decode bridge (`VcpuFrontPinA`, `VcpuDecPinA`,
  `fl4DecodeInvocation_vcpu_of_archA`)**: identical equation shape to Plan B's `FrontPinA`/`DecPinA`
  so wiring to Plan B is a 1-line projection.
* **Record-level post lifters:**
  - `JStage3A.of_vcpuNonLinkWrA`: lifts a non-link VCPU word write + `updKSc` (`AckVPPI`, `WriteReg`, `InjectIRQ`)
    from `J1` (post-`of_restartCurA`) + `decodeFinA` to full `JStage3A`.
  - `JStage3A.of_reply1A`: lifts `vspace.reply1` (`ReadReg`) from `J1` (post-`of_restartCurA`) + `decodeFinA`
    to full `JStage3A`.

Named premises: `[P]` `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; `[S]` `h1` (`numNodes = 1`, stall);
`#8b-C` `Vcpu8bCA` (3 fields). New module.
-/
import Fl4ProofsA64.P3.VcpuRegJA
import Fl4ProofsA64.P3.VcpuXferBaseA
import Fl4ProofsA64.P3.VcpuDelFrameA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.DelScStallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section bridge
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ### Derived lemmas from `JStage3A` (zero new record fields) -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`VcpuLiveCapA`** derived from `DeadExtA.vcpu` and `DeadExtA.vcDeadRun`. -/
theorem JStage3A.vcpuLiveCapA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ v ∈ Z.V, (L.mem s v ≠ 0#u64 ∨ L.mem s (wa v 24#u64) ≠ 0#u64) →
      ∃ y ∈ OS, capAtA (L.mem s) y = .Vcpu v := by
  intro v hv hor
  by_contra hnone
  have hdead : DeadA st OS .vcpu s v := by
    intro y hy hc
    have hnot : capAtA (L.mem s) y ≠ .Vcpu v := fun e => hnone ⟨y, hy, e⟩
    rw [capAtA_eq] at hnot
    generalize hce : capA st s y = c at hc hnot
    cases c <;> simp [NamesDA] at hc
    subst hc; exact hnot rfl
  rcases hor with h0 | h24
  · obtain ⟨x, hkx, hvt, -⟩ := J.j.2.1.obj v hv
    have hn := J.deadExt.vcpu v hv hdead x hkx
    rw [hn] at hvt
    unfold optRefA at hvt
    split at hvt
    · exact h0 (by assumption)
    · cases hvt
  · exact h24 (J.deadExt.vcDeadRun v hv hdead)

/-- **`idle_no_vcpu`** derived from `#8b-A` (`SIdleA.idleBound`), `SIdleA.f3`, and `RunVcpuInv`. -/
theorem JStage3A.idleNoVcpuA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCsN : ∀ c ∈ Z.Cs, c.val < n) :
    ∀ c ∈ Z.Cs,
      L.mem s (wa (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)) 3664#u64) = 0#u64 ∧
      L.mem s (runVcpuA (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD))) = 0#u64 := by
  intro c hc
  set it := L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)
  have hit : it ∈ Z.T := J.j.1.idleT c hc
  have hspec : m.idleThreadOf c.val = specPtr it := J.j.1.sch.idleOf c hc
  have hcn : c.val < n := hCsN c hc
  constructor
  · by_contra hne
    obtain ⟨xt, hxt, -⟩ := J.ep.tcb it hit
    have hbd := J.sidle.idleBound c.val hcn
    rw [hspec] at hbd
    unfold vcpuOfA at hbd
    rw [hxt] at hbd
    dsimp only at hbd
    obtain ⟨xt', hxt', htv, -⟩ := J.j.2.1.tcb it hit
    rw [hxt] at hxt'; cases hxt'
    rw [hbd] at htv
    unfold optRefA at htv
    split at htv
    · exact hne (by assumption)
    · cases htv
  · by_contra hne
    have hst : L.mem s (stA it) = sched.TS_RUNNING_VM := J.runVcpu it hit hne
    obtain ⟨x, hx, hts⟩ := J.sidle.f3 c.val hcn
    rw [hspec] at hx
    obtain ⟨x0, hx0, hrel⟩ := J.ep.tcb it hit
    rw [hx] at hx0; cases hx0
    have hstVal := hrel.st
    rw [hst, hts] at hstVal
    simp [sched.TS_RUNNING_VM, tsCode] at hstVal

/-- **`TcbRegsRelA`** derived directly from `JStage3A.ep` (`TcbRelE.regs`). -/
theorem JStage3A.tcbRegsRelA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    TcbRegsRelA (L.mem s) σ Z.T := by
  intro t ht x hkx r
  obtain ⟨x0, hx0, hrel⟩ := J.ep.tcb t ht
  rw [hx0] at hkx; cases hkx
  exact hrel.regs r

private theorem mask_page_eqA (q ptr : U64) (k : Nat) (hk : k ≤ 39)
    (hal : ptr.val % 2 ^ k = 0) (hle : ptr.val ≤ q.val) (hlt : q.val < ptr.val + 2 ^ k) :
    (specPtr q &&& ~~~(@Fl4SpecA64.mask 64 k)) = specPtr ptr := by
  have hk64 : k < 64 := by omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk64
  have e : ~~~(@Fl4SpecA64.mask 64 k) = BitVec.allOnes 64 <<< k := by
    apply BitVec.eq_of_toNat_eq
    unfold Fl4SpecA64.mask
    rw [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes]
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have hcast : ((1 <<< k : Nat) : BitVec 64).toNat = 2 ^ k := by
      change (BitVec.ofNat 64 (1 <<< k)).toNat = 2 ^ k
      rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt64]
    rw [h1, hcast]
    simp only [Nat.shiftLeft_eq]
    have hge1 : 1 ≤ 2 ^ 64 := Nat.lt_trans hpos hlt64
    have hsub : (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1 := by
      have hsum : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt64)]
    have hmul : (2 ^ 64 - 1) * 2 ^ k = 2 ^ 64 * (2 ^ k - 1) + (2 ^ 64 - 2 ^ k) := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle' : 2 ^ 64 ≤ 2 ^ 64 * 2 ^ k := Nat.le_mul_of_pos_right _ hpos
      have hle2 : 2 ^ k ≤ 2 ^ 64 := Nat.le_of_lt hlt64
      omega
    have hlt_rem : 2 ^ 64 - 2 ^ k < 2 ^ 64 := Nat.sub_lt (Nat.lt_trans hpos hlt64) hpos
    rw [hsub, hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    exact Nat.sub_sub_sub_cancel_right hpos
  rw [e, ← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hqlt : (specPtr q).toNat / 2 ^ k * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (specPtr q).isLt
  rw [Nat.mod_eq_of_lt hqlt]
  have hsp_al : (specPtr ptr).toNat % 2 ^ k = 0 := (specPtr_mod ptr hk).trans hal
  have hsp_ptr : (specPtr ptr).toNat = (specPtr ptr).toNat / 2 ^ k * 2 ^ k := by
    have := Nat.div_add_mod (specPtr ptr).toNat (2 ^ k)
    rw [Nat.mul_comm, hsp_al, Nat.add_zero] at this
    exact this.symm
  have hsp_lt : (specPtr ptr).toNat + 2 ^ k ≤ 2 ^ 64 := by
    have h64 : 2 ^ 64 = (2 ^ 64 / 2 ^ k) * 2 ^ k := by
      have hdiv := Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (Nat.le_of_lt hk64))
      exact hdiv.symm
    have hq_lt : (specPtr ptr).toNat / 2 ^ k < 2 ^ 64 / 2 ^ k := by
      by_contra hge
      have h1 : 2 ^ 64 / 2 ^ k ≤ (specPtr ptr).toNat / 2 ^ k := Nat.le_of_not_lt hge
      have h2 := Nat.mul_le_mul_right (2 ^ k) h1
      rw [← h64, ← hsp_ptr] at h2
      exact Nat.not_le_of_lt (specPtr ptr).isLt h2
    have h3 := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hq_lt)
    rw [Nat.succ_mul, ← hsp_ptr, ← h64] at h3
    exact h3
  set off : U64 := ⟨BitVec.ofNat 64 (q.val - ptr.val)⟩
  have hoff_val : off.val = q.val - ptr.val := by
    change (BitVec.ofNat 64 (q.val - ptr.val)).toNat = q.val - ptr.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq_eq : q = wa ptr off := by
    apply UScalar.eq_of_val_eq
    rw [wa_valP, hoff_val, Nat.add_sub_of_le hle]
    exact (Nat.mod_eq_of_lt (show q.val < 2 ^ 64 from q.bv.isLt)).symm
  have hsp_q : (specPtr q).toNat = (specPtr ptr).toNat + off.val := by
    rw [hq_eq, specPtr_wa, BitVec.toNat_add]
    change ((specPtr ptr).toNat + off.val) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have hdiv : (specPtr q).toNat / 2 ^ k = (specPtr ptr).toNat / 2 ^ k := by
    apply Nat.div_eq_of_lt_le
    · rw [← hsp_ptr, hsp_q]; exact Nat.le_add_right _ _
    · rw [Nat.succ_mul, ← hsp_ptr, hsp_q]; omega
  rw [hdiv, ← hsp_ptr]

/-- **`hUbUser`**: every word in `Ub` lies in a spec user data page, from `UbFr` + `UserFrSpecA`. -/
theorem JStage3A.ubUserA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Ub : Set U64} (huf : UbFr st OS Ub s) (hfo : FrameOK st H OS s) :
    ∀ q ∈ Ub, inUserFrame (specPtr q) σ := by
  intro q hq
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hcap, hbits, hle, hlt⟩ := huf q hq
  have hdp := J.userFr y hy ptr size rights x1 x2 x3 x4 hcap
  have hfp := hfo y hy ptr size rights x1 x2 x3 x4 hcap bits hbits
  have hal : ptr.val % 2 ^ bits.val = 0 := by
    have h := J.sys.ent.heap.align ptr _ hfp
    simpa [HKind.bits] using h
  have hpb : pageBitsForSize (frameSizeOfA size) = bits.val := by
    cases size <;> simp [frameSizeOfA, pageBitsForSize, capability.FrameSize.bits] at hbits ⊢ <;>
      cases hbits <;> decide
  have hle39 : bits.val ≤ 39 := by
    cases size <;> simp [capability.FrameSize.bits] at hbits <;> cases hbits <;> decide
  refine ⟨frameSizeOfA size, ?_⟩
  rw [hpb, mask_page_eqA q ptr bits.val hle39 hal hle hlt]
  exact hdp

/-- **`VcPlacedA`** derived from `J7UnpA` + `JStage3A.vcOS` + `HeapOK` + `J5A`. -/
theorem JStage3A.vcPlacedA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv) :
    VcPlacedA Z OS Ub (L.ksb s) where
  al := fun v hv => by
    have hvH := W.col.vh v hv
    have hal := J.sys.ent.heap.align v _ hvH; simp only [HKind.bits] at hal
    have hfit := J.sys.ent.heap.fits v _ hvH; simp only [HKind.bits] at hfit
    have hwin := (J.heapWin v _ hvH).1
    have hnz : v ≠ 0#u64 := by
      intro h0; rw [h0] at hwin
      have h0v : (0#u64 : U64).val = 0 := rfl
      have hpv := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
      rw [h0v, hpv] at hwin; omega
    exact ⟨hnz, hal, hfit⟩
  al_t := fun t ht => by
    have h := (J.sq.tcbs t (J.tcbs ▸ ht)).align
    change t.val % 8 = 0; omega
  al_os := fun _ hy => J.sys.ent.os.al0 hy
  al_slot := fun y hy => J.sys.ent.os.al0 (J.j5.2.1 y hy)
  al_ksb := J.toJEntA.vsLeafA.1
  disj_os := fun b hb y hy => by
    have hnos := J.vcOS b hb
    have hyfit := J.sys.ent.os.fit y hy
    have h8v : (8#u64 : U64).val = 8 := rfl
    have h16v : (16#u64 : U64).val = 16 := rfl
    have h24v : (24#u64 : U64).val = 24 := rfl
    have hlt8 : (wa y 8#u64).val = y.val + 8 := by rw [wa_valP, h8v]; exact Nat.mod_eq_of_lt (by omega)
    have hlt16 : (wa y 16#u64).val = y.val + 16 := by rw [wa_valP, h16v]; exact Nat.mod_eq_of_lt (by omega)
    have hlt24 : (wa y 24#u64).val = y.val + 24 := by rw [wa_valP, h24v]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun e => hnos ⟨y, hy, e ▸ le_refl _, by rw [e]; omega⟩,
      fun e => hnos ⟨y, hy, by rw [e, hlt8]; omega, by rw [e, hlt8]; omega⟩,
      fun e => hnos ⟨y, hy, by rw [e, hlt16]; omega, by rw [e, hlt16]; omega⟩,
      fun e => hnos ⟨y, hy, by rw [e, hlt24]; omega, by rw [e, hlt24]; omega⟩⟩
  disj_slots := fun b hb y hy => by
    have hnos := J.vcOS b hb
    have hyOS := J.j5.2.1 y hy
    have hyfit := J.sys.ent.os.fit y hyOS
    have h8v : (8#u64 : U64).val = 8 := rfl
    have hlt8 : (wa y 8#u64).val = y.val + 8 := by rw [wa_valP, h8v]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨fun e => hnos ⟨y, hyOS, e ▸ le_refl _, by rw [e]; omega⟩,
      fun e => hnos ⟨y, hyOS, by rw [e, hlt8]; omega, by rw [e, hlt8]; omega⟩⟩
  disj_tcb := fun v hv t ht ov ot hov hot heq => by
    have hvH := W.col.vh v hv
    have htH : H t = some .tcb := by have : t ∈ H.tcbs := J.tcbs ▸ ht; exact this
    have hne : v ≠ t := fun e => by rw [e, htH] at hvH; cases hvH
    have hd := J.sys.ent.heap.disj v _ t _ hvH htH hne
    simp only [HKind.bits] at hd
    have hf1 := J.sys.ent.heap.fits v _ hvH; simp only [HKind.bits] at hf1
    have hf2 := J.sys.ent.heap.fits t _ htH; simp only [HKind.bits] at hf2
    have h1 : (wa v ov).val = v.val + ov.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (wa t ot).val = t.val + ot.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg UScalar.val heq; rw [h1, h2] at hval; omega
  disj_sc := fun v hv c hc ov oc hov hoc heq => by
    have hvH := W.col.vh v hv
    have hcH : c ∈ H.scs := J.scs ▸ hc
    obtain ⟨k, hk⟩ := hcH
    have hmin := J.sys.ent.heap.scmin c k hk
    have hpow : 128 ≤ 2 ^ k := by
      have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hmin; simpa using this
    have hne : v ≠ c := fun e => by rw [e, hk] at hvH; cases hvH
    have hd := J.sys.ent.heap.disj v _ c _ hvH hk hne
    simp only [HKind.bits] at hd
    have hf1 := J.sys.ent.heap.fits v _ hvH; simp only [HKind.bits] at hf1
    have hf2 := J.sys.ent.heap.fits c _ hk; simp only [HKind.bits] at hf2
    have h1 : (wa v ov).val = v.val + ov.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (wa c oc).val = c.val + oc.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg UScalar.val heq; rw [h1, h2] at hval; omega
  disj_ks := fun b hb hks => by
    rcases hb with ⟨v, hv, o, ho, ho8, rfl⟩
    have hvH := W.col.vh v hv
    have hf1 := J.sys.ent.heap.fits v _ hvH; simp only [HKind.bits] at hf1
    have hbv : (wa v o).val = v.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    rw [hbv] at hks
    have hko := J.ko.2 v 12 hvH
    have hksf := J.j.1.ksFit; unfold ksSizeA at hks hksf
    rcases hko with h1 | h2 | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩
    · omega
    · omega
    · -- `v + o ∈ [ksb, ksb + 223488)`, contradicting `W.ks`
      let off : U64 := ⟨BitVec.ofNat 64 (v.val + o.val - (L.ksb s).val)⟩
      have hoff_val : off.val = v.val + o.val - (L.ksb s).val := by
        change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have heq : wa (L.ksb s) off = wa v o := by
        apply UScalar.eq_of_val_eq
        rw [wa_valP, hbv, hoff_val, Nat.mod_eq_of_lt (by omega)]; omega
      exact W.ks (wa v o) ⟨v, hv, o, ho, ho8, rfl⟩ off (by omega) heq
    · omega
  disj_vs := fun b hb hvs => by
    have hvsr : VsR (L.ksb s) Pt b := by
      rcases hvs.vsR with ⟨p, hp, h⟩ | h
      · refine Or.inl ⟨p, W.sp p ?_, h⟩
        rcases hp with hp | hp | hp
        · exact Or.inl hp
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      · exact Or.inr h
    exact W.vr.vc b hvsr hb
  disj_ub := fun b hb => W.vu b hb

/-- Full `VcpuRelA` assembled from `JStage3A` + `J7UnpA` (all `#8b-C` fields discharged from record). -/
theorem JStage3A.vcpuRelA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv)
    (hCsN : ∀ c ∈ Z.Cs, c.val < n) :
    VcpuRelA (L := L) Z OS Ub s σ where
  core := J.j.2.1
  owner := fun v hv => by
    obtain ⟨x, hkx, -, -⟩ := J.j.2.1.obj v hv
    exact (J.vcSnap.snap v hv x hkx).2.2.2.2
  vppi := fun v hv x hkx => (J.vcSnap.snap v hv x hkx).2.1
  runOff := fun v hv x hkx => (J.vcSnap.snap v hv x hkx).2.2.1
  runOut := fun v hv x hkx => ⟨(J.vcSnap.snap v hv x hkx).2.2.2.1, J.vcSnap.mask v hv x hkx⟩
  regs := fun v hv x hkx i hi => (J.vcSnap.snap v hv x hkx).1 i hi
  bind_v2t := fun v hv _ ht hne =>
    ⟨(J.vcRun.vtcb v hv).resolve_left (ht ▸ hne) |> fun h => ht ▸ h, ht ▸ J.vcBack v hv (ht ▸ hne)⟩
  bind_t2v := fun t ht _ hv hne =>
    ⟨(J.vcRun.tcb t ht).resolve_left (hv ▸ hne) |> fun h => hv ▸ h, hv ▸ J.vcSym1 t ht (hv ▸ hne)⟩
  run_v2c := fun v hv _ hc hne =>
    ⟨(J.vcRun.vcpu v hv).resolve_left (hc ▸ hne) |> fun h => hc ▸ h, hc ▸ J.vcSym2 v hv (hc ▸ hne)⟩
  run_c2v := fun c hc _ hv hne =>
    ⟨(J.vcRun.run c hc).resolve_left (hv ▸ hne) |> fun h => hv ▸ h, hv ▸ J.runBack c hc (hv ▸ hne)⟩
  run_state := J.runVcpu
  bind_run_disj := J.vcRun.disj
  idle_no_vcpu := J.idleNoVcpuA hCsN
  live := J.vcpuLiveCapA
  arch := J.curVcpuNone
  place := J.vcPlacedA W

/-! ### Plan B `hpin`-compatible front-end & decode bridge -/

/-- Exact Plan B `FrontPinA` equation bundle (7 fields), so wiring to Plan B is a 1-line projection. -/
structure VcpuFrontPinA (th : TypedHeapA) (σ : State Unit) (slot : U64) (mi : MessageInfo) (sl : CslotPtr)
    (c : Fl4SpecA64.Cap) (excaps : List (Fl4SpecA64.Cap × CslotPtr)) (buffer : Option ObjRef)
    (args : List Fl4SpecA64.Data) : Prop where
  hmi : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False)
  hslot : slot = cslotAddrA sl
  habs : AbsSlotA th sl
  hcap : getCap (Z := Unit) sl σ = ({(c, σ)}, False)
  hbuf : lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False)
  hex : (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False)
  hargs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)

/-- Exact Plan B `DecPinA` equation shape (membership in `fl4DecodeInvocation`). -/
def VcpuDecPinA (calling : Bool) (th : TypedHeapA) (σ : State Unit) (slot : U64) (oper : Fl4Invocation) : Prop :=
  ∃ mi sl c excaps buffer args, VcpuFrontPinA th σ slot mi sl c excaps buffer args ∧
    ∀ cptr : CapRef, (.ok oper, σ) ∈
      ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args cptr sl c excaps buffer).run σ).1

/-- Lift `fl4ArchDecodeInvocation` `.ok inv` on `.vcpuCap` to `fl4DecodeInvocation` membership. -/
theorem fl4DecodeInvocation_vcpu_of_archA {calling : Bool} {lbl : Fl4SpecA64.Data}
    {args : List Fl4SpecA64.Data} {cptr : CapRef} {sl : CslotPtr} {v : ObjRef}
    {excaps : List (Fl4SpecA64.Cap × CslotPtr)} {buffer : Option ObjRef}
    {σ : State Unit} {inv : Fl4ArchInvocation}
    (h : (fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf lbl) args cptr sl (.vcpuCap v) excaps).run σ =
      ({(.ok inv, σ)}, False)) :
    (.ok (.invokeArchObject inv), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) calling false lbl args cptr sl
        (.archObjectCap (.vcpuCap v)) excaps buffer).run σ).1 := by
  unfold fl4DecodeInvocation NonDetE.liftME
  change (Except.ok (Fl4Invocation.invokeArchObject inv), σ) ∈
    (((fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf lbl) args cptr sl (.vcpuCap v) excaps).run >>= _) σ).1
  rw [nd_bind_oneSc h]
  exact Set.mem_singleton _

/-! ### `JSyscallA → VcpuDecCtxA` and `JStage3A` helper lemmas -/

/-- `TreeA` at `OS` from `JStage3A` (`J5A`). -/
theorem JStage3A.treeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    TreeA st OS Z.G.chains Z.G.par s :=
  J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)

/-- Every `SlotWA Z.th y` is an `IsSlotA Z.th y`. -/
theorem JStage3A.slotWA_isSlotA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : U64} (hy : SlotWA Z.th y) : IsSlotA Z.th y := by
  rcases hy with h | ⟨p, r, hp, idx, hl, rfl⟩
  · exact h
  · obtain ⟨e, hb, -⟩ := cn_slotV J.sr.place hp hl
    exact ⟨p, Or.inl ⟨r, hp, blvA idx, hb, e⟩⟩

/-- Every `VcPage Z.V b` is off `ExtFootE Z.X Z.Y Z.T2`. -/
theorem JStage3A.vcOffExtA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (_J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv) :
    ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b := by
  intro b hb hext
  have hword : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → ¬ VcPage Z.V (peAF p i) := by
    intro p hp i hi hvc
    have hvsr : VsR (L.ksb s) Pt (peAF p i) :=
      Or.inl ⟨p, W.sp p hp, core.num.U64.wrapping_mul i 8#u64,
        by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩
    exact W.vr.vc _ hvsr hvc
  cases hext with
  | s2lo r i hr hi => exact hword r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi hb
  | s2hi r i hr hi => exact hword _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi hb
  | s2pt t i ht hi => exact hword t (Or.inr (Or.inr (Or.inl ht))) i hi hb
  | wl0 y hy => exact hword y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp) hb
  | wlo y i hy hi => exact hword y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega) hb

/-- Every `VcPage Z.V b` misses every `SlotWA Z.th y` (4 words). -/
theorem JStage3A.vcOffSlotWA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv) :
    ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64 :=
  fun b hb y hy => (J.vcPlacedA W).disj_os b hb y (J.j5.2.1 y (J.slotWA_isSlotA hy))

/-- Every word in `FootA Z s` is 8-byte aligned. -/
theorem JStage3A.footAlignedA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv) :
    ∀ b, FootA (L := L) Z s b → Aligned b := by
  intro b hb
  have hpl := J.vcPlacedA W
  cases hb with
  | slot y _ hy hw =>
    have hyal := hpl.al_os y (J.j5.2.1 y (J.slotWA_isSlotA hy))
    rcases hw with rfl | rfl | rfl | rfl
    · exact hyal
    · exact aligned_wa hyal 8#u64 (by decide)
    · exact aligned_wa hyal 16#u64 (by decide)
    · exact aligned_wa hyal 24#u64 (by decide)
  | nslot _ hna =>
    have hscAl : ∀ c ∈ Z.C, Aligned c := fun c hc => by
      have hcH : c ∈ H.scs := J.scs ▸ hc
      obtain ⟨z, hz⟩ := hcH
      have hmin := J.sys.ent.heap.scmin c z hz
      have hal := J.sys.ent.heap.align c (.sc z) hz; change c.val % 2 ^ z = 0 at hal
      have h8div : 8 ∣ 2 ^ z := ⟨2 ^ (z - 3), by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega⟩
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8div (Nat.dvd_iff_mod_eq_zero.mpr hal))
    cases hna with
    | node c _ _ ho =>
      rcases ho with rfl | rfl | rfl | rfl
      · exact hpl.node_al c _ (by unfold layout.node.CUR_THREAD; decide)
      · exact hpl.node_al c _ (by unfold layout.node.IDLE_THREAD; decide)
      · exact hpl.node_al c _ (by unfold layout.node.CUR_SC; decide)
      · exact hpl.node_al c _ (by unfold layout.node.IDLE_SC; decide)
    | cur _ ho =>
      rcases ho with rfl | rfl
      · exact hpl.node_al (L.cpu s) _ (by unfold layout.node.SCHED_ACTION; decide)
      · exact hpl.node_al (L.cpu s) _ (by unfold layout.node.CUR_TIME; decide)
    | tcb t _ ht ho =>
      have hta := hpl.al_t t ht
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · rw [stA_eq_wa]; exact aligned_wa hta 3328#u64 (by decide)
      · exact aligned_wa hta _ (by decide)
      · exact aligned_wa hta _ (by decide)
      · exact aligned_wa hta 3664#u64 (by decide)
      · exact aligned_wa hta _ (by decide)
    | sc c hc => exact aligned_wa (hscAl c hc) 24#u64 (by decide)
    | vcpu v _ hv hw =>
      rcases hw with rfl | rfl
      · exact hpl.vc_al hv
      · exact aligned_wa (hpl.vc_al hv) 24#u64 (by decide)
    | irq i hi =>
      have hval := irqWordA_val J.j.1.ksFit hi
      have hks8 : (L.ksb s).val % 8 = 0 := hpl.al_ksb
      change (irqWordA (L.ksb s) i).val % 8 = 0
      rw [hval]; omega
    | cur2 _ ho =>
      rcases ho with rfl | rfl
      · exact hpl.node_al (L.cpu s) _ (by unfold layout.node.CONSUMED; decide)
      · exact hpl.node_al (L.cpu s) _ (by unfold layout.node.REPROGRAM; decide)
    | glob _ ho =>
      rcases ho with rfl | rfl
      · exact aligned_wa hpl.al_ksb 8#u64 (by decide)
      · exact aligned_wa hpl.al_ksb 16#u64 (by decide)
    | tcb2 t _ ht ho =>
      have hta := hpl.al_t t ht
      rcases ho with rfl | rfl
      · exact aligned_wa hta _ (by decide)
      · exact aligned_wa hta _ (by decide)
    | sc2 c hc => exact aligned_wa (hscAl c hc) 72#u64 (by decide)
    | vs _ hvs =>
      have hvsr : VsR (L.ksb s) Pt b := by
        rcases hvs.vsR with ⟨p, hp, h⟩ | h
        · refine Or.inl ⟨p, W.sp p ?_, h⟩
          rcases hp with hp | hp | hp
          · exact Or.inl hp
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
        · exact Or.inr h
      exact W.vr.al b hvsr
    | ext _ hext =>
      have hword : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → Aligned (peAF p i) := fun p hp i hi =>
        W.vr.al _ (Or.inl ⟨p, W.sp p hp, core.num.U64.wrapping_mul i 8#u64,
          by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩)
      cases hext with
      | s2lo r i hr hi => exact hword r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi
      | s2hi r i hr hi => exact hword _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi
      | s2pt t i ht hi => exact hword t (Or.inr (Or.inr (Or.inl ht))) i hi
      | wl0 y hy => exact hword y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp)
      | wlo y i hy hi => exact hword y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega)

/-- Assemble `VcpuDecCtxA` from `JSyscallA` + `J7UnpA` + `[P]/[S]` stall (no `Vcpu8bCA`). -/
theorem JSyscallA.vcpuDecCtxA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat} {vc : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : fl4A64Platform.numNodes = 1) (hvc : vc ∈ Z.V) :
    VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc where
  E := J.toJEntA
  hV := J.toJStage3A.vcpuRelA W hCsN
  hTr := J.toJStage3A.treeA
  hvc := hvc
  hExt := J.toJStage3A.vcOffExtA W
  hSw := J.toJStage3A.vcOffSlotWA W
  hfa := J.toJStage3A.footAlignedA W
  hsub := J.j5.2.1
  hIdleT := J.j.1.idleT
  hCurNoRun := by
    by_contra hne
    exact J.toJStage3EntryA.curNotVmA (J.runVcpu _ J.sr.curT hne)
  hStallT := fun hne =>
    (J.toJStage3A.toTA J.sact J.noSwitch).stall_singleA hCs h1 ((J.vcRun.vtcb vc hvc).resolve_left hne)
  hStallC := fun hne =>
    (J.toJStage3A.toTA J.sact J.noSwitch).stall_singleA hCs h1 ((J.vcRun.vcpu vc hvc).resolve_left hne)

/-! ### Record-level post lifters (`JStage3A` after non-link VCPU reg/IRQ writes) -/

private structure VcNlEqA (Z : XSetsA) (H : Heap) (OS : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (s s' : S) (σ σ' : Fl4SpecA64.State Unit) (vc : U64) : Prop where
  hk : L.ksb s' = L.ksb s
  hc : L.cpu s' = L.cpu s
  khOther : ∀ p, p ≠ specPtr vc → σ'.kheap p = σ.kheap p
  khNe : ∀ p o, σ.kheap p = some o → (∀ xv, o ≠ .archObj (.vcpu xv)) → σ'.kheap p = some o
  khBack : ∀ p o, σ'.kheap p = some o → (∀ xv, o ≠ .archObj (.vcpu xv)) → σ.kheap p = some o
  specCap : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl
  os : OSKeep st OS s s'
  capE : ∀ y ∈ OS, capA st s' y = capA st s y
  tcb : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa t o) = L.mem s (wa t o)
  heapObj : ∀ p k, H p = some k → (∀ b, k ≠ .other b) →
    ∀ o : U64, o.val < 2 ^ k.bits → o.val % 8 = 0 → 8 ∣ 2 ^ k.bits →
    L.mem s' (wa p o) = L.mem s (wa p o)
  buf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 → L.mem s' (bufW bp.1 k) = L.mem s (bufW bp.1 k)
  vcLink : ∀ u ∈ Z.V, L.mem s' u = L.mem s u ∧ L.mem s' (wa u 24#u64) = L.mem s (wa u 24#u64)
  node : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
    L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)
  ks : ∀ o : U64, o.val < ksSizeA → o.val % 8 = 0 → L.mem s' (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o)

private theorem vcNl_sqSrA {ar : machine.Arch A} {nA : U64}
    {s' : S} {vc : U64} {v' : Fl4SpecA64.Vcpu}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv)
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64))
    (Eq : VcNlEqA (st := st) Z H OS Bf s s' σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) vc) :
    SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R ∧
    SchedSRA st Z m κ s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    PoolOff st H Z.Cs OS s' := by
  set σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v'))
  have hCurW : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [Eq.hc, nodeAt_ksb Eq.hk]
    exact Eq.node _ J.j.1.sch.cpuCs layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide)
      (by unfold layout.node.CUR_THREAD; decide)
  have hsq' : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    have hsq := J.sq
    have hsb : ∀ y ∈ H.tcbs, L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (blockA y) = L.mem s (blockA y) :=
      fun y hy => ⟨by rw [stA_eq_wa]; exact Eq.tcb y (J.tcbs ▸ hy) 3328#u64 (by decide) (by decide),
        by rw [blockA_eq]; exact Eq.tcb y (J.tcbs ▸ hy) _ (by decide) (by decide)⟩
    have hact : L.actionW s' = L.actionW s := by
      unfold LawfulStore.actionW; rw [Eq.hc, nodeAt_ksb Eq.hk]
      exact Eq.node _ J.j.1.sch.cpuCs _ (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide)
    obtain ⟨E0, EQ, w1, w2, w5, w3, w4, w6⟩ := hsq.eps
    have ew : ∀ e ∈ E0, L.mem s' (epHeadA e) = L.mem s (epHeadA e) ∧ L.mem s' (epTSA e) = L.mem s (epTSA e) := fun e he => by
      rcases (w6.2.2.1 e).1 he with heH | heH
      · exact ⟨by unfold epHeadA layout.ep.HEAD; exact Eq.heapObj e .ep heH (fun _ h => by cases h) 0#u64 (by decide) (by decide) (by decide),
          by unfold epTSA layout.ep.TAIL_STATE; exact Eq.heapObj e .ep heH (fun _ h => by cases h) 8#u64 (by decide) (by decide) (by decide)⟩
      · exact ⟨by unfold epHeadA layout.ep.HEAD; exact Eq.heapObj e .ntfn heH (fun _ h => by cases h) 0#u64 (by decide) (by decide) (by decide),
          by unfold epTSA layout.ep.TAIL_STATE; exact Eq.heapObj e .ntfn heH (fun _ h => by cases h) 8#u64 (by decide) (by decide) (by decide)⟩
    refine inv_of_agree hsq Eq.hk Eq.hc
      (fun y hy => ⟨by rw [nextA_eq']; exact Eq.tcb y (J.tcbs ▸ hy) _ (by decide) (by decide),
        by rw [prevA_eq']; exact Eq.tcb y (J.tcbs ▸ hy) _ (by decide) (by decide)⟩)
      (fun c hc' o h1 h2 _ => Eq.node c hc' o h1 h2)
      (fun y hy => by unfold inqA; exact Eq.tcb y (J.tcbs ▸ hy) _ (by decide) (by decide))
      (fun y hy => by unfold affA; exact Eq.tcb y (J.tcbs ▸ hy) _ (by decide) (by decide))
      (fun y hy => Or.inl (by unfold prioA; exact Eq.tcb y (J.tcbs ▸ hy) _ (by decide) (by decide)))
      (by rw [hact]; exact hsq.action) hsb
      (by rw [hact]; intro haT; rw [(hsb _ haT).1]; exact hsq.actOK haT)
      ⟨E0, EQ,
        fun e he => by
          obtain ⟨hE, hEN, hq⟩ := w1 e he
          have eq : L.epQ s' e = L.epQ s e := by simp only [LawfulStore.epQ, (ew e he).1, (ew e he).2]
          refine ⟨hE, ⟨fun c hc' => by simp only [LawfulStore.nodeBase, Eq.hk]; exact hEN.1 c hc', by rw [Eq.hk]; exact hEN.2⟩, ?_⟩
          rw [eq]
          exact ⟨hq.nodup, hq.mem, hq.head, hq.last, hq.seg.congr fun y hy =>
            ⟨by rw [prevA_eq']; exact Eq.tcb y (J.tcbs ▸ hq.mem y hy) _ (by decide) (by decide),
             by rw [nextA_eq']; exact Eq.tcb y (J.tcbs ▸ hq.mem y hy) _ (by decide) (by decide)⟩⟩,
        w2, w5,
        fun e he y hy => by rw [(hsb y ((w1 e he).2.2.mem y hy)).1, (hsb y ((w1 e he).2.2.mem y hy)).2]; exact w3 e he y hy,
        fun y hy hyX hb => by rw [(hsb y hy).1] at hb; rw [(hsb y hy).2]; exact w4 y hy hyX hb,
        w6.agree (fun y hy => Or.inl hy) (fun y hy _ _ => hsb y hy) (fun _ _ _ hy => hy)
          (fun e he y hy => (hsb y ((w1 e he).2.2.mem y hy)).1)
          (fun e he _ => by simp only [LawfulStore.epState, (ew e he).2])
          (fun e he h0 => Or.inl ⟨h0, by simp only [LawfulStore.epState, (ew e he).2]⟩)⟩
      (by change L.curW s' ∈ H.tcbs; rw [hCurW]; exact hsq.curT)
      (by
        change L.idleW s' ∈ H.tcbs
        unfold LawfulStore.idleW; rw [Eq.hc, nodeAt_ksb Eq.hk]
        rw [Eq.node _ J.j.1.sch.cpuCs layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
          (by unfold layout.node.IDLE_THREAD; decide)]
        exact hsq.idleT)
  have hSr' : SchedSRA st Z m κ s' σ' := by
    have hcore' : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R := by
      have h0 := J.sr.core
      have haff : ∀ t ∈ Z.T, L.mem s' (affA t) = L.mem s (affA t) := fun t ht => by
        unfold affA; exact Eq.tcb t ht _ (by decide) (by decide)
      have hprio : ∀ t ∈ Z.T, L.mem s' (prioA t) = L.mem s (prioA t) := fun t ht => by
        unfold prioA; exact Eq.tcb t ht _ (by decide) (by decide)
      have hinq : ∀ t ∈ Z.T, L.mem s' (inqA t) = L.mem s (inqA t) := fun t ht => by
        unfold inqA; exact Eq.tcb t ht _ (by decide) (by decide)
      refine ⟨J.tcbs ▸ hsq'.tcbs, fun c hc' => J.tcbs ▸ hsq'.nodes c hc',
        fun t ht => by rw [haff t ht]; exact h0.aff t ht,
        fun t ht => by rw [hprio t ht]; exact h0.prio t ht,
        fun c hc' => J.tcbs ▸ hsq'.ready c hc',
        fun c hc' => J.tcbs ▸ hsq'.release c hc',
        fun c hc' p hp t ht => by
          have htT : t ∈ Z.T := ((h0.ready c hc').1.rel p hp).mem t ht
          rw [haff t htT, hprio t htT]; exact h0.inQ c hc' p hp t ht,
        fun c hc' t ht => by
          have htT : t ∈ Z.T := (h0.release c hc').mem t ht
          rw [haff t htT]; exact h0.inR c hc' t ht,
        fun t ht => by rw [hinq t ht, haff t ht, hprio t ht]; exact h0.queued t ht,
        fun t ht => by rw [hinq t ht, haff t ht]; exact h0.released t ht,
        fun t ht => by rw [haff t ht, hprio t ht]; exact h0.excl t ht⟩
    have hinv' : ScInvA m σ' :=
      ⟨fun p y k h => J.sr.inv.refills p y k (Eq.khBack _ _ h (fun _ e => by cases e)),
       fun p y k h => J.sr.inv.rr p y k (Eq.khBack _ _ h (fun _ e => by cases e)),
       fun q x h => J.sr.inv.ntfnIdle q x (Eq.khBack _ _ h (fun _ e => by cases e)),
       fun q x h => J.sr.inv.ntfnIdleOf q x (Eq.khBack _ _ h (fun _ e => by cases e)),
       fun u hu => let ⟨x, p, y, k, h1, h2, h3, h4⟩ := J.sr.inv.relSc u hu
         ⟨x, p, y, k, Eq.khNe _ _ h1 (fun _ e => by cases e), h2, Eq.khNe _ _ h3 (fun _ e => by cases e), h4⟩,
       J.sr.inv.sorted.imp_of_mem fun {a b} ha hb h => by
         have hrt : ∀ u ∈ σ.releaseQueue, specRtA σ' u = specRtA σ u := fun u hu => by
           obtain ⟨x, p, y, k, h1, h2, h3, h4⟩ := J.sr.inv.relSc u hu
           have hne := J.sinv.rpos p y k h3 h4
           rw [specRtA_of (Eq.khNe _ _ h1 (fun _ e => by cases e)) h2 (Eq.khNe _ _ h3 (fun _ e => by cases e)) hne,
             specRtA_of h1 h2 h3 hne]
         rwa [hrt a ha, hrt b hb],
       fun u x p hx hsc => let ⟨y, k, h1, h2⟩ := J.sr.inv.back u x p (Eq.khBack _ _ hx (fun _ e => by cases e)) hsc
         ⟨y, k, Eq.khNe _ _ h1 (fun _ e => by cases e), h2⟩,
       fun u x p hx hsc hi => J.sr.inv.tcbScNotIdle u x p (Eq.khBack _ _ hx (fun _ e => by cases e)) hsc hi⟩
    have hrun' : RunQA σ' :=
      ⟨fun d p t ht => let ⟨x, hx, hs⟩ := J.sr.run.1 d p t ht; ⟨x, Eq.khNe _ _ hx (fun _ e => by cases e), hs⟩,
       fun t ht => let ⟨x, hx, hs⟩ := J.sr.run.2 t ht; ⟨x, Eq.khNe _ _ hx (fun _ e => by cases e), hs⟩⟩
    have hrd' : RdA σ' := fun u x hx hin x' scp y k hx' hsc hkp hact hnrel =>
      J.sr.rd u x (Eq.khBack _ _ hx (fun _ e => by cases e)) hin x' scp y k
        (Eq.khBack _ _ hx' (fun _ e => by cases e)) hsc (Eq.khBack _ _ hkp (fun _ e => by cases e)) hact hnrel
    exact J.sr.rebuild (Q' := Z.Q) Eq.hk Eq.hc
      (fun c hc' o ho h8 _ => Eq.node c hc' o (by omega) h8)
      (fun K hK => Eq.ks K (by rcases hK with rfl | rfl <;> unfold ksSizeA <;> decide) (by rcases hK with rfl | rfl <;> decide))
      (fun t ht K hK => Eq.tcb t ht K (by rcases hK with rfl | rfl | rfl | rfl <;> decide) (by rcases hK with rfl | rfl | rfl | rfl <;> decide))
      (fun a hal ha => by
        obtain ⟨c, hc', x, k, hkx, h1, h2⟩ := ha
        have hcH : c ∈ H.scs := J.scs ▸ hc'
        obtain ⟨z, hz⟩ := hcH
        have hbits : H.scBits c = z := by unfold Heap.scBits; rw [hz]
        have h2' : a.val < c.val + 2 ^ z := lt_of_lt_of_le h2
          (by rw [← hbits]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (J.scSize c hc' x k hkx).1) _)
        have hfit := J.sys.ent.heap.fits c (.sc z) hz; simp only [HKind.bits] at hfit
        exact hw.mem_eq hal fun ⟨⟨u, hu, ou, hou, _, heq⟩, _⟩ => by
          have huH := W.col.vh u hu
          have hne : u ≠ c := fun e => by rw [e, hz] at huH; cases huH
          have hd := J.sys.ent.heap.disj u _ c (.sc z) huH hz hne
          have huf := J.sys.ent.heap.fits u _ huH
          have h12 : (2 ^ (HKind.other 12).bits : Nat) = 4096 := by decide
          have hscz : (HKind.sc z).bits = z := rfl
          rw [h12, hscz] at hd; rw [h12] at huf
          have hv : (wa u ou).val = u.val + ou.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
          have he := congrArg UScalar.val heq; rw [hv] at he; rcases hd with hd | hd <;> omega)
      (fun c hc' => by
        obtain ⟨x, k, hx, -⟩ := J.sr.scr.sc c hc'
        rw [Eq.khNe _ _ hx (fun _ e => by cases e), hx])
      (fun t ht x hx => ⟨x, Eq.khNe _ _ hx (fun _ e => by cases e), rfl, rfl, rfl⟩)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [Eq.node _ J.j.1.sch.cpuCs _ (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide)]; exact J.sr.sch.act)
      J.sr.actOn hrd' hinv' hcore' J.sr.rest.rq J.sr.rest.rqDom rfl hrun'
  have hPool' : PoolOff st H Z.Cs OS s' := PoolOff.ofTab Eq.hk (fun i => by
    rw [Eq.hk]
    have v := AtOff.v i
    exact Eq.ks (AtOff i) (by unfold ksSizeA; omega) (by omega)) J.poolOff
  exact ⟨hsq', hSr', hPool'⟩

private theorem vcNl_ipcA {ar : machine.Arch A} {nA : U64}
    {s' : S} {vc : U64} {v' : Fl4SpecA64.Vcpu}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (Eq : VcNlEqA (st := st) Z H OS Bf s s' σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) vc) :
    EpStateRel Z.T E Rp Bf (L.mem s') (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    NtfnStateRel N Z.T (L.mem s') (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    ReplyStackRelA (L.mem s') Rp Z.C (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) (scNameA m) stack ∧
    BufCover st Z.T Bf s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    McpRelA Z.T m (L.mem s') (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    YieldRelA Z.T Z.C m (L.mem s') (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) := by
  have hRepW : ∀ r ∈ Rp, L.mem s' (rPrevA r) = L.mem s (rPrevA r) ∧ L.mem s' (rNextA r) = L.mem s (rNextA r) := fun r hr => by
    have hrH : H r = some .reply := J.utIpc.reply r hr
    exact ⟨by unfold rPrevA layout.reply.PREV; exact Eq.heapObj r .reply hrH (fun _ h => by cases h) 8#u64 (by decide) (by decide) (by decide),
      by unfold rNextA layout.reply.NEXT; exact Eq.heapObj r .reply hrH (fun _ h => by cases h) 16#u64 (by decide) (by decide) (by decide)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      { ep := fun e he => by
          obtain ⟨x, hx, hrel⟩ := J.ep.ep e he
          have hepH : H e = some .ep := J.utIpc.ep e he
          exact ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h),
            hrel.frame
              (by unfold epHeadA layout.ep.HEAD; exact Eq.heapObj e .ep hepH (fun _ h => by cases h) 0#u64 (by decide) (by decide) (by decide))
              (by unfold epTSA layout.ep.TAIL_STATE; exact Eq.heapObj e .ep hepH (fun _ h => by cases h) 8#u64 (by decide) (by decide) (by decide))
              fun y hy _ => ⟨by rw [stA_eq_wa]; exact Eq.tcb y hy 3328#u64 (by decide) (by decide),
                by unfold tBlockA; exact Eq.tcb y hy _ (by decide) (by decide),
                ⟨by unfold prevA; exact Eq.tcb y hy _ (by decide) (by decide),
                 by unfold nextA; exact Eq.tcb y hy _ (by decide) (by decide)⟩⟩⟩
        reply := fun r hr => by
          obtain ⟨x, hx, hrt⟩ := J.ep.reply r hr
          have hrH : H r = some .reply := J.utIpc.reply r hr
          exact ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h), by
            unfold Endp.rTcbA layout.reply.TCB at hrt ⊢
            rw [Eq.heapObj r .reply hrH (fun _ h => by cases h) 0#u64 (by decide) (by decide) (by decide)]
            exact hrt⟩
        tcb := fun t ht => by
          obtain ⟨x, hx, hrel⟩ := J.ep.tcb t ht
          refine ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h),
            ⟨by rw [stA_eq_wa, Eq.tcb t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact hrel.st,
             fun e he => by unfold tBlockA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.blk e he,
             fun e d hd => by
               unfold tBadgeA tFlagsA
               rw [Eq.tcb t ht _ (by decide) (by decide), Eq.tcb t ht _ (by decide) (by decide)]
               exact hrel.send e d hd,
             fun e r d hd => by unfold tReplyA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.recv e r d hd,
             fun r hr => by unfold tReplyA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.reply r hr,
             fun r => by
               have hi := regIdxA_lt r
               have hwa2 : wa (wa t layout.tcb.REGS) (core.num.U64.wrapping_mul (regIdxA r) 8#u64) =
                   wa t (wa layout.tcb.REGS (core.num.U64.wrapping_mul (regIdxA r) 8#u64)) :=
                 u64_eq_of_bv_eq (BitVec.add_assoc _ _ _)
               have hmul : (core.num.U64.wrapping_mul (regIdxA r) 8#u64).val = (regIdxA r).val * 8 := by
                 rw [core.num.U64.wrapping_mul_val_eq]
                 have h8v : (8#u64 : U64).val = 8 := rfl; rw [h8v]
                 exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
               have hadd : (wa layout.tcb.REGS (core.num.U64.wrapping_mul (regIdxA r) 8#u64)).val =
                   256 + (regIdxA r).val * 8 := by
                 rw [wa_valP, hmul]
                 have h256 : (layout.tcb.REGS : U64).val = 256 := by unfold layout.tcb.REGS; rfl
                 rw [h256]; exact Nat.mod_eq_of_lt (by omega)
               unfold Endp.regA; rw [hwa2, Eq.tcb t ht _ (by omega) (by omega), ← hwa2]
               exact hrel.regs r,
             by unfold prioA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.prio,
             by unfold tFaultA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.fault0,
             by unfold tFaultA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.faultT,
             by unfold tBoundA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.bound,
             by
               have hfr := hrel.faultR
               unfold Endp.FaultRel at hfr ⊢
               unfold tFaultA Endp.tFw0A Endp.tFw1A Endp.tFw2A Endp.tLfA Endp.tLf0A Endp.tLf1A at hfr ⊢
               rw [Eq.tcb t ht _ (by decide) (by decide), Eq.tcb t ht _ (by decide) (by decide),
                   Eq.tcb t ht _ (by decide) (by decide), Eq.tcb t ht _ (by decide) (by decide),
                   Eq.tcb t ht _ (by decide) (by decide), Eq.tcb t ht _ (by decide) (by decide),
                   Eq.tcb t ht _ (by decide) (by decide)]
               exact hfr⟩⟩
        buf := fun bp hbp k hk' => by rw [Eq.buf bp hbp k hk']; exact J.ep.buf bp hbp k hk' }
  · exact
      { ntfn := fun p hp => by
          obtain ⟨x, hx, hrel⟩ := J.ntfn.ntfn p hp
          have hnH : H p = some .ntfn := J.utIpc.ntfn p hp
          exact ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h),
            hrel.frame
              ⟨by rw [Notif.epHeadA_eq]; exact Eq.heapObj p .ntfn hnH (fun _ h => by cases h) 0#u64 (by decide) (by decide) (by decide),
               by rw [epTSA_eq]; exact Eq.heapObj p .ntfn hnH (fun _ h => by cases h) 8#u64 (by decide) (by decide) (by decide),
               by rw [nBadgeA_eq]; exact Eq.heapObj p .ntfn hnH (fun _ h => by cases h) 16#u64 (by decide) (by decide) (by decide),
               by rw [nBoundA_eq]; exact Eq.heapObj p .ntfn hnH (fun _ h => by cases h) 24#u64 (by decide) (by decide) (by decide),
               by rw [nScA_eq]; exact Eq.heapObj p .ntfn hnH (fun _ h => by cases h) 32#u64 (by decide) (by decide) (by decide)⟩
              fun y hy _ => ⟨by rw [stA_eq_wa]; exact Eq.tcb y hy 3328#u64 (by decide) (by decide),
                by unfold tBlockA; exact Eq.tcb y hy _ (by decide) (by decide),
                ⟨by rw [prevA_eq']; exact Eq.tcb y hy _ (by decide) (by decide),
                 by rw [nextA_eq']; exact Eq.tcb y hy _ (by decide) (by decide)⟩⟩⟩
        tcb := fun t ht => by
          obtain ⟨x, hx, hrel⟩ := J.ntfn.tcb t ht
          exact ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h),
            ⟨by rw [stA_eq_wa, Eq.tcb t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact hrel.st,
             fun n hn => by unfold tBlockA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.blk n hn,
             by
               have hwa2 : badgeRegA t = wa t (wa layout.tcb.REGS (core.num.U64.wrapping_mul layout.reg.BADGE 8#u64)) :=
                 u64_eq_of_bv_eq (BitVec.add_assoc _ _ _)
               have hbg : wa layout.tcb.REGS (core.num.U64.wrapping_mul layout.reg.BADGE 8#u64) = 256#u64 := by
                 unfold layout.tcb.REGS layout.reg.BADGE layout.reg.X0; rfl
               rw [hwa2, hbg, Eq.tcb t ht 256#u64 (by decide) (by decide), ← hbg, ← hwa2]; exact hrel.badge,
             by unfold prioA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hrel.prio⟩⟩ }
  · exact
      ⟨fun c hc' => by
          obtain ⟨⟨y, k, hy, eq⟩, hmem, hnd, hw'⟩ := J.reply.stackRel c hc'
          refine ⟨⟨y, k, Eq.khNe _ _ hy (fun _ h => by cases h), eq⟩, hmem, hnd, fun i hi => ?_⟩
          have hri : (stack c)[i] ∈ Rp := hmem _ (List.getElem_mem hi)
          rw [(hRepW _ hri).1, (hRepW _ hri).2]; exact hw' i hi,
       J.reply.unique,
       fun r hr x hx => J.reply.owner r hr x (Eq.khBack _ _ hx (fun _ h => by cases h)),
       fun r hr hdet => by
          obtain ⟨hb, hn, hp⟩ := J.reply.detached r hr hdet
          rw [(hRepW r hr).1, (hRepW r hr).2]
          exact ⟨hb, fun hne => let ⟨h1, h2, h3⟩ := hn hne; ⟨h1, h2, by rw [(hRepW _ h1).1]; exact h3⟩,
            fun hne => let ⟨h1, h2, h3⟩ := hp hne; ⟨h1, h2, by rw [(hRepW _ h1).2]; exact h3⟩⟩⟩
  · intro t ht x' b sb w0 hx' hib hlu
    have hx := Eq.khBack _ _ hx' (fun _ h => by cases h)
    have hsl : sbWordA t ∈ OS := by
      have h1 : sbWordA t = slotAddrA (specPtr t) (BitVec.ofNat 64 2) := by
        rw [slotAddrA_sp]; unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE
        apply UScalar.eq_of_val_eq; rw [wa_valP]
        have h2m : (core.num.U64.wrapping_mul 2#u64 32#u64).val = 64 := by decide
        have h2b : (2#64 * 32#64 : BitVec 64).toNat = 64 := by decide
        rw [h2m]; change (t.val + 64) % _ = (t.bv + 2#64 * 32#64).toNat
        rw [BitVec.toNat_add, h2b]; rfl
      exact J.j5.2.1 _ (h1 ▸ ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by decide, rfl⟩⟩)
    have hlu0 : msg.lookup_ipc_buffer st s b t = ok w0 := by
      unfold msg.lookup_ipc_buffer at hlu ⊢
      have hcap : obj.Slot.cap st (wa t (core.num.U64.wrapping_mul 2#u64 layout.cte.SIZE)) s' =
          obj.Slot.cap st (wa t (core.num.U64.wrapping_mul 2#u64 layout.cte.SIZE)) s := by
        have hsb : wa t (core.num.U64.wrapping_mul 2#u64 layout.cte.SIZE) = sbWordA t := by
          unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl
        rw [hsb]; unfold obj.Slot.cap
        rw [L.read_pair_eq, L.read_pair_eq, (Eq.os _ hsl).1, (Eq.os _ hsl).2.1]
      have hipc : L.mem s' (wa t 3512#u64) = L.mem s (wa t 3512#u64) :=
        Eq.tcb t ht 3512#u64 (by decide) (by decide)
      have h184 : layout.tcb.F + 184#u64 = ok 3512#u64 := by unfold layout.tcb.F; rfl
      simpa only [obj.Tcb.slot, layout.tcb.SLOT_BUFFER, obj.Tcb.ipc_buffer, layout.tcb.IPC_BUFFER,
        lift, bind_ok, L.read_eq, h184, hipc, hcap] using hlu
    exact J.bufCover t ht x' b sb w0 hx hib hlu0
  · intro t ht
    obtain ⟨x, hx, hm, hfl⟩ := J.mcp t ht
    exact ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h),
      by unfold mcpA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hm,
      fun hni => by
        have hf := hfl hni; unfold FlagsOkA flagsA at hf ⊢
        rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hf⟩
  · exact
      { tcb := fun t ht => by
          obtain ⟨x, hx, hy⟩ := J.yieldRel.tcb t ht
          exact ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h), by unfold yieldA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hy⟩
        toSc := fun t ht hne => by
          unfold yieldA at hne ⊢
          rw [Eq.tcb t ht _ (by decide) (by decide)] at hne ⊢
          obtain ⟨hc', y, n, hy, hfy⟩ := J.yieldRel.toSc t ht hne
          exact ⟨hc', y, n, Eq.khNe _ _ hy (fun _ h => by cases h), hfy⟩
        frm := fun c hc' y n hy p hp => by
          obtain ⟨t, ht, htp, hyt⟩ := J.yieldRel.frm c hc' y n (Eq.khBack _ _ hy (fun _ h => by cases h)) p hp
          exact ⟨t, ht, htp, by unfold yieldA; rw [Eq.tcb t ht _ (by decide) (by decide)]; exact hyt⟩ }

private theorem vcNl_sinvA {ar : machine.Arch A} {nA : U64}
    {s' : S} {vc : U64} {v v' : Fl4SpecA64.Vcpu}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (hvt : v'.vcpuTcb = v.vcpuTcb)
    (Eq : VcNlEqA (st := st) Z H OS Bf s s' σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) vc) :
    SInvXA (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) m n ∧
    DeadExtA st Z OS Rp stack s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    SpecFreeA st OS s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) ∧
    SIdleA (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) m n ∧
    SchedValidA (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) := by
  set σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v'))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have CF := CurFactsA.back (σ := σ) (σ' := σ') ⟨J.sinv.zc, J.sinv.rlsRun, J.sinv.curScReady⟩
      (fun _ h => h) rfl rfl rfl
      (fun t x' hx => ⟨x', Eq.khBack _ _ hx (fun _ h => by cases h), rfl⟩)
      (fun t x hx _ => ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h), id⟩)
      (fun y k hy => ⟨y, Eq.khBack _ _ hy (fun _ h => by cases h), fun a => ⟨a, id⟩⟩)
    exact
      { mc := J.sinv.mc, view := J.sinv.view
        zc := CF.1, rlsRun := CF.2.1, curScReady := CF.2.2
        faultSt := fun p y hy f => J.sinv.faultSt p y (Eq.khBack _ _ hy (fun _ h => by cases h)) f
        curTcb := let ⟨x, hx⟩ := J.sinv.curTcb; ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h)⟩
        idleTcb := let ⟨x, hx, hs⟩ := J.sinv.idleTcb; ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h), hs⟩
        onlyIdle := fun t x hx hs => J.sinv.onlyIdle t x (Eq.khBack _ _ hx (fun _ h => by cases h)) hs
        idleSc := let ⟨x, y, k, h1, h2, h3, h4⟩ := J.sinv.idleSc
          ⟨x, y, k, Eq.khNe _ _ h1 (fun _ h => by cases h), h2, Eq.khNe _ _ h3 (fun _ h => by cases h), h4⟩
        curSc := let ⟨y, k, hy⟩ := J.sinv.curSc; ⟨y, k, Eq.khNe _ _ hy (fun _ h => by cases h)⟩
        ctQ := J.sinv.ctQ, idleQ := J.sinv.idleQ
        rq := fun d p q hq => let ⟨x, hx, hs⟩ := J.sinv.rq d p q hq; ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h), hs⟩
        rls := fun q hq => let ⟨x, hx⟩ := J.sinv.rls q hq; ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h)⟩
        rpos := fun p y k hy ha => J.sinv.rpos p y k (Eq.khBack _ _ hy (fun _ h => by cases h)) ha
        irqN :=
          { node :=
              ⟨⟨J.sinv.irqN.node.1.1, fun irq hi =>
                  let ⟨cs, hcs, hwf⟩ := J.sinv.irqN.node.1.2 irq hi
                  ⟨cs, Eq.khNe _ _ hcs (fun _ h => by cases h), hwf⟩⟩,
               fun irq hi nc ⟨cs, hcs, hwf⟩ =>
                 J.sinv.irqN.node.2 irq hi nc ⟨cs, Eq.khBack _ _ hcs (fun _ h => by cases h), hwf⟩⟩
            slot := fun irq hi o b a ho hcap => by
              cases o with
              | archObj ao =>
                cases ao with
                | vcpu _ => simp [capOf] at hcap
                | _ => exact J.sinv.irqN.slot irq hi _ b a (Eq.khBack _ _ ho (fun _ h => by cases h)) hcap
              | _ => exact J.sinv.irqN.slot irq hi _ b a (Eq.khBack _ _ ho (fun _ h => by cases h)) hcap
            ref := fun p o b a ho hcap => by
              cases o with
              | archObj ao =>
                cases ao with
                | vcpu _ => simp [capOf] at hcap
                | _ => exact J.sinv.irqN.ref p _ b a (Eq.khBack _ _ ho (fun _ h => by cases h)) hcap
              | _ => exact J.sinv.irqN.ref p _ b a (Eq.khBack _ _ ho (fun _ h => by cases h)) hcap } }
  · exact
      { vcpu := fun u hu hdead x hx => by
          have hdead0 : DeadA st OS .vcpu s u := fun y hy hnm => hdead y hy (by rwa [Eq.capE y hy])
          by_cases e : u = vc
          · subst e; unfold σ' updKSc at hx; simp [Function.update] at hx; cases hx
            rw [hvt]; exact J.deadExt.vcpu u hu hdead0 v hkv
          · exact J.deadExt.vcpu u hu hdead0 x (by rwa [Eq.khOther _ (fun h => e (specPtr_inj h))] at hx)
        reply := fun r hr hdead => J.deadExt.reply r hr (fun y hy hnm => hdead y hy (by rwa [Eq.capE y hy]))
        asid := fun i p h hdead => J.deadExt.asid i p h (fun y hy hnm => hdead y hy (by rwa [Eq.capE y hy]))
        tvcpu := fun t ht hdead => by
          rw [Eq.tcb t ht 3664#u64 (by decide) (by decide)]
          exact J.deadExt.tvcpu t ht (fun y hy hnm => hdead y hy (by rwa [Eq.capE y hy]))
        vcDeadRun := fun u hu hdead => by
          rw [(Eq.vcLink u hu).2]
          exact J.deadExt.vcDeadRun u hu (fun y hy hnm => hdead y hy (by rwa [Eq.capE y hy]))
        replyTcb := fun r hr hdead x hx =>
          J.deadExt.replyTcb r hr (fun y hy hnm => hdead y hy (by rwa [Eq.capE y hy])) x
            (Eq.khBack _ _ hx (fun _ h => by cases h)) }
  · exact
      { heap := fun p hf => by
          obtain ⟨u, hu, q, b, fi, d, hc', hd, h1, h2⟩ := hf
          have h0 := J.specFree.heap p ⟨u, hu, q, b, fi, d, (Eq.capE u hu).symm.trans hc', hd, h1, h2⟩
          by_cases e : specPtr p = specPtr vc
          · rw [e, hkv] at h0; cases h0
          · rw [Eq.khOther _ e]; exact h0
        cdt := fun x y h p ⟨u, hu, q, b, fi, d, hc', hd, h1, h2⟩ =>
          J.specFree.cdt x y h p ⟨u, hu, q, b, fi, d, (Eq.capE u hu).symm.trans hc', hd, h1, h2⟩
        orig := fun x h p ⟨u, hu, q, b, fi, d, hc', hd, h1, h2⟩ =>
          J.specFree.orig x h p ⟨u, hu, q, b, fi, d, (Eq.capE u hu).symm.trans hc', hd, h1, h2⟩ }
  · exact
      { f3 := fun c hc' => let ⟨x, hx, hs⟩ := J.sidle.f3 c hc'; ⟨x, Eq.khNe _ _ hx (fun _ e => by cases e), hs⟩
        f4 := fun y k hy => J.sidle.f4 y k (Eq.khBack _ _ hy (fun _ e => by cases e))
        f5 := fun p y k hy => J.sidle.f5 p y k (Eq.khBack _ _ hy (fun _ e => by cases e))
        f6 := J.sidle.f6.of_eq Eq.specCap
        f7 := fun y k hy => J.sidle.f7 y k (Eq.khBack _ _ hy (fun _ e => by cases e))
        idleSlot := fun c hc' => by
          have h0 := J.sidle.idleSlot c hc'
          obtain ⟨x, hx, -⟩ := J.sidle.f3 c hc'
          unfold vtCapA at h0 ⊢; rw [Eq.khNe _ _ hx (fun _ e => by cases e)]; rwa [hx] at h0
        idleBound := fun c hc' => by
          have h0 := J.sidle.idleBound c hc'
          obtain ⟨x, hx, -⟩ := J.sidle.f3 c hc'
          unfold vcpuOfA at h0 ⊢; rw [Eq.khNe _ _ hx (fun _ e => by cases e)]; rwa [hx] at h0 }
  · exact J.schedValid.congr rfl rfl rfl rfl rfl rfl
      (fun p y k hy => Eq.khNe _ _ hy (fun _ e => by cases e))
      (fun t x hx => ⟨x, Eq.khNe _ _ hx (fun _ e => by cases e), rfl⟩)
      (fun t x hx => ⟨x, Eq.khBack _ _ hx (fun _ e => by cases e), rfl, rfl⟩)

private theorem vcNl_eq_heap {ar : machine.Arch A} {nA : U64}
    {s' : S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv)
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64)) :
    ∀ p k, H p = some k → (∀ b, k ≠ .other b) →
      ∀ o : U64, o.val < 2 ^ k.bits → o.val % 8 = 0 → 8 ∣ 2 ^ k.bits →
      L.mem s' (wa p o) = L.mem s (wa p o) := by
  intro p k hp hno o ho ho8 h8d
  have hal := J.sys.ent.heap.align p k hp
  have hpa : Aligned p := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8d (Nat.dvd_iff_mod_eq_zero.mpr hal))
  have hfit := J.sys.ent.heap.fits p k hp
  refine hw.mem_eq (aligned_wa hpa o ho8) fun ⟨⟨u, hu, ou, hou, _, heq⟩, _⟩ => ?_
  have huH := W.col.vh u hu
  have hne : u ≠ p := fun e => by rw [e, hp] at huH; cases huH; exact hno 12 rfl
  have hd := J.sys.ent.heap.disj u _ p k huH hp hne
  have huf := J.sys.ent.heap.fits u _ huH
  have h12 : (2 ^ (HKind.other 12).bits : Nat) = 4096 := by decide
  rw [h12] at hd huf
  have h1 : (wa u ou).val = u.val + ou.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (wa p o).val = p.val + o.val := by
    have hpo : p.val + o.val < 2 ^ 64 := by omega
    rw [wa_valP]; exact Nat.mod_eq_of_lt hpo
  have hv := congrArg UScalar.val heq; rw [h1, h2] at hv; rcases hd with hd | hd <;> omega

private theorem vcNl_eq_kh {vc : U64} {v v' : Fl4SpecA64.Vcpu}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v))) :
    let σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v'))
    (∀ p, p ≠ specPtr vc → σ'.kheap p = σ.kheap p) ∧
    (∀ p o, σ.kheap p = some o → (∀ xv, o ≠ .archObj (.vcpu xv)) → σ'.kheap p = some o) ∧
    (∀ p o, σ'.kheap p = some o → (∀ xv, o ≠ .archObj (.vcpu xv)) → σ.kheap p = some o) ∧
    (∀ sl, specCapAtA σ' sl = specCapAtA σ sl) := by
  have hKhOther : ∀ p, p ≠ specPtr vc → (updKSc σ (specPtr vc) (.archObj (.vcpu v'))).kheap p = σ.kheap p :=
    fun p hp => by rw [updKSc_kheap]; exact Function.update_of_ne hp _ _
  refine ⟨hKhOther, fun p o hp hnv => ?_, fun p o hp hnv => ?_, fun sl => ?_⟩
  · by_cases e : p = specPtr vc
    · subst e; rw [hkv] at hp; cases hp; exact absurd rfl (hnv v)
    · rw [hKhOther p e]; exact hp
  · by_cases e : p = specPtr vc
    · subst e; rw [updKSc_kheap, Function.update_self] at hp; cases hp; exact absurd rfl (hnv v')
    · rwa [hKhOther p e] at hp
  · unfold specCapAtA
    by_cases e : sl.1 = specPtr vc
    · rw [e, updKSc_kheap, Function.update_self, hkv]
    · rw [hKhOther sl.1 e]

private theorem vcNl_eq_os {s' : S} {Ub : Set U64}
    (hpl : VcPlacedA Z OS Ub (L.ksb s))
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64)) :
    OSKeep st OS s s' ∧ (∀ y ∈ OS, capA st s' y = capA st s y) := by
  have hOS : OSKeep st OS s s' := fun y hy => by
    have hyal := hpl.al_os y hy
    refine ⟨hw.mem_eq hyal fun h => (hpl.disj_os _ h.1 y hy).1 rfl,
      hw.mem_eq (aligned_wa hyal 8#u64 (by decide)) fun h => (hpl.disj_os _ h.1 y hy).2.1 rfl,
      hw.mem_eq (aligned_wa hyal 16#u64 (by decide)) fun h => (hpl.disj_os _ h.1 y hy).2.2.1 rfl,
      hw.mem_eq (aligned_wa hyal 24#u64 (by decide)) fun h => (hpl.disj_os _ h.1 y hy).2.2.2 rfl⟩
  exact ⟨hOS, fun y hy => by unfold capA; rw [(hOS y hy).1, (hOS y hy).2.1]⟩

private theorem vcNl_eq_ks {s' : S} {Ub : Set U64}
    (hpl : VcPlacedA Z OS Ub (L.ksb s))
    (hksf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs128 : ∀ c ∈ Z.Cs, c.val < 128)
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64)) :
    (∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)) ∧
    (∀ o : U64, o.val < ksSizeA → o.val % 8 = 0 → L.mem s' (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o)) :=
  ⟨fun c hc' o ho ho8 => hw.mem_eq (hpl.node_al c o ho8) fun h =>
      hpl.disj_ks _ h.1 (by have hcv := hCs128 c hc'; have hv := nodeAt_valSc hksf hcv ho; unfold ksSizeA; omega),
   fun o ho ho8 => hw.mem_eq (aligned_wa hpl.al_ksb o ho8) fun h =>
      hpl.disj_ks _ h.1 (by
        have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        rw [hv]; omega)⟩

private theorem vcNl_eqA {ar : machine.Arch A} {nA : U64}
    {s' : S} {vc : U64} {v v' : Fl4SpecA64.Vcpu}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv)
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64)) :
    VcNlEqA (st := st) Z H OS Bf s s' σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) vc := by
  have hpl := J.vcPlacedA W
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
    obtain ⟨n0, -, hn128, hcn⟩ := J.j.1.csN
    intro c hc'; have := (hcn c).1 hc'; omega
  obtain ⟨hKhOther, hKhNe, hKhBack, hSpecCap⟩ := vcNl_eq_kh (v' := v') hkv
  obtain ⟨hOS, hCapE⟩ := vcNl_eq_os hpl hw
  obtain ⟨hNode, hKs⟩ := vcNl_eq_ks hpl J.j.1.ksFit hCs128 hw
  exact
    { hk := hw.1, hc := hw.2.1, khOther := hKhOther, khNe := hKhNe, khBack := hKhBack, specCap := hSpecCap
      os := hOS, capE := hCapE
      tcb := fun t ht o ho ho8 => hw.mem_eq (aligned_wa (hpl.al_t t ht) o ho8) fun ⟨⟨u, hu, ou, hou, _, heq⟩, _⟩ =>
        hpl.disj_tcb u hu t ht ou o hou ho heq.symm
      heapObj := vcNl_eq_heap J W hw
      buf := fun bp hbp k hk' =>
        hw.mem_eq (J.iplaced.e.balign _ ⟨bp, hbp, k, hk', rfl⟩) fun ⟨⟨u, hu, ou, hou, hou8, heq⟩, _⟩ =>
          J.bufOff.vcw _ ⟨bp, hbp, k, hk', rfl⟩ u hu ou hou hou8 heq
      vcLink := fun u hu => ⟨hw.mem_eq (hpl.vc_al hu) fun h => (h.2 u hu).1 rfl,
        hw.mem_eq (aligned_wa (hpl.vc_al hu) 24#u64 (by decide)) fun h => (h.2 u hu).2 rfl⟩
      node := hNode, ks := hKs }

private theorem vcNl_unmPtA {ar : machine.Arch A} {nA : U64}
    {s' : S} {vc : U64} {v' : Fl4SpecA64.Vcpu}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64))
    (Eq : VcNlEqA (st := st) Z H OS Bf s s' σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) vc) :
    UnmPtSpecA st Z m OS s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) := by
  obtain ⟨Pt0, _, vr0, -, -, -, -, -, -, link, -, -⟩ := J.j7
  have hPageWord : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → L.mem s' (peAF p i) = L.mem s (peAF p i) :=
    fun p hp i hi =>
      have hvsr : VsR (L.ksb s) Pt0 (peAF p i) :=
        Or.inl ⟨p, link p hp, core.num.U64.wrapping_mul i 8#u64, by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩
      hw.mem_eq (vr0.al _ hvsr) fun h => vr0.vc _ hvsr h.1
  exact
    { pt := fun u hu p asid va h => by
        have h0 := (Eq.capE u hu).symm.trans h
        have U1 := J.unmPt.pt u hu p asid va h0
        obtain ⟨tb, h1, h2, h3⟩ := U1.spec
        exact ⟨fun i hi => by rw [hPageWord p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inl ⟨_, _, _, h0⟩⟩))))))) i hi]; exact U1.inv i hi,
          ⟨tb, Eq.khNe _ _ h1 (fun _ e => by cases e), h2, h3⟩,
          ⟨fun i hi h => U1.off.mem i hi (footA_schedA Eq.hk Eq.hc h), U1.off.obj⟩⟩
      vs := fun u hu p asid h => by
        have h0 := (Eq.capE u hu).symm.trans h
        have U1 := J.unmPt.vs u hu p asid h0
        obtain ⟨tb, h1, h2, h3⟩ := U1.spec
        exact ⟨fun i hi => by rw [hPageWord p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inl ⟨_, _, h0⟩)⟩))))))) i hi]; exact U1.inv i hi,
          ⟨tb, Eq.khNe _ _ h1 (fun _ e => by cases e), h2, h3⟩,
          ⟨fun i hi h => U1.off.mem i hi (footA_schedA Eq.hk Eq.hc h), U1.off.obj⟩⟩
      s2 := fun u hu p asid va h => by
        have h0 := (Eq.capE u hu).symm.trans h
        have U1 := J.unmPt.s2 u hu p asid va h0
        obtain ⟨es, h1, h2⟩ := U1.spec
        refine ⟨fun i hi => ?_, ⟨es, Eq.khNe _ _ h1 (fun _ e => by cases e), h2⟩⟩
        by_cases hlo : i.val < 512
        · rw [hPageWord p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨asid, va, h0⟩))⟩))))))) i hlo]
          exact U1.inv i hi
        · obtain ⟨j, hj, e⟩ := peAF_hiA p i (by omega) hi
          rw [e, hPageWord _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, asid, va, h0, rfl⟩)))⟩))))))) j hj, ← e]
          exact U1.inv i hi
      hv := fun u hu p asid h => by
        have h0 := (Eq.capE u hu).symm.trans h
        have U1 := J.unmPt.hv u hu p asid h0
        obtain ⟨l1, h1, h2⟩ := U1.spec
        exact ⟨fun i hi => by
          rw [hPageWord _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, asid, h0, rfl⟩)))⟩))))))) i hi]
          exact U1.inv i hi,
          ⟨l1, Eq.khNe _ _ h1 (fun _ e => by cases e), h2⟩⟩ }

/-- Lift `JStage3A` across a pure non-link VCPU word write (`AckVPPI`, `WriteReg`, `InjectIRQ`):
memory only changes at `VcPage Z.V` words off `v+0` and `v+24`; spec only updates `kheap (specPtr vc)`
with another `.vcpu v'` keeping `vcpuTcb` and `vcpuExt`; `SysL`/`SymL`/`BXI`/`UserOK`/`J7A` come
from `JSyscallA.decodeFinA`. -/
theorem JStage3A.of_vcpuNonLinkWrA {ar : machine.Arch A} {nA : U64}
    {s' : S} {a' : A} {Ac' : Set U64} {vc : U64} {v v' : Fl4SpecA64.Vcpu}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvc : vc ∈ Z.V)
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (hvt : v'.vcpuTcb = v.vcpuTcb) (hrc : v'.vcpuExt.runCaller = v.vcpuExt.runCaller)
    (hw : WritesIn st s s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64))
    (har : AR a' Z.hw)
    (hsnap : VcpuStateSnapA Z.V (L.mem s') (updKSc σ (specPtr vc) (.archObj (.vcpu v'))))
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (bxi' : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (us' : UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7' : J7A st (J7R2A st ar nA) Z H OS s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) m) :
    JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) m := by
  set σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v'))
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have hpl := J.vcPlacedA W
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
    obtain ⟨n0, -, hn128, hcn⟩ := J.j.1.csN
    intro c hc'; have := (hcn c).1 hc'; omega
  have hcpu128 : (L.cpu s).val < 128 := hCs128 _ J.j.1.sch.cpuCs
  have Eq := vcNl_eqA (v' := v') J W hkv hw
  obtain ⟨Pt1, _, vr1, -, -, -, -, -, -, -, hut0⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb => by
    have hvsr : VsR (L.ksb s) Pt1 b := by
      rcases hb with ⟨p, hp, h⟩ | h
      · exact Or.inl ⟨p, hut0 Pp Tb Lv J.sys.ent.vs hp, h⟩
      · exact Or.inr h
    exact hw.mem_eq (vr1.al b hvsr) fun h => vr1.vc b hvsr h.1
  have hJ1 : JAtZAX (L := L) AR Z s a' σ m := ⟨{ J.j.1 with ar := har }, J.j.2⟩
  obtain ⟨hJ', -, -⟩ := vcpuNonLinkWr_frameA hJ1 J.treeA hpl hCs128 hcpu128
    (J.vcOffExtA W) (J.vcOffSlotWA W) (J.footAlignedA W) hw (fun b hb => hb)
    hvc hkv hvt hrc J.j5.2.1
  have ⟨vsTy', utVsEq⟩ := utVsPt_keepA J.sys.ent.vs Eq.hk hUtVs
  have ent' : EntryInvA3 st H Z.Cs OS U Ac' Pp Tb Lv s' :=
    ⟨J.sys.ent.heap, bxi', J.sys.ent.os, us', vsTy', by rw [Eq.hk]; exact J.sys.ent.ksw⟩
  obtain ⟨hsq', hSr', hPool'⟩ := vcNl_sqSrA J W hw Eq
  obtain ⟨hEp', hNtfn', hRep', hBufCov', hMcp', hYield'⟩ := vcNl_ipcA J Eq
  obtain ⟨hSinv', hDead', hFree', hSidle', hValid'⟩ := vcNl_sinvA J hkv hvt Eq
  have hUnmPt' := vcNl_unmPtA J hw Eq
  have hIdleAll' : IdleAllA st ia ie Z.Cs m s' :=
    ⟨fun c hc' => by
        rw [nodeAt_ksb Eq.hk, Eq.node c hc' layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
          (by unfold layout.node.IDLE_THREAD; decide)]
        exact J.idleAll.tcb c hc',
     fun c hc' => by
        rw [nodeAt_ksb Eq.hk, Eq.node c hc' layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide)
          (by unfold layout.node.IDLE_SC; decide)]
        exact J.idleAll.sc c hc',
     J.idleAll.spec⟩
  have hTr := J.treeA
  have hJ5' : J5A st Z H OS s' σ' m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 Eq.os, IrqRunA.keepO hTr.lk J.j5.1.2.1 Eq.os,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 Eq.os Eq.hk (fun i hi => by
        have hval := irqWordA_val J.j.1.ksFit hi
        have hks8 : (L.ksb s).val % 8 = 0 := hpl.al_ksb
        change L.mem s' (irqWordA (L.ksb s) i) = L.mem s (irqWordA (L.ksb s) i)
        exact hw.mem_eq (by change (irqWordA (L.ksb s) i).val % 8 = 0; rw [hval]; omega) fun h =>
          hpl.disj_ks _ h.1 (by rw [hval]; unfold ksSizeA; omega))⟩,
     J.j5.2.1, fun y hy hn => by rw [Eq.capE y hy]; exact J.j5.2.2 y hy hn⟩
  exact
    { sys := ⟨ent', sysl⟩, j := hJ', tcbs := J.tcbs, scs := J.scs
      sq := hsq', ap := Eq.hk ▸ J.ap, pp := J.pp, s1 := J.s1
      ko := by rw [Eq.hk]; exact J.ko
      ptH := J.ptH, tabInj := J.tabInj, poolOff := hPool'
      objAlloc := ObjAllocA.keep (Z := Z) J.objAlloc Eq.os
      idleAnchor := IdleAnchorOffA.keep J.idleAnchor Eq.os
      vsVc := by rw [Eq.hk]; exact J.vsVc
      sr := hSr'
      scCov := fun p x n h => J.scCov p x n (Eq.khBack _ _ h (fun _ e => by cases e))
      scSize := fun c hc' x k hx => J.scSize c hc' x k (Eq.khBack _ _ hx (fun _ h => by cases h))
      ep := hEp', ntfn := hNtfn', reply := hRep', bufCover := hBufCov'
      bufNative := fun t ht => by
        have h0 := J.bufNative t ht
        rwa [capAtA_eq, Eq.capE _ (J.j5.2.1 _ ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by decide, rfl⟩⟩), ← capAtA_eq]
      iplaced := J.iplaced, ipcPlace := J.ipcPlace
      idleNoFault := fun c hc' => let ⟨x, hx, hf⟩ := J.idleNoFault c hc'; ⟨x, Eq.khNe _ _ hx (fun _ h => by cases h), hf⟩
      mcp := hMcp', yieldRel := hYield', sinv := hSinv'
      setsInH := J.setsInH, utIpc := J.utIpc, ipcTh := J.ipcTh
      deadExt := hDead', specFree := hFree'
      utBlk := fun u hu q b fi d h => J.utBlk u hu q b fi d ((Eq.capE u hu).symm.trans h)
      unmPt := hUnmPt'
      tabS1 := fun q hq => ⟨fun i hi h => (J.tabS1 q hq).mem i hi (footA_schedA Eq.hk Eq.hc h), (J.tabS1 q hq).obj⟩
      tabExt := ⟨fun q hq i hi h => J.tabExt.mem q hq i hi (footA_schedA (Z := extZA Z) Eq.hk Eq.hc h), J.tabExt.obj⟩
      specZero := fun p ⟨u, hu, q, b, fi, d, hc', hd, h1, h2⟩ =>
        J.specZero p ⟨u, hu, q, b, fi, d, (Eq.capE u hu).symm.trans hc', hd, h1, h2⟩
      origLive := J.origLive
      nullOrig := fun sl h => J.nullOrig sl (by rwa [Eq.specCap] at h)
      thPos := J.thPos
      frBase := J.frBase.keepA Eq.capE
      devFr := J.devFr.keepA Eq.capE (fun p dev pg h => Eq.khNe _ _ h (fun _ e => by cases e))
      finCov := J.finCov.keepA
        (fun q r cs h => Eq.khBack _ _ h (fun _ e => by cases e))
        (fun q x h => ⟨x, Eq.khBack _ _ h (fun _ e => by cases e)⟩)
      idleAll := hIdleAll', ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := fun y hy p k hc' => by
        have hc0 := (Eq.capE y hy).symm.trans hc'
        rw [Eq.tcb p (J.tcbs ▸ J.zombieTcb y hy p k hc0) 3664#u64 (by decide) (by decide)]
        exact J.zombieNoVcpu y hy p k hc0
      zombieTcb := fun y hy p k hc' => J.zombieTcb y hy p k ((Eq.capE y hy).symm.trans hc')
      ipiZero := J.ipiZero.keepW Eq.hk Eq.hc fun o ho => by
        have h4 : o.val < 4288 ∧ o.val % 8 = 0 := by rcases ho with h | h <;> rw [h] <;> decide
        exact Eq.node _ J.sr.sch.cpuCs o h4.1 h4.2
      bufOff := J.bufOff.keepA Eq.hk rfl rfl rfl rfl rfl rfl rfl Eq.capE
      vsOk := by unfold UtVsOkA; rw [Eq.hk, utVsEq]; exact J.vsOk
      bufAl := fun t ht x hx => J.bufAl t ht x (Eq.khBack _ _ hx (fun _ e => by cases e))
      zombieBnd := J.zombieBnd.keepA Eq.capE
      devUtOff := J.devUtOff.keepA (Z := Z) Eq.capE Eq.hk (fun _ _ h => h) rfl
      sidle := hSidle', capTy := J.capTy.keepA Eq.capE, scCpu := J.scCpu, scNZ := J.scNZ
      vcRun :=
        { tcb := fun t ht => by rw [Eq.tcb t ht 3664#u64 (by decide) (by decide)]; exact J.vcRun.tcb t ht
          vcpu := fun u hu => by rw [(Eq.vcLink u hu).2]; exact J.vcRun.vcpu u hu
          vtcb := fun u hu => by rw [(Eq.vcLink u hu).1]; exact J.vcRun.vtcb u hu
          run := fun t ht => by unfold runVcpuA; rw [Eq.tcb t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.run t ht
          disj := fun t ht hne => by
            rw [Eq.tcb t ht 3664#u64 (by decide) (by decide)] at hne
            unfold runVcpuA; rw [Eq.tcb t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.disj t ht hne }
      vcSym1 := fun t ht hne => by
        rw [Eq.tcb t ht 3664#u64 (by decide) (by decide)] at hne ⊢
        rw [(Eq.vcLink _ ((J.vcRun.tcb t ht).resolve_left hne)).1]; exact J.vcSym1 t ht hne
      runVcpu := fun t ht hne => by
        unfold runVcpuA at hne; rw [Eq.tcb t ht 3672#u64 (by decide) (by decide)] at hne
        rw [stA_eq_wa, Eq.tcb t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact J.runVcpu t ht hne
      vcSym2 := fun u hu hne => by
        rw [(Eq.vcLink u hu).2] at hne ⊢
        unfold runVcpuA; rw [Eq.tcb _ ((J.vcRun.vcpu u hu).resolve_left hne) 3672#u64 (by decide) (by decide)]
        exact J.vcSym2 u hu hne
      blkQ := J.blkQ.keepA (fun t ht => Eq.tcb t ht 3336#u64 (by decide) (by decide))
        (fun t ht x hx => Or.inr ⟨x, Eq.khBack _ _ hx (fun _ e => by cases e), rfl⟩)
        (fun p y hy => Eq.khNe _ _ hy (fun _ e => by cases e))
        (fun p y hy => Eq.khNe _ _ hy (fun _ e => by cases e))
      heapWin := J.heapWin, coresAll := J.coresAll
      ptCapIn := fun y hy => by have := J.ptCapIn y hy; rwa [capAtA_eq, Eq.capE y (J.j5.2.1 y hy), ← capAtA_eq]
      symL := symL
      fhOK := fun t ht => by rw [Eq.capE _ (J.j5.2.1 _ (isSlot_fhA ((J.sr.thT t).2 ht)))]; exact J.fhOK t ht
      zwf := fun y hy p zt n hc' => J.zwf y hy p zt n ((Eq.capE y (J.j5.2.1 y hy)).symm.trans hc')
      schedValid := hValid', utWin := J.utWin.keepA Eq.capE
      devWin := fun u hu =>
        ⟨fun p sb fi h => (J.devWin u hu).1 p sb fi ((Eq.capE u hu).symm.trans h),
         fun p sz r m e a v h => (J.devWin u hu).2 p sz r m e a v ((Eq.capE u hu).symm.trans h)⟩
      vcBack := fun u hu hne => by
        rw [(Eq.vcLink u hu).1] at hne ⊢
        rw [Eq.tcb _ ((J.vcRun.vtcb u hu).resolve_left hne) 3664#u64 (by decide) (by decide)]; exact J.vcBack u hu hne
      runBack := fun t ht hne => by
        unfold runVcpuA at hne ⊢; rw [Eq.tcb t ht 3672#u64 (by decide) (by decide)] at hne ⊢
        have hvV := (J.vcRun.run t ht).resolve_left hne; unfold runVcpuA at hvV
        rw [(Eq.vcLink _ hvV).2]; exact J.runBack t ht hne
      vcSnap := hsnap, vcOS := J.vcOS
      userFr := J.userFr.keepA Eq.capE (fun p dev pg h => Eq.khNe _ _ h (fun _ e => by cases e))
      frTh := J.frTh.keepA Eq.capE fun _ _ e => e
      bfSpec := J.bfSpec, curVcpuNone := J.curVcpuNone
      ipcSorted := IpcSortedA.of_sub J.ipcSorted
        (fun t y hy => ⟨y, Eq.khBack _ _ hy (fun _ e => by cases e), rfl⟩)
        (fun p x hx => ⟨x, Eq.khBack _ _ hx (fun _ e => by cases e), List.Sublist.refl _⟩)
        (fun p x hx => ⟨x, Eq.khBack _ _ hx (fun _ e => by cases e), List.Sublist.refl _⟩)
      activeReplyScs := ActRepA.of_keep J.activeReplyScs
        (fun p y k hy => ⟨y, k, Eq.khBack _ _ hy (fun _ e => by cases e), fun h => ⟨h, id⟩⟩)
      bufVs := fun b hb => by rw [Eq.hk, utVsEq]; exact J.bufVs b hb
      domOK := J.domOK.keepS J.sr.toSchedSRN ⟨rfl, rfl, rfl, rfl⟩ Eq.hk Eq.hc fun b ha hb => by
        obtain ⟨o, ho, rfl⟩ := Sched.DomW.wa_exists J.j.1.ksFit hb
        have ho8 : o.val % 8 = 0 := by
          have hk8 := J.sr.toSchedSRN.ksb_al; have hb8 : (wa (L.ksb s) o).val % 8 = 0 := ha; rw [wa_valm] at hb8
          have hfit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.j.1.ksFit
          rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)] at hb8; omega
        exact Eq.ks o (by unfold ksSizeA; omega) ho8
      j5 := hJ5', j7 := j7' }

/-! ### `JStage3A` ↔ `JStage3TA` + `VcpuRec6A` glue and `UbFootDisjAtA` -/

/-- Project `VcpuRec6A` directly from `JStage3A`. -/
theorem JStage3A.vcpuRec6A
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    VcpuRec6A st Z OS Bf s σ :=
  ⟨J.vcSnap, J.vcSym1, J.vcSym2, J.vcBack, J.runBack, J.vcOS, J.sys.sysl.fo, J.userFr, J.frTh, J.bfSpec⟩

/-- Generic lift from `JStage3TA` + `SchedValidA` + `VcpuRec6A` back to `JStage3A` across any VCPU
operation preserving `OS` caps (`OSKeep`), with `SysL` and `SymL` supplied by `JSyscallA.decodeFinA`
or a step-specific frame lemma. -/
theorem JStage3TA.toJA_vcpuA
    {hw' : HwRootA} {s' : S} {a' : A} {σ' : Fl4SpecA64.State Unit}
    (J0 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (J' : JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m)
    (hSV' : SchedValidA σ')
    (R6' : VcpuRec6A st { Z with hw := hw' } OS Bf s' σ')
    (osk : OSKeep st OS s s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s') :
    JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m :=
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => osk.capA hy
  J'.toJA sysl R6'.vcSym1 R6'.vcSym2 J0.heapWin J0.coresAll
    (fun y hy => by have := J0.ptCapIn y hy; rwa [capAtA_eq, capE y (J0.j5.2.1 y hy), ← capAtA_eq])
    symL
    (fun t ht => by rw [capE _ (J0.j5.2.1 _ (isSlot_fhA ((J0.sr.thT t).2 ht)))]; exact J0.fhOK t ht)
    (fun y hy p zt n hc => J0.zwf y hy p zt n ((capE y (J0.j5.2.1 y hy)).symm.trans hc))
    hSV' (J0.utWin.keepA capE) (J0.devWin.keepA capE)
    R6'.vcBack R6'.runBack R6'.snap R6'.vcOS R6'.userFr R6'.frTh R6'.bfSpec

/-- Fixed-`ksb` placement side-conditions for user frames `Ub` and TCB user registers `[256, 3328)`.
Fixes the unsatisfiable universal `∀ ksb` quantifier in `UbFootDisjA` (`VcpuXferBaseA`) to the
state's actual kernel-state base `ksb`. -/
structure UbFootDisjAtA (Z : XSetsA) (OS Ub : Set U64) (ksb : U64) : Prop where
  al_os : ∀ y ∈ OS, Aligned y
  disj_slotW : ∀ b ∈ Ub, ∀ y, SlotWA Z.th y →
    b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64
  disj_vs : ∀ b ∈ Ub, ¬ VsFootA Z.Pp Z.S1 Z.Y ksb b
  disj_ext : ∀ b ∈ Ub, ¬ ExtFootE Z.X Z.Y Z.T2 b
  tcb_al : ∀ t ∈ Z.T, TcbAddr t
  tcb_offVs : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → ¬ VsFootA Z.Pp Z.S1 Z.Y ksb (wa t K)
  tcb_offExt : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → ¬ ExtFootE Z.X Z.Y Z.T2 (wa t K)
  tcb_offOs : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
    ∀ y ∈ OS, wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64
  tcb_offSc : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
    ∀ c ∈ Z.C, ∀ o : U64, o.val < 128 → wa t K ≠ wa c o

/-- **`UbFootDisjAtA`** derived from `JStage3A` + `J7UnpA` at `ksb := L.ksb s`. -/
theorem JStage3A.ubFootDisjA {ar : machine.Arch A} {nA : U64}
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv) :
    UbFootDisjAtA Z OS Ub (L.ksb s) := by
  have hVsIn : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → VsR (L.ksb s) Pt b := fun b hvs => by
    rcases hvs.vsR with ⟨p, hp, h⟩ | h
    · refine Or.inl ⟨p, W.sp p ?_, h⟩
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
    · exact Or.inr h
  have hExtIn : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → VsR (L.ksb s) Pt b := fun b hext => by
    have hword : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 →
        VsR (L.ksb s) Pt (wa p (core.num.U64.wrapping_mul i 8#u64)) := fun p hp i hi =>
      Or.inl ⟨p, W.sp p hp, core.num.U64.wrapping_mul i 8#u64,
        by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩
    cases hext with
    | s2lo r i hr hi => exact hword r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi
    | s2hi r i hr hi => exact hword _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi
    | s2pt t i ht hi => exact hword t (Or.inr (Or.inr (Or.inl ht))) i hi
    | wl0 y hy => exact hword y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp)
    | wlo y i hy hi => exact hword y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega)
  have hTcbOffOm : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa t K ∉ H.omega := fun t ht K hK1 hK2 hom => by
    have htH : H t = some .tcb := by have : t ∈ H.tcbs := J.tcbs ▸ ht; exact this
    have hft := J.sys.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
    have hKval : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨-, p, k, hp, hk, hin⟩ := hom
    have hne : t ≠ p := fun e => by
      rw [← e, htH] at hp; cases hp
      rcases hk with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, -⟩ <;> cases h
    have hd := J.sys.ent.heap.disj t .tcb p k htH hp hne
    have hlt := hin.2; have hle := hin.1; rw [hKval] at hle hlt
    change t.val + 4096 ≤ p.val ∨ p.val + 2 ^ k.bits ≤ t.val at hd; omega
  have hwa0 : ∀ y : U64, wa y 0#u64 = y := fun y => UScalar.eq_of_val_eq (by
    rw [wa_valP]; change (y.val + 0) % 2 ^ 64 = y.val; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt y.hBounds)
  refine
    { al_os := fun _ hy => J.sys.ent.os.al0 hy
      disj_slotW := fun b hb y hsw => by
        have hyOS := J.j5.2.1 y (J.slotWA_isSlotA hsw)
        have hyfit := J.sys.ent.os.fit y hyOS
        obtain ⟨u, hu, p, sz, r, mp, ept, a0, va, b0, hc, hbi, hlo, hhi⟩ := W.cc.uf b hb
        have hnos : ¬ InOS OS b := fun ⟨y', hy', h1, h2⟩ => by
          have := (J.sys.sysl.fo u hu p sz r mp ept a0 va hc b0 hbi).1 y' hy'; omega
        have hlt8 : (wa y 8#u64).val = y.val + 8 := by rw [wa_valP]; change (y.val + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        have hlt16 : (wa y 16#u64).val = y.val + 16 := by rw [wa_valP]; change (y.val + 16) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        have hlt24 : (wa y 24#u64).val = y.val + 24 := by rw [wa_valP]; change (y.val + 24) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        exact ⟨fun e => hnos ⟨y, hyOS, e ▸ le_refl _, by rw [e]; omega⟩,
          fun e => hnos ⟨y, hyOS, by rw [e, hlt8]; omega, by rw [e, hlt8]; omega⟩,
          fun e => hnos ⟨y, hyOS, by rw [e, hlt16]; omega, by rw [e, hlt16]; omega⟩,
          fun e => hnos ⟨y, hyOS, by rw [e, hlt24]; omega, by rw [e, hlt24]; omega⟩⟩
      disj_vs := fun b hb hvs => W.vr.ub b (hVsIn b hvs) hb
      disj_ext := fun b hb hext => W.vr.ub b (hExtIn b hext) hb
      tcb_al := fun t ht => J.sq.tcbs t (J.tcbs ▸ ht)
      tcb_offVs := fun t ht K hK1 hK2 hvs => hTcbOffOm t ht K hK1 hK2 (W.vr.om _ (hVsIn _ hvs))
      tcb_offExt := fun t ht K hK1 hK2 hext => hTcbOffOm t ht K hK1 hK2 (W.vr.om _ (hExtIn _ hext))
      tcb_offOs := fun t ht K hK1 hK2 y hy => by
        have htH : H t = some .tcb := by have : t ∈ H.tcbs := J.tcbs ▸ ht; exact this
        have hft := J.sys.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
        have hKval : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        have hslot := J.sys.ent.os.slot y hy
        have hne : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → wa t K ≠ wa y o := fun o ho1 ho8 e => by
          rcases hslot.2 o ho1 ho8 with ⟨t', ht', K', hK', e'⟩ | ⟨hom, -⟩
          · rw [← e] at e'
            have hft' := J.sys.ent.heap.fits t' .tcb ht'; change t'.val + 4096 ≤ 2 ^ 64 at hft'
            have hK'val : (wa t' K').val = t'.val + K'.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
            have hval := congrArg UScalar.val e'; rw [hKval, hK'val] at hval
            by_cases et : t = t'
            · subst et; omega
            · have hd := J.sys.ent.heap.disj t .tcb t' .tcb htH ht' et; simp only [HKind.bits] at hd; omega
          · exact hTcbOffOm t ht K hK1 hK2 (e ▸ hom)
        exact ⟨by simpa [hwa0] using hne 0#u64 (by decide) (by decide),
          hne 8#u64 (by decide) (by decide), hne 16#u64 (by decide) (by decide),
          hne 24#u64 (by decide) (by decide)⟩
      tcb_offSc := fun t ht K hK1 hK2 c hc o ho heq => by
        have htH : H t = some .tcb := by have : t ∈ H.tcbs := J.tcbs ▸ ht; exact this
        obtain ⟨k, hk⟩ : c ∈ H.scs := J.scs ▸ hc
        have hmin := J.sys.ent.heap.scmin c k hk
        have hpow : 128 ≤ 2 ^ k := by have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hmin; simpa using this
        have hne : t ≠ c := fun e => by rw [e, hk] at htH; cases htH
        have hd := J.sys.ent.heap.disj t .tcb c (.sc k) htH hk hne; simp only [HKind.bits] at hd
        have hf1 := J.sys.ent.heap.fits t .tcb htH; simp only [HKind.bits] at hf1
        have hf2 := J.sys.ent.heap.fits c (.sc k) hk; simp only [HKind.bits] at hf2
        have h1 : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (wa c o).val = c.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        have hval := congrArg UScalar.val heq; rw [h1, h2] at hval; omega }

end bridge

end
end Fl4ProofsA64.P3
