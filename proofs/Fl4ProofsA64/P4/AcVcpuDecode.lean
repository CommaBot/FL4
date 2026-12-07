/-
P4 (DESIGN.md §9), L3, AArch64: **the VCPU decoders' outcomes** — the decode side of `fl4PerformVcpuInv` and of l4v's
`performVcpuInvocation`.

* `okp`: the normal results of a decoder have a given shape (`OkP`, `AcShellArmsS3b`), by unfolding the do-block.
* `hvcpu_ok` / `hvset_ok`: every normal result of l4v's `decodeVcpuInvocation` / `decodeVcpuSetTcb` is an
  `.invokeVCPU _`, so `VsArchInvOk` of it is `True` (the hooks of `archInv_spec_vs`).
* `decodeFl4Vcpu*_shape`: FL4's decoders name the VCPU cap's VCPU (the perform steps of `AcVcpuInv` need only its owner).
New module.
-/
import Fl4ProofsA64.P4.AcArmWireS3b
import Fl4ProofsA64.P4.AcVcpuExit
import Fl4ProofsA64.P4.AcVsTop
import Fl4ProofsA64.P3.CnodeFrontA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

theorem OkP.throw {α : Type} {P : α → Prop} (e : SyscallError) : OkP P (NonDetE.throwError e : SEMonad Unit α) :=
  fun σ x hx b hb => by
    have : x = (Except.error e, σ) := hx
    rw [this] at hb
    cases hb

/-- Close an `OkP` goal about a decoder by unfolding binds, conditionals and matches. -/
macro "okp" : tactic => `(tactic|
  repeat' (first
    | exact OkP.throw _
    | exact OkP.returnOk _ ⟨_, rfl⟩
    | exact OkP.returnOk _ ⟨_, _, rfl⟩
    | exact OkP.returnOk _ ⟨_, _, _, _, _, rfl⟩
    | exact OkP.returnOk _ rfl
    | refine OkP.bind (fun _ => ?_)
    | split
    | intro _
    | dsimp only))

/-! ## l4v's VCPU decoders -/

theorem decodeVcpuInvocation_okp (label : Data) (args : List Data) (v : ObjRef) (ex : List (Cap × CslotPtr)) :
    OkP (fun i => ∃ iv, i = .invokeVCPU iv) (decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) := by
  unfold decodeVcpuInvocation decodeVcpuSetTcb decodeVcpuReadRegister decodeVcpuWriteRegister decodeVcpuInjectIrq
    decodeVcpuAckVppi rangeCheck archCheckIrq
  okp

theorem decodeVcpuSetTcb_okp (v : ObjRef) (ex : List (Cap × CslotPtr)) :
    OkP (fun i => ∃ iv, i = .invokeVCPU iv) (decodeVcpuSetTcb (.vcpuCap v) ex : SEMonad Unit ArchInvocation) := by
  unfold decodeVcpuSetTcb
  okp

/-- **`hvcpu`** of `archInv_spec_vs`. -/
theorem hvcpu_ok {label : Data} {args : List Data} {v : ObjRef} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ inv := by
  obtain ⟨iv, rfl⟩ := decodeVcpuInvocation_okp label args v ex σ _ h _ rfl
  trivial

/-- **`hvset`** of `archInv_spec_vs`. -/
theorem hvset_ok {v : ObjRef} {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (h : (Except.ok i, s') ∈ ((decodeVcpuSetTcb (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ i := by
  obtain ⟨iv, rfl⟩ := decodeVcpuSetTcb_okp v ex σ _ h _ rfl
  trivial

/-! ## FL4's VCPU decoders -/

theorem decodeFl4VcpuReadReg_okp (vc : ObjRef) (args : List Data) :
    OkP (fun i => ∃ f, i = .readReg vc f) (decodeFl4VcpuReadReg vc args : SEMonad Unit Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuReadReg
  okp

theorem decodeFl4VcpuWriteReg_okp (vc : ObjRef) (args : List Data) :
    OkP (fun i => ∃ f val, i = .writeReg vc f val) (decodeFl4VcpuWriteReg vc args : SEMonad Unit Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuWriteReg
  okp

theorem decodeFl4VcpuAckVppi_okp (vc : ObjRef) (args : List Data) :
    OkP (fun i => i = .ackVppi vc) (decodeFl4VcpuAckVppi vc args : SEMonad Unit Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuAckVppi
  okp

theorem decodeFl4VcpuInjectIrq_okp (vc : ObjRef) (args : List Data) :
    OkP (fun i => ∃ n lr, i = .injectIrq vc n lr) (decodeFl4VcpuInjectIrq vc args : SEMonad Unit Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuInjectIrq
  okp

/-! ## `ARMVCPURun` and the state transfers -/

theorem liftE_gets_eq {α : Type} {f : State Unit → α} {a : α} {s1 σ0 : State Unit}
    (h : (Except.ok a, s1) ∈ ((NonDetE.liftE (NonDet.gets f : SMonad Unit α) : NonDetE (State Unit) SyscallError α) σ0).1) :
    a = f σ0 ∧ s1 = σ0 := by
  obtain ⟨a', s', ha, e⟩ := liftE_mem h
  have e1 : (a', s') = (f σ0, σ0) := ha
  obtain ⟨he, hs⟩ := Prod.mk.inj e
  have := Prod.mk.inj e1
  exact ⟨(Except.ok.inj he).trans this.1, hs.trans this.2⟩

/-- **A decoded run**: the caller is the current thread. -/
theorem decodeVcpuRun_shape {vc : ObjRef} {args : List Data} {calling : Bool} {inv : Fl4VcpuInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuRun vc args calling : SEMonad Unit Fl4VcpuInvocation) σ).1) :
    ∃ frame offset inMask outMask vg, inv = .run vc σ.curThread frame offset inMask outMask vg := by
  unfold decodeVcpuRun at h
  obtain ⟨-, h1⟩ := bindE_unless h
  obtain ⟨-, h2⟩ := bindE_when h1
  obtain ⟨ct, s1, h3, h4⟩ := bindE_ok h2
  obtain ⟨hct, hs1⟩ := liftE_gets_eq h3
  rw [hs1] at h4
  dsimp only at h4
  obtain ⟨-, h5⟩ := bindE_when h4
  obtain ⟨-, h6⟩ := bindE_when h5
  obtain ⟨buf, s2, h7, h8⟩ := bindE_ok h6
  obtain ⟨frame, offset, inMask, outMask, vg, e⟩ :
      ∃ frame offset inMask outMask vg, inv = .run vc ct frame offset inMask outMask vg := by
    refine (?_ : OkP (fun i => ∃ frame offset inMask outMask vg, i = .run vc ct frame offset inMask outMask vg) _)
      s2 (Except.ok inv, s') h8 inv rfl
    okp
  exact ⟨frame, offset, inMask, outMask, vg, by rw [e, hct]⟩

theorem frameRightsDev_eq {c : Cap} {R : VMRights} {dev : Bool} (h : frameRightsDev c = some (R, dev)) :
    ∃ p sz md, c = .archObjectCap (.frameCap p R sz dev md) := by
  unfold frameRightsDev at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_, _, _, rfl⟩
  · cases h

theorem stateWindow_eq {c : Cap} {offset : Word} {f : ObjRef} (h : stateWindow c offset = some (some f)) :
    ∃ p R sz dev md, c = .archObjectCap (.frameCap p R sz dev md) ∧ f = p + offset ∧
      ¬ offset ≥ (1 : Word) <<< pageBitsForSize sz ∧ ¬ (1 : Word) <<< pageBitsForSize sz - offset < smSize := by
  unfold stateWindow at h
  split at h
  · rename_i p R sz dev md
    dsimp only at h
    split at h
    · cases h
    · rename_i hn
      obtain rfl := Option.some.inj (Option.some.inj h)
      refine ⟨p, R, sz, dev, md, rfl, rfl, fun h1 => hn (Or.inr (Or.inl h1)), fun h2 => hn (Or.inr (Or.inr h2))⟩
  · cases h

/-- **A decoded state transfer**: the window frame is the held frame cap's address plus the offset, within the page. -/
theorem decodeVcpuStateTransfer_shape {vc : ObjRef} {args : List Data} {ex : List (Cap × CslotPtr)} {toFrame : Bool}
    {inv : Fl4VcpuInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuStateTransfer vc args ex toFrame : SEMonad Unit Fl4VcpuInvocation) σ).1) :
    ∃ frame m vg sl p R sz dev md offset rest, ex = (.archObjectCap (.frameCap p R sz dev md), sl) :: rest ∧
      frame = p + offset ∧ ¬ offset ≥ (1 : Word) <<< pageBitsForSize sz ∧
      ¬ (1 : Word) <<< pageBitsForSize sz - offset < smSize ∧ (toFrame = true → R = vmReadWrite) ∧
      inv = .stateTransfer vc frame m toFrame vg := by
  unfold decodeVcpuStateTransfer at h
  obtain ⟨hne, h1⟩ := bindE_when h
  obtain ⟨-, h2⟩ := bindE_when h1
  rcases ex with _ | ⟨⟨c, sl⟩, rest⟩
  · exact absurd (Or.inr rfl) hne
  dsimp only at h2
  have hc0 : (the ((c, sl) :: rest)[0]?).1 = c := rfl
  rw [hc0] at h2
  generalize hfr : frameRightsDev c = fr at h2
  generalize hsw : stateWindow c (the args[0]?) = sw at h2
  rcases fr with _ | ⟨R, dev⟩
  · exact absurd h2 throw_no
  rcases sw with _ | w
  · exact absurd h2 throw_no
  obtain ⟨hcond, h3⟩ := bindE_when h2
  rcases w with _ | frame
  · exact absurd h3 throw_no
  obtain ⟨p, R', sz, dev', md, ec, ef, hh1, hh2⟩ := stateWindow_eq hsw
  have hRR : R' = R := by rw [ec] at hfr; simp [frameRightsDev] at hfr; exact hfr.1
  subst hRR
  have hrw : toFrame = true → R' = vmReadWrite := fun ht => by
    by_contra hn
    exact hcond (Or.inr (Or.inr ⟨ht, hn⟩))
  try dsimp only at h3
  obtain ⟨m, vg, e⟩ : ∃ m vg, inv = .stateTransfer vc frame m toFrame vg := by
    refine (?_ : OkP (fun i => ∃ m vg, i = .stateTransfer vc frame m toFrame vg) _) _ (Except.ok inv, s') h3 inv rfl
    okp
  exact ⟨frame, m, vg, sl, p, R', sz, dev', md, _, rest, by rw [ec], ef, hh1, hh2, hrw, e⟩

theorem decodeVcpuSetTcb_shape {v : ObjRef} {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (h : (Except.ok i, s') ∈ ((decodeVcpuSetTcb (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1) :
    ∃ t sl rest, ex = (.threadCap t, sl) :: rest ∧ i = .invokeVCPU (.vcpuSetTCB v t) := by
  unfold decodeVcpuSetTcb at h
  rcases ex with _ | ⟨⟨c, sl⟩, rest⟩
  · exact absurd h throw_no
  cases c
  case threadCap t => exact ⟨t, sl, rest, rfl, (returnOkE_ok h).1⟩
  all_goals exact absurd h throw_no

/-! ## What the performed VCPU invocation needs -/

/-- The authority the VCPU invocation's step needs (`AcVcpuInv`, `AcVcpuRun`): the VCPU is the subject's; a state transfer
to the frame writes a window the subject may write; a run's caller is the (subject's) current thread `cur`; a bind's thread
is the subject's. -/
def VcpuInvAuth (aag : PASA L) (cur : ObjRef) : Fl4VcpuInvocation → Prop
  | .stateTransfer vc frame _ toFrame _ => aag.objAbs vc = aag.subject ∧ (toFrame = true → WindowOk aag frame)
  | .run vc ct _ _ _ _ _ => aag.objAbs vc = aag.subject ∧ aag.objAbs ct = aag.subject ∧ ct = cur
  | .setTcb vc t => aag.objAbs vc = aag.subject ∧ aag.objAbs t = aag.subject
  | .readReg vc _ => aag.objAbs vc = aag.subject
  | .writeReg vc _ _ => aag.objAbs vc = aag.subject
  | .injectIrq vc _ _ => aag.objAbs vc = aag.subject
  | .ackVppi vc => aag.objAbs vc = aag.subject

/-- **A VCPU invocation's step** (`fl4ArchPerformInvocation (.vcpu i)`), from `VcpuInvAuth` at the performing state's
current thread; `hcur`: that thread is not blocked on a queue **[entry-layer]** (`DecPost.tcb`: `IdleSt ⊆ FreeSt`). -/
theorem vcpuInv_perform {σp : State Unit} {i : Fl4VcpuInvocation} (hpp : PasRefined aag σp) (I : FinK σp)
    (ha : VcpuInvAuth aag σp.curThread i) (hcur : ∃ tc, σp.kheap σp.curThread = some (.tcb tc) ∧ FreeSt tc.tcbState)
    {y : Except Unit (List Data) × State Unit}
    (hy : y ∈ ((fl4ArchPerformInvocation (.vcpu i) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4ArchPerformInvocation at hy
  obtain ⟨a, s2, hs, e⟩ := liftE_mem hy
  have ey : y.2 = s2 := (Prod.mk.inj e).2
  rw [ey]
  have R : ∀ {m : SMonad Unit (List Data)}, VKs aag m σp → (a, s2) ∈ (m σp).1 →
      Integrity aag σp s2 ∧ PasRefined aag s2 := fun hm hs' => by
    obtain ⟨I1, P1, -⟩ := hm hpp I _ hs'
    exact ⟨I1, P1⟩
  cases i with
  | stateTransfer vc frame m toFrame vg => exact R (perform_vcpu_stateTransfer ha.1 m toFrame vg ha.2 σp) hs
  | run vc ct frame offset inMask outMask vg =>
    obtain ⟨tc, hk, hf⟩ := hcur
    obtain ⟨h1, h2, h3⟩ := ha
    subst h3
    exact R (perform_vcpu_run offset inMask outMask vg h1 h2 hk hf) hs
  | setTcb vc t => exact R (perform_vcpu_setTcb ha.1 ha.2 σp) hs
  | readReg vc f => exact R (perform_vcpu_readReg ha f σp) hs
  | writeReg vc f v => exact R (perform_vcpu_writeReg ha f v σp) hs
  | injectIrq vc n lr => exact R (perform_vcpu_injectIrq ha n lr σp) hs
  | ackVppi vc => exact R (perform_vcpu_ackVppi ha σp) hs

/-! ## The decode side: `fl4ArchDecodeInvocation` of a VCPU cap -/

theorem stateTransfer_auth {σ : State Unit} (hp : PasRefined aag σ) {vc : ObjRef} (hv : aag.objAbs vc = aag.subject)
    {args : List Data} {ex : List (Cap × CslotPtr)} {toFrame : Bool} {inv : Fl4VcpuInvocation} {s' : State Unit}
    (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hnw : ∀ (c : Cap × CslotPtr) (a : ArchCap), c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hd : (Except.ok inv, s') ∈ ((decodeVcpuStateTransfer vc args ex toFrame : SEMonad Unit Fl4VcpuInvocation) σ).1) :
    VcpuInvAuth aag σ.curThread inv := by
  obtain ⟨frame, m, vg, sl, p, R, sz, dev, md, offset, rest, hex, hf, h1, h2, hrw, rfl⟩ := decodeVcpuStateTransfer_shape hd
  refine ⟨hv, fun ht => ?_⟩
  have H := hx _ (by rw [hex]; exact List.mem_cons_self)
  have hR : Rights.allowWrite ∈ R := by rw [hrw ht]; simp [vmReadWrite]
  rw [hf]
  exact windowOk_of_slot hp H.own H.cap hR
    (hnw (.archObjectCap (.frameCap p R sz dev md), sl) (.frameCap p R sz dev md) rfl rfl) h1 h2

/-- **The VCPU arms of `fl4ArchDecodeInvocation`**: a decoded `.vcpu i` through the held VCPU cap `v` has `VcpuInvAuth`. -/
theorem vcpuArm_auth {σ : State Unit} (hp : PasRefined aag σ) {calling : Bool} {l : Fl4Label} {args : List Data}
    {xSlot : CapRef} {cte : CslotPtr} {v : ObjRef} {ex : List (Cap × CslotPtr)} {i : Fl4VcpuInvocation}
    {s' : State Unit} (H : HeldAt aag σ cte (.archObjectCap (.vcpuCap v))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hnw : ∀ (c : Cap × CslotPtr) (a : ArchCap), c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hown : aag.objAbs σ.curThread = aag.subject)
    (h : (Except.ok (Fl4ArchInvocation.vcpu i), s') ∈
      ((fl4ArchDecodeInvocation calling l args xSlot cte (.vcpuCap v) ex : SEMonad Unit Fl4ArchInvocation) σ).1) :
    VcpuInvAuth aag σ.curThread i := by
  have hv : aag.objAbs v = aag.subject :=
    hp.cap_ref_owned H.own H.cap (by simp [capAuthConferred, archCapAuthConferred]) (o := v)
      (show v ∈ objRefsAc (.archObjectCap (.vcpuCap v)) from rfl)
  unfold fl4ArchDecodeInvocation at h
  dsimp only at h
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    exact stateTransfer_auth hp hv hx hnw hd
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    exact stateTransfer_auth hp hv hx hnw hd
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    obtain ⟨frame, offset, inMask, outMask, vg, rfl⟩ := decodeVcpuRun_shape hd
    exact ⟨hv, hown, rfl⟩
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    obtain ⟨f, rfl⟩ := decodeFl4VcpuReadReg_okp v args σ _ hd _ rfl
    exact hv
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    obtain ⟨f, val, rfl⟩ := decodeFl4VcpuWriteReg_okp v args σ _ hd _ rfl
    exact hv
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    obtain ⟨n, lr, rfl⟩ := decodeFl4VcpuInjectIrq_okp v args σ _ hd _ rfl
    exact hv
  split at h
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    obtain rfl := Fl4ArchInvocation.vcpu.inj ed
    obtain rfl := decodeFl4VcpuAckVppi_okp v args σ _ hd _ rfl
    exact hv
  split at h
  · obtain ⟨i0, s1, h1, h2⟩ := bindE_ok h
    obtain ⟨t, sl, rest, hex, rfl⟩ := decodeVcpuSetTcb_shape h1
    dsimp only at h2
    obtain ⟨hi, -⟩ := returnOkE_ok h2
    obtain rfl := Fl4ArchInvocation.vcpu.inj hi
    have Ht := hx _ (by rw [hex]; exact List.mem_cons_self)
    exact ⟨hv, (HeldOwned.of_slot Ht.own Ht.cap).threadCap hp⟩
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    cases ed

/-- A label whose l4v number is an arch label is that FL4 label (an FL4-only label numbers 0, `invalidInvocation`). -/
theorem specLabel_arch {l : Fl4Label} {a : ArchInvocationLabel}
    (ht : invocationType (specLabelWord l) = .archInvocationLabel a) : l = archL a := by
  cases l with
  | spec x => rw [specLabelWord, Fl4ProofsA64.P3.invocationType_fromEnumA] at ht; rw [ht]
  | ext e =>
    exfalso
    have h0 : specLabelWord (.ext e) = BitVec.ofNat 64 (InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := rfl
    rw [h0, Fl4ProofsA64.P3.invocationType_fromEnumA] at ht
    cases ht

/-- **Every normal outcome of the VCPU-cap decoder is an FL4 `.vcpu _`**: FL4's if-chain takes every VCPU label of
l4v's `decodeVcpuInvocation`, whose fall-through therefore only throws; so `.spec (.invokeVCPU _)` is unreachable. -/
theorem vcpuDec_vcpu {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {v : ObjRef}
    {ex : List (Cap × CslotPtr)} {inv : Fl4ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈
      ((fl4ArchDecodeInvocation calling l args xSlot cte (.vcpuCap v) ex : SEMonad Unit Fl4ArchInvocation) σ).1) :
    ∃ i, inv = .vcpu i := by
  unfold fl4ArchDecodeInvocation at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7 c8
  all_goals first
    | (obtain ⟨d, ed, hd⟩ := liftME_ok h; exact ⟨_, ed⟩)
    | skip
  · obtain ⟨i0, s1, h1, h2⟩ := bindE_ok h
    obtain ⟨t, sl, rest, hex, rfl⟩ := decodeVcpuSetTcb_shape h1
    dsimp only at h2
    obtain ⟨hi, -⟩ := returnOkE_ok h2
    exact ⟨_, hi⟩
  · obtain ⟨d, ed, hd⟩ := liftME_ok h
    exfalso
    unfold archDecodeInvocation decodeVcpuInvocation at hd
    generalize ht : invocationType (specLabelWord l) = t at hd
    rcases t with g | a
    · exact throw_no hd
    · cases a
      all_goals first
        | exact throw_no hd
        | (have := specLabel_arch ht; subst this; simp_all)

/-- **The VCPU arm of `ArchInvOk.arch`** (`archVcpu_ok`): a VCPU-cap decode, then the FL4 VCPU step.
`I`: `FinK` of the performing state **[entry-layer]**; `hcur`: the decode state's current thread is not blocked on a
queue **[entry-layer]** (`DecPost.tcb`, `IdleSt ⊆ FreeSt`). -/
theorem archVcpu_ok {σp : State Unit} {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef}
    {cte : CslotPtr} {v : ObjRef} {ex : List (Cap × CslotPtr)} {inv : Fl4ArchInvocation} {s' : State Unit}
    (hp : PasRefined aag σ) (hpp : PasRefined aag σp) (C : Carry σ.curThread σ σp) (I : FinK σp)
    (hcur : ∃ tc, σ.kheap σ.curThread = some (.tcb tc) ∧ FreeSt tc.tcbState)
    (H : HeldAt aag σ cte (.archObjectCap (.vcpuCap v))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hnw : ∀ (c : Cap × CslotPtr) (a : ArchCap), c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hown : aag.objAbs σ.curThread = aag.subject)
    (h : (Except.ok inv, s') ∈
      ((fl4ArchDecodeInvocation calling l args xSlot cte (.vcpuCap v) ex : SEMonad Unit Fl4ArchInvocation) σ).1)
    {y : Except Unit (List Data) × State Unit}
    (hy : y ∈ ((fl4ArchPerformInvocation inv : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨i, rfl⟩ := vcpuDec_vcpu h
  have ha := vcpuArm_auth hp H hx hnw hown h
  obtain ⟨tc, hk, hf⟩ := hcur
  obtain ⟨st, hk', hst⟩ := C.tcbF _ tc hk
  rw [← C.cur] at ha
  refine vcpuInv_perform hpp I ha ⟨_, by rw [C.cur]; exact hk', ?_⟩ hy
  rcases hst with rfl | ⟨hi, -⟩
  · exact hf
  · rcases hi with rfl | rfl | rfl <;> simp [FreeSt]

end

end Fl4ProofsA64.P4
