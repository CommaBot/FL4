/-
P3 (AArch64, delete hooks, the twin top; contract §84, Architect ruling 03:53Z): **CNode Delete / Revoke at a syscall
entry**, `JSyscallA → JStage3A` (frozen text `handoff/delh-twintop-stmt.lean`).

* **`DelWTopA`** / **`DelWxTopA`**: the deletion's `W` / `Wx`
  (the loop at `J7R2A` / at the relaxed `J7R2tA`, with the time facts `DelPpTimeA`); the Preempted outcome's `Wp` is
  `W`.
* **`CnodeDelOutA`**: the outcome (twin of `InvPostDA`, ending at `JStage3A` at the entry's `McState` `m`, §91).
* **`JSyscallA.cnodeDeleteA`**, **`JSyscallA.cnodeRevokeA`**: `cnode_{delete,revoke}_refinesWA` at `W`, and A64 P1's
  whole-decode `cnode.decode.rvDelQAt` (`DelIn` from `JStage3A.delIn`, `FinKZ` from R2) for `SysL` / `SymL` at the
  final state; the final state's `W` record goes back to `JStage3A` by `DelXA6G.toStage3A`.

Named premises: those of `cnode_{delete,revoke}_refinesWA` (`DelSiteA` [J], `hCan`, the hooks `Hk` at `W` / `Wx` /
`W`, `hXr` the loop invariant at the restarted state; Revoke's `hPA`), [P] `ArchTotal`, `ArchPlat`. New module.
-/
import Fl4ProofsA64.P3.CnodeDecDelA
import Fl4ProofsA64.P3.DelRec6A
import Fl4ProofsA64.P3.DelPpA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.Stage3DelXSchedValidA
import Fl4ProofsA64.P1.MdbCnDelArm
import Fl4ProofsA64.P1.S1aHiDelR

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {Clock : A → Fl4SpecA64.MachineState → Prop}

variable (st) in
/-- **`W`** of the deletion's `DelHypsA` with the frame-word guard `Ag`: the loop at `J7R2A` with the time facts. -/
def DelWTopGA (Ag : Set U64) (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (ipa : U64)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : DelWA S A := fun s a σ G =>
  DelJWQA st s0 (DelXSVG st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G ∧
    DelPpTimeA Clock a σ

variable (st) in
/-- **`Wx`** with the guard `Ag`. -/
def DelWxTopGA (Ag : Set U64) (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : DelWA S A := fun s a σ G =>
  DelJWQA st s0 (DelXSVG st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)) s a σ G ∧
    DelPpTimeA Clock a σ

variable (st) in
/-- **`W`** of the deletion's `DelHypsA`: `DelWTopGA` at `Ag = ∅`. -/
abbrev DelWTopA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (ipa : U64)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : DelWA S A :=
  DelWTopGA st ∅ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0

variable (st) in
/-- **`Wx`**: as `W` with the relaxed R2 (`J7R2tA`), the window of the emptying (`Ag = ∅`). -/
abbrev DelWxTopA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : DelWA S A :=
  DelWxTopGA st ∅ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0

variable (st) in
/-- **The outcome of a CNode Revoke / Delete at a syscall entry** (twin of `InvPostDA`, ending at `JStage3A`). -/
def CnodeDelOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64)
    (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (ipa : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) :
    core.result.Result Unit error.Exc × S × A → Prop
  | (r, s3, a3) =>
    (∃ e e', r = .Err e ∧ s3 = s ∧ a3 = a ∧ msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e') ∨
    ∃ inv σ1 σ3 G', msp.run σ = ({(.ok inv, σ)}, False) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((r = .Ok () ∧ (.ok (), σ3) ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1) ∨
        (r = .Err .Preempted ∧ (.error (), σ3) ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1)) ∧
      ∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
        (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
        JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
          (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m

/-- **From the deletion's post at `W = Wp = DelWTopA` and `SysL` / `SymL` at the final state, the outcome**. -/
theorem cnodeDelOut_ofA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {ipa : U64} {s0 : S}
    {msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation} {r : core.result.Result Unit error.Exc} {s3 : S}
    {a3 : A}
    (h : InvPostDA st AR Z OS σ msp s a (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0) (r, s3, a3))
    (sysl : SysL st H Z.Cs OS ia ie s3) (symL : SymL st H Z.Cs s3) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa s a σ msp (r, s3, a3) := by
  rcases h with ⟨e, hr, hs, ha, e', hrun, herr⟩ | ⟨inv, hinv, σ1, hset, σ', G', hres, -, hW⟩
  · exact Or.inl ⟨e, e', hr, hs, ha, hrun, herr⟩
  · have hW' : DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s3 a3 σ' G' := by
      rcases hres with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hW
    obtain ⟨⟨-, X, sv⟩, -⟩ := hW'
    obtain ⟨Q, R, hw, Ac', Bf', stack', J'⟩ := X.toStage3A sysl symL sv
    exact Or.inr ⟨inv, σ1, σ', G', hinv, hset, hres, Q, R, hw, Ac', Bf', stack', J'⟩

/-- **`SysL` and `SymL` after `cnode::decode` at label 21 / 22** (A64 P1's `cnode.decode.rvDelQAt`, its `DelIn` /
`FinKZ` read off the syscall entry's record). -/
theorem JSyscallA.cnodeRvDelSysA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {cap : capability.Cap} (hcap : capA st s slot = cap)
    {lbl length buf : U64} (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have hKZ := (HiDelTyR.ofR2 W.r2).finKZ I
  have hPI : PoolIdx st OS s := Fl4ProofsA64.P3.S1aPoolCaps.poolIdxA W.r2.poolCaps
  have D := J.decPreA hsl hext
  rw [hcap] at D
  have P := J.toJStage3A.sysPlace hext hsl hcov
  have hrd : obj.Slot.cap st slot s = ok cap := by rw [capA_eq s slot, hcap]
  have q := post_of_okA (cnode.decode.rvDelQAt I hKZ hPI D P J.sys.sysl J.symL hrd a hl) hdec
  exact ⟨q.1.1, q.1.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across CNode Delete** (label 22): `cnode.decode` (decode, `set_thread_state Restart`,
`fl4_invoke_cnode` = `fl4CapDelete`, the deletion loop with its finalisers, `IRQHandler` caps included) at a syscall
entry. Hypotheses: the decode-site facts (`hcov` / `hsl`, `site`, `hCan`, `hT` / `hsub` / `hnul`), `Hk` the hooks at
`W` / `Wx` / `W` (`DelWTopA` / `DelWxTopA`; the Preempted outcome is `Wp = W`), `hXr` the loop invariant at the
restarted state. -/
theorem JSyscallA.cnodeDeleteA (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) Rd Rz)
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hl' : lbl = fl4_abi.label.CNodeDelete := by rw [u64_eq_iffA]; simp [hl]
  have sy := J.cnodeRvDelSysA hA hPl hsl hcov hext hcap (Or.inr hl') hdec
  have post := post_of_okA (cnode_delete_refinesWA ar J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur hvs hvc hT hsub hnul site hCan Hk (fun x hkx _ => hXr x hkx) lbl slbl hlbl hl length buf args
    hlen hargs cap ac hca hcv excaps) hdec
  exact cnodeDelOut_ofA post sy.1 sy.2

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across CNode Revoke** (label 21): as `JSyscallA.cnodeDeleteA` (`fl4CapRevoke`), with `hPA`. -/
theorem JSyscallA.cnodeRevokeA (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) Rd Rz)
    (hPA : ∀ s' a' σ' G', DStateA st Z.th OS s' σ' G' →
      DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s s' a' σ' G' → ParentAdjA st G'.chains G'.par s')
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hl' : lbl = fl4_abi.label.CNodeRevoke := by rw [u64_eq_iffA]; simp [hl]
  have sy := J.cnodeRvDelSysA hA hPl hsl hcov hext hcap (Or.inl hl') hdec
  have post := post_of_okA (cnode_revoke_refinesWA ar J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur hvs hvc hT hsub hnul site hCan Hk hPA (fun x hkx _ => hXr x hkx) lbl slbl hlbl hl length buf
    args hlen hargs cap ac hca hcv excaps) hdec
  exact cnodeDelOut_ofA post sy.1 sy.2

end

end

end Fl4ProofsA64.P3
