import Fl4ProofsA64.P3.DelThrHookA
import Fl4ProofsA64.P3.DelPpA
open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical
noncomputable section
section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The syscall-entry record** (module docstring). -/
structure JSyscallA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) : Prop
    extends JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m where
  /-- [J] (G4) The previous exit's `schedule` left the scheduler action at `resumeCurThread`. -/
  act : σ.schedulerAction = .resumeCurThread
  /-- [J] (G4) The current thread is runnable (`activate_thread`'s post). -/
  running : Runnable (L.mem s (stA (L.curW s)))
  /-- [J] (G4) A non-zero current-thread SC word is the core's current SC. -/
  curSc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))
  /-- [J] (G4) The current thread is not in the release queue and has an SC. -/
  cur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {Clock : A → Fl4SpecA64.MachineState → Prop}

variable (st) in
/-- **The loop invariant plus `SchedValidA`** (`DelXSV`; G1's F8 lemmas `Stage3DelSchedValidA` / `Stage3DelXSchedValidA`
keep it across the loop's steps). -/
def DelXSV (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S) : DelWA S A := fun s a σ G =>
  DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n J5 J7 s a σ G ∧ SchedValidA σ

variable (st) in
/-- **`W`** of the deletion's `DelHypsA`: the loop at `J7R2A` with the time facts. -/
def DelWTopA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (ar : machine.Arch A) (ipa : U64)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : DelWA S A := fun s a σ G =>
  DelJWQA st s0 (DelXSV st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G ∧
    DelPpTimeA Clock a σ

variable (st) in
/-- **`Wx`**: as `W` with the relaxed R2 (`J7R2tA`), the window of the emptying. -/
def DelWxTopA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : DelWA S A := fun s a σ G =>
  DelJWQA st s0 (DelXSV st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)) s a σ G ∧
    DelPpTimeA Clock a σ

variable (st) in
/-- **The loop's post-state back at the entry record** ([J], the `toJA` recovery): every record of a `W` state lifts to
`JStage3A` at `J7A (J7R2A)`. Its proof is `JStage3TA.toJA` with `SysL` from P1's deletion tops and the #6 facts
(`utWin`, `vcBack`, `runBack`, `vcSnap`, `vcOS`, `userFr`, `bfSpec`) at the state, `J7LA.toA` for the J7 slot. -/
def DelToJA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (ar : machine.Arch A) (ipa : U64)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : Prop :=
  ∀ (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA),
    DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar ipa Clock s0 s a σ G →
    ∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (m : Fl4SpecA64.McState),
      JStage3A st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar ipa)) s a σ m

variable (st) in
/-- **The outcome of a CNode Revoke / Delete at a syscall entry** (twin of `InvPostDA`, ending at `JStage3A`). -/
def CnodeDelOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64)
    (n : Nat) (ar : machine.Arch A) (ipa : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) :
    core.result.Result Unit error.Exc × S × A → Prop
  | (r, s3, a3) =>
    (∃ e e', r = .Err e ∧ s3 = s ∧ a3 = a ∧ msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e') ∨
    ∃ inv σ1 σ3 G', msp.run σ = ({(.ok inv, σ)}, False) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((r = .Ok () ∧ (.ok (), σ3) ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1) ∨
        (r = .Err .Preempted ∧ (.error (), σ3) ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1)) ∧
      ∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
        (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64) (m' : Fl4SpecA64.McState),
        JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
          (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m'

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across CNode Delete** (label 22): `cnode.decode` (decode, `set_thread_state Restart`, `fl4_invoke_cnode`
= `fl4CapDelete`, the deletion loop with its finalisers, `IRQHandler` caps included: the IRQ finaliser is the loop's
`finHookIrqA`, there is no separate IRQ-handler-delete arm) at a syscall entry. Hypotheses, as for the arm wrappers:
the decode-site facts (`hcov` / `hsl`, `site`, `hCan`, `hT` / `hsub` / `hnul`), `Hk` the hooks at `W` / `Wx` / `W`
(`DelWTopA` / `DelWxTopA`; the Preempted outcome is `Wp = W`), `hXr` the loop invariant at the restarted state, `hK`
the recovery `DelToJA`. -/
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
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n Clock s)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s) Rd Rz)
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (hK : DelToJA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) := sorry

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across CNode Revoke** (label 21): as `JSyscallA.cnodeDeleteA` (`fl4CapRevoke`). -/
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
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n Clock s)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s) Rd Rz)
    (hPA : ∀ s' a' σ' G', DStateA st Z.th OS s' σ' G' →
      DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s s' a' σ' G' → ParentAdjA st G'.chains G'.par s')
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (hK : DelToJA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa Clock s)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) := sorry

end

