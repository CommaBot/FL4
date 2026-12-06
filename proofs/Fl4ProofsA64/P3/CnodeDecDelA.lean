/-
P3 (AArch64, A64-P3 CNode wave 5): **CNode Revoke and Delete at the decode** — FL4's `cnode::decode` at labels 21 / 22
against l4v's `decode_cnode_invocation`, then `set_thread_state Restart` and the spec's `fl4_invoke_cnode`
(`fl4CapRevoke` / `fl4CapDelete`), with the deletion engine of waves 1–4 in between (x86 `cnode_revoke_refinesW` /
`cnode_delete_refinesW`, `XTopDelW`'s `EX.restart`).

* **`InvPostDA`** (Architect F3): the post beside S3's unedited `InvPostA`: the spec's syscall error with the state
  and arch state unchanged, or the spec's invocation after `set_thread_state Restart`, whose `fl4_invoke_cnode`
  outcome is `Ok` or the preemption's `error ()`, with `DStateA` at the new state and the loop's `WPostA`.
* **`DelSiteA`** ([J], ruling 20:32Z R2 and the Wave-1 premises): the decode-site facts `DStateA` needs beyond S3's
  record: the converse object coverage (`FinCovA`), `FrBaseApartA`, `IrqRunA`, and `DelInvA` (typed-slot zombies
  `ZOKA`, R2). **`DelSiteA.restartA`** carries them across the caller's restart (`OSKeep`).
* **`DStateA.ofEntA`**: the deletion's related states at an entry record: `JEntA`'s relation, placement and CDT
  relation, A64 P1's MDB part of `SysInvA` (`MdbST`, `ZombiesFinal`) on the decode-site tree `hT`, the slot set facts.
* **`cnode_revoke_refinesWA`**, **`cnode_delete_refinesWA`** (and `decDel_restartWA`): the hooks at any loop
  invariant `W`, `hXr` giving `W` at the restarted state from its `JAtZAX`; **`cnode_revoke_refinesDA`**,
  **`cnode_delete_refinesDA`** are their instances at `W = DelJWA ... X`.

Named premises: `DelSiteA` ([J]); `hCan` (P1 `DCan OS`); `DelHypsA`'s hooks at `DelJWA ... X`; `hPA` (`ParentAdjA`
from `W`, R1); `hXr` (`X` across the caller's restart, a `DelJWA` `X` obligation; Stage-3 ledger). New module.
-/
import Fl4ProofsA64.P3.CnodeRevokeA
import Fl4ProofsA64.P3.CnodeDelWA
import Fl4ProofsA64.P3.CnodeCopyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

@[simp] theorem lblA_delete : fl4_abi.label.CNodeDelete.val = 22 := by simp [fl4_abi.label.CNodeDelete]
@[simp] theorem lblA_cancel : fl4_abi.label.CNodeCancelBadgedSends.val = 23 := by
  simp [fl4_abi.label.CNodeCancelBadgedSends]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## The outcome -/

variable (st) in
/-- **The outcome of a Revoke / Delete** against a spec decode `msp` (module docstring; x86 `PInvPostW`). -/
def InvPostDA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (σ : Fl4SpecA64.State Unit)
    (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) (s : S) (a : A) (W Wp : DelWA S A) :
    core.result.Result Unit error.Exc × S × A → Prop
  | (r, s', a') =>
    (∃ e, r = .Err e ∧ s' = s ∧ a' = a ∧ ∃ e', msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e') ∨
    ∃ inv, msp.run σ = ({(.ok inv, σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' G',
        ((r = .Ok () ∧ (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1) ∨
          (r = .Err .Preempted ∧ (.error (), σ') ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1)) ∧
        DStateA st Z.th OS s' σ' G' ∧ WPostA W Wp r s' a' σ' G'

/-! ## The decode-site facts -/

/-- **The deletion's decode-site facts** ([J], module docstring). -/
structure DelSiteA (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (OS : Set U64) (s : S)
    (σ : Fl4SpecA64.State Unit) (G : List (List U64)) : Prop where
  /-- [J] converse object coverage -/
  cov : FinCovA th σ
  /-- [J] -/
  fr : FrBaseApartA st OS s
  /-- [J] -/
  irq : IrqRunA st G s
  /-- [J] R2: every typed-slot zombie is well formed -/
  zw : DelInvA st th s

theorem FinCovA.stUpdA {th : TypedHeapA} {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    {ts : Fl4SpecA64.ThreadState} (h : FinCovA th σ) (hk : σ.kheap t = some (.tcb x)) :
    FinCovA th (stUpdA σ t x ts) := by
  refine ⟨fun q r cs hk1 hw => ?_, fun q x' hk1 => ?_⟩
  · exact h.cnode q r cs (stUpd_back (o := .cnode r cs) hk1 (fun y h => by cases h)) hw
  · by_cases e : q = t
    · subst e; exact h.tcb q x hk
    · exact h.tcb q x' (by simpa [setObjA, Function.update_of_ne e] using hk1)

variable {th : TypedHeapA} {OS : Set U64} {s s1 : S} {σ σ1 : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- **The decode-site facts across the caller's restart** (module docstring). -/
theorem DelSiteA.restartA (h : DelSiteA st th OS s σ G.chains) (hT : TreeA st OS G.chains G.par s)
    (hsub : ∀ y, IsSlotA th y → y ∈ OS) (hOK : OSKeep st OS s s1) (hcov : FinCovA th σ1) :
    DelSiteA st th OS s1 σ1 G.chains := by
  refine ⟨hcov, ?_, ?_, ?_⟩
  · refine FrBaseApartA.of h.fr (fun y hy hf => ⟨y, hy, ?_, ?_, ?_⟩) (fun z hz hk => ⟨z, hz, ?_, ?_⟩) ?_
    · rwa [hOK.capA hy] at hf
    · rw [hOK.capA hy]
    · rw [hOK.capA hy]
    · rwa [hOK.capA hz] at hk
    · rw [hOK.capA hz]
    · have rv : ∀ z ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s1 z = Fl4ProofsA64.P1.W7.R.ST.revA st s z := fun z hz => by
        unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [(hOK z hz).2.2.2]
      exact h.fr.2.2.tr (fun y hy p rt mp e asid va hcy => ⟨y, hy, p, rt, mp, e, asid, va,
          by rw [← hOK.capA hy]; exact hcy, by rw [hOK.capA hy], by rw [hOK.capA hy]⟩)
        (fun z hz pz => ⟨z, hz, by rw [← hOK.capA hz]; exact pz, by rw [hOK.capA hz], by rw [hOK.capA hz],
          fun f r => ⟨by rw [hOK.capA hz]; exact f, by rw [rv z hz]; exact r⟩⟩)
  · exact h.irq.keepIrq fun y hy i => by rw [hOK.capA ((hT.lk.members y).1 hy).1]
  · intro y hy p zt n hc
    rw [hOK.capA (hsub y hy)] at hc
    exact h.zw y hy p zt n hc

/-! ## The deletion's related states at an entry record -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {a : A} {m : Fl4SpecA64.McState}

/-- **`DStateA` at an entry record** (module docstring). -/
theorem DStateA.ofEntA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains) :
    DStateA st Z.th OS s σ Z.G := by
  obtain ⟨G', par', lk', rng', kind', nl', cls', -, -⟩ := E.sys.sysl.sys.stz.1.1
  exact
    { rel := E.j.1.st
      place := E.j.1.place
      cov := site.cov
      lk := hT.lk
      rng := rng'.congr (lk'.chains_iff hT.lk E.sys.ent.os.nz)
      kind := kind'
      cls := cls'
      zf := E.sys.sysl.sys.stz.2.1
      nz := E.sys.ent.os.nz
      sub := hsub
      nul := hnul
      fr := site.fr
      irq := site.irq
      cdt := E.j.1.cdt
      tree := hT
      nl := nl'
      zw := site.zw
      cv := fun y hy => by
        by_cases hs : IsSlotA Z.th y
        · exact (E.j.capObj hs).2.2.2.2
        · rw [hnul y hy hs]; exact trivial }

/-! ## Revoke and Delete -/

variable {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- The caller's restart at the decode site, as the deletion loops need it: the post-restart state and ghost with
`DStateA`, `W` (given from the restart's `JAtZAX` by `hXr`), and the spec's restart outcome (shared by Revoke and
Delete). -/
theorem decDel_restartWA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    {W : DelWA S A}
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      (∃ m', JAtZAX (L := L) AR { Z with G := Z.G } (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread x .restart) m') →
      W (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G) :
    ∃ x, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      DStateA st Z.th OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x .restart) Z.G ∧
      W (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G := by
  obtain ⟨x, hkx, heq, hset, E2, -, hOK, -, -⟩ := E.restartA P Y hrun hcur hvs hvc
  have hT2 := hT.keepO hOK
  have hnul2 : ∀ y ∈ OS, ¬ IsSlotA Z.th y →
      capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = .Null :=
    fun y hy hn => by rw [hOK.capA hy]; exact hnul y hy hn
  refine ⟨x, heq, hset, DStateA.ofEntA E2 hT2 hsub hnul2
    (site.restartA hT hsub hOK (site.cov.stUpdA hkx)), hXr x hkx ⟨m, E2.j⟩⟩

/-- `decDel_restartWA` at `W = DelJWA ... X`. -/
theorem decDel_restartA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    {X : DelWA S A}
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      X (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G) :
    ∃ x, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      DStateA st Z.th OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x .restart) Z.G ∧
      DelJWA (st := st) AR Z s X (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G :=
  decDel_restartWA E P Y hrun hcur hvs hvc hT hsub hnul site fun x hkx hj =>
    ⟨⟨L.ksb_wr _ _ _, by rw [LawfulStore.cpu_wr]⟩, hj, hXr x hkx⟩

theorem dec_revoke_errA {slbl : Fl4SpecA64.Data} {ac : Fl4SpecA64.Cap} {excaps : List Fl4SpecA64.Cap}
    {y0 y1 : Fl4SpecA64.Data} {rest : List Fl4SpecA64.Data} {σ : Fl4SpecA64.State Unit}
    {e' : Fl4SpecA64.SyscallError} (hg : Fl4SpecA64.genInvocationType slbl = .cnodeRevoke)
    (hl : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0) (Fl4SpecA64.dataToNat y1)).run σ =
      ({(.error e', σ)}, False)) :
    (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (y0 :: y1 :: rest) ac excaps).run σ =
      ({(.error e', σ)}, False) := by
  rw [decode_revokeA slbl ac excaps y0 y1 rest hg]
  exact run_bind_errorA hl _

theorem dec_revoke_okA {slbl : Fl4SpecA64.Data} {ac : Fl4SpecA64.Cap} {excaps : List Fl4SpecA64.Cap}
    {y0 y1 : Fl4SpecA64.Data} {rest : List Fl4SpecA64.Data} {σ : Fl4SpecA64.State Unit}
    {d : Fl4SpecA64.CslotPtr} (hg : Fl4SpecA64.genInvocationType slbl = .cnodeRevoke)
    (hl : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0) (Fl4SpecA64.dataToNat y1)).run σ =
      ({(.ok d, σ)}, False)) :
    (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (y0 :: y1 :: rest) ac excaps).run σ =
      ({(.ok (.revokeCall d), σ)}, False) := by
  rw [decode_revokeA slbl ac excaps y0 y1 rest hg, run_bind_okA hl]
  rfl

theorem dec_delete_errA {slbl : Fl4SpecA64.Data} {ac : Fl4SpecA64.Cap} {excaps : List Fl4SpecA64.Cap}
    {y0 y1 : Fl4SpecA64.Data} {rest : List Fl4SpecA64.Data} {σ : Fl4SpecA64.State Unit}
    {e' : Fl4SpecA64.SyscallError} (hg : Fl4SpecA64.genInvocationType slbl = .cnodeDelete)
    (hl : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0) (Fl4SpecA64.dataToNat y1)).run σ =
      ({(.error e', σ)}, False)) :
    (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (y0 :: y1 :: rest) ac excaps).run σ =
      ({(.error e', σ)}, False) := by
  rw [decode_deleteA slbl ac excaps y0 y1 rest hg]
  exact run_bind_errorA hl _

theorem dec_delete_okA {slbl : Fl4SpecA64.Data} {ac : Fl4SpecA64.Cap} {excaps : List Fl4SpecA64.Cap}
    {y0 y1 : Fl4SpecA64.Data} {rest : List Fl4SpecA64.Data} {σ : Fl4SpecA64.State Unit}
    {d : Fl4SpecA64.CslotPtr} (hg : Fl4SpecA64.genInvocationType slbl = .cnodeDelete)
    (hl : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0) (Fl4SpecA64.dataToNat y1)).run σ =
      ({(.ok d, σ)}, False)) :
    (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (y0 :: y1 :: rest) ac excaps).run σ =
      ({(.ok (.deleteCall d), σ)}, False) := by
  rw [decode_deleteA slbl ac excaps y0 y1 rest hg, run_bind_okA hl]
  rfl

set_option maxHeartbeats 4000000 in
/-- **CNode Revoke**, decode and invoke (x86 `cnode_revoke_refinesW`; module docstring): FL4's `cnode::decode` at label
21 against l4v's `decode_cnode_invocation`, then `set_thread_state Restart` and `fl4_invoke_cnode`
(`fl4CapRevoke`), over the deletion's hooks `Hk` at any `W`. -/
theorem cnode_revoke_refinesWA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st arI H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap W
      Wx Wp Rd Rz)
    (hPA : ∀ s' a' σ' G', DStateA st Z.th OS s' σ' G' → W s' a' σ' G' →
      ParentAdjA st G'.chains G'.par s')
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      (∃ m', JAtZAX (L := L) AR { Z with G := Z.G } (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread x .restart) m') →
      W (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostDA st AR Z OS σ (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        W Wp res ⦄ := by
  have hg : Fl4SpecA64.genInvocationType slbl = .cnodeRevoke := by rw [hlbl]; simp [cnodeLabelOfA, hl]
  have hin : Fl4SpecA64.genInvocationType slbl ∈
      Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by rw [hg]; decide
  obtain rfl : lbl = fl4_abi.label.CNodeRevoke := by rw [u64_eq_iffA]; simp [hl]
  unfold cnode.decode
  have n1 : ¬ fl4_abi.label.CNodeRevoke < fl4_abi.label.CNodeRevoke := by
    have := lblA_revoke; have := lblA_revoke; scalar_tac
  have n2 : ¬ fl4_abi.label.CNodeRevoke > fl4_abi.label.CNodeRotate := by
    have := lblA_revoke; have := lblA_rotate; scalar_tac
  rw [if_neg n1, if_neg n2]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok]
    rw [WP.spec_ok]
    exact Or.inl ⟨_, rfl, rfl, rfl, .truncatedMessage, decode_shortA _ _ _ σ hin _ (by simp; scalar_tac), trivial⟩
  rw [if_neg h2]
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, args = y0 :: y1 :: rest := by
    match args with
    | [] => exfalso; simp at hlen; scalar_tac
    | [_] => exfalso; simp at hlen; scalar_tac
    | y0 :: y1 :: rest => exact ⟨y0, y1, rest, rfl⟩
  simp only [cur_thread_ok, hargs 0#u64 y0 (by simp), hargs 1#u64 y1 (by simp), bind_ok]
  simp only [List.map_cons]
  unfold cspace.lookup_target_slot
  obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ E.j.1.st E.j.1.cv false cap ac hca hcv y0 y1)
  have hlt : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0.bv)
      (Fl4SpecA64.dataToNat y1.bv)).run σ = ({(e1, σ)}, False) := he1
  rw [hr1]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact Or.inl ⟨_, rfl, rfl, rfl, e', dec_revoke_errA hg hlt, hrel1⟩
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
      have g1 : ¬ fl4_abi.label.CNodeRevoke ≥ fl4_abi.label.CNodeCopy := by
        have := lblA_copy; have := lblA_revoke; scalar_tac

      simp only [g1, ↓reduceIte, bind_ok]
      obtain ⟨x, heq, hset, D1, hW1⟩ := decDel_restartWA E P Y hrun hcur hvs hvc hT hsub hnul site hXr
      have hAd : AbsSlotA Z.th dsl := ⟨pd, hpd1, Or.inl hpd⟩
      rw [heq]; simp only [bind_ok]
      refine WP.spec_mono (revoke_refinesGA E.sys.ent.os hCan Hk hPA dsl hAd _ a _ Z.G D1 hW1) ?_
      rintro ⟨r, s', a'⟩ ⟨σ', G', D', hres, hW'⟩
      refine Or.inr ⟨.revokeCall dsl, dec_revoke_okA hg hlt,
        _, hset, σ', G', ?_, D', hW'⟩
      rw [fl4InvokeCnode_revokeA]
      exact hres

/-- **CNode Revoke**, decode and invoke (x86 `cnode_revoke_refinesW`; module docstring): FL4's `cnode::decode` at label
21 against l4v's `decode_cnode_invocation`, then `set_thread_state Restart` and `fl4_invoke_cnode`
(`fl4CapRevoke`), over the deletion's hooks `Hk` at `DelJWA ... X`
(`cnode_revoke_refinesWA`). -/
theorem cnode_revoke_refinesDA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {X Xx Xp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st arI H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap (DelJWA (st := st) AR Z s X)
      (DelJWA (st := st) AR Z s Xx) (DelJWA (st := st) AR Z s Xp) Rd Rz)
    (hPA : ∀ s' a' σ' G', DStateA st Z.th OS s' σ' G' → DelJWA (st := st) AR Z s X s' a' σ' G' →
      ParentAdjA st G'.chains G'.par s')
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      X (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostDA st AR Z OS σ (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        (DelJWA (st := st) AR Z s X) (DelJWA (st := st) AR Z s Xp) res ⦄ :=
  cnode_revoke_refinesWA arI E P Y hrun hcur hvs hvc hT hsub hnul site hCan Hk hPA
    (fun x hkx hj => ⟨⟨L.ksb_wr _ _ _, by rw [LawfulStore.cpu_wr]⟩, hj, hXr x hkx⟩)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv excaps

set_option maxHeartbeats 4000000 in
/-- **CNode Delete**, decode and invoke (x86 `cnode_delete_refinesW`; module docstring): FL4's `cnode::decode` at label
22 against l4v's `decode_cnode_invocation`, then `set_thread_state Restart` and `fl4_invoke_cnode`
(`fl4CapDelete`), over the deletion's hooks `Hk` at any `W`. -/
theorem cnode_delete_refinesWA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st arI H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap W
      Wx Wp Rd Rz)
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      (∃ m', JAtZAX (L := L) AR { Z with G := Z.G } (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread x .restart) m') →
      W (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostDA st AR Z OS σ (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        W Wp res ⦄ := by
  have hg : Fl4SpecA64.genInvocationType slbl = .cnodeDelete := by rw [hlbl]; simp [cnodeLabelOfA, hl]
  have hin : Fl4SpecA64.genInvocationType slbl ∈
      Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by rw [hg]; decide
  obtain rfl : lbl = fl4_abi.label.CNodeDelete := by rw [u64_eq_iffA]; simp [hl]
  unfold cnode.decode
  have n1 : ¬ fl4_abi.label.CNodeDelete < fl4_abi.label.CNodeRevoke := by
    have := lblA_revoke; have := lblA_delete; scalar_tac
  have n2 : ¬ fl4_abi.label.CNodeDelete > fl4_abi.label.CNodeRotate := by
    have := lblA_delete; have := lblA_rotate; scalar_tac
  rw [if_neg n1, if_neg n2]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok]
    rw [WP.spec_ok]
    exact Or.inl ⟨_, rfl, rfl, rfl, .truncatedMessage, decode_shortA _ _ _ σ hin _ (by simp; scalar_tac), trivial⟩
  rw [if_neg h2]
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, args = y0 :: y1 :: rest := by
    match args with
    | [] => exfalso; simp at hlen; scalar_tac
    | [_] => exfalso; simp at hlen; scalar_tac
    | y0 :: y1 :: rest => exact ⟨y0, y1, rest, rfl⟩
  simp only [cur_thread_ok, hargs 0#u64 y0 (by simp), hargs 1#u64 y1 (by simp), bind_ok]
  simp only [List.map_cons]
  unfold cspace.lookup_target_slot
  obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ E.j.1.st E.j.1.cv false cap ac hca hcv y0 y1)
  have hlt : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0.bv)
      (Fl4SpecA64.dataToNat y1.bv)).run σ = ({(e1, σ)}, False) := he1
  rw [hr1]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact Or.inl ⟨_, rfl, rfl, rfl, e', dec_delete_errA hg hlt, hrel1⟩
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
      have g1 : ¬ fl4_abi.label.CNodeDelete ≥ fl4_abi.label.CNodeCopy := by
        have := lblA_copy; have := lblA_delete; scalar_tac
      have k1 : ¬ fl4_abi.label.CNodeDelete = fl4_abi.label.CNodeRevoke := by
        rw [u64_eq_iffA]; simp
      simp only [g1, k1, ↓reduceIte, bind_ok]
      obtain ⟨x, heq, hset, D1, hW1⟩ := decDel_restartWA E P Y hrun hcur hvs hvc hT hsub hnul site hXr
      have hAd : AbsSlotA Z.th dsl := ⟨pd, hpd1, Or.inl hpd⟩
      rw [heq]; simp only [bind_ok]
      refine WP.spec_mono (delete_exposed_capDeleteA E.sys.ent.os hCan Hk dsl hAd _ a _ Z.G D1 hW1) ?_
      rintro ⟨r, s', a'⟩ ⟨σ', G', D', hres, hW'⟩
      refine Or.inr ⟨.deleteCall dsl, dec_delete_okA hg hlt,
        _, hset, σ', G', ?_, D', hW'⟩
      rw [fl4InvokeCnode_deleteA]
      exact hres

/-- **CNode Delete**, decode and invoke (x86 `cnode_delete_refinesW`; module docstring): FL4's `cnode::decode` at label
22 against l4v's `decode_cnode_invocation`, then `set_thread_state Restart` and `fl4_invoke_cnode`
(`fl4CapDelete`), over the deletion's hooks `Hk` at `DelJWA ... X`
(`cnode_delete_refinesWA`). -/
theorem cnode_delete_refinesDA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {X Xx Xp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st arI H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap (DelJWA (st := st) AR Z s X)
      (DelJWA (st := st) AR Z s Xx) (DelJWA (st := st) AR Z s Xp) Rd Rz)
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      X (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostDA st AR Z OS σ (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        (DelJWA (st := st) AR Z s X) (DelJWA (st := st) AR Z s Xp) res ⦄ :=
  cnode_delete_refinesWA arI E P Y hrun hcur hvs hvc hT hsub hnul site hCan Hk
    (fun x hkx hj => ⟨⟨L.ksb_wr _ _ _, by rw [LawfulStore.cpu_wr]⟩, hj, hXr x hkx⟩)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv excaps

end

end

end Fl4ProofsA64.P3
