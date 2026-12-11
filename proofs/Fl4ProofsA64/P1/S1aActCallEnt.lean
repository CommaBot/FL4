import Fl4ProofsA64.P1.S1aActCall
import Fl4ProofsA64.P1.S1aActArmEntRv
/-!
P1 (aarch64, A64-P1 Wave-29 slot 5): **the `SysCall` entry keeps `SchedAct`, gives `CurRun` and `RunVcpuInv`**, the `SysCall` twins
of `sendGen.entA` / `entBA` / `entCA` (S1aActArmEnt, S1aActSendRv).

* **`syscall.syscall.callGen.entA`**: over any lookup predicate `Dec` and per-run arm fact `Arm`: the entry's `S1aStepEnt` (hook `hEnt`),
  `SchedAct` and `CurRun` at the exit, given the decode hooks `hKD` (`KDec`) and `hInv` (`InvDec` with `call = true`).
* **`syscall.syscall.callGen.entBA`**: `entA` from the start-state facts (`CurRun`, `idle ≠ cur`, `STATE cur ≠ RUNNING_VM`, [J]
  `RunVcpuInv`); per run only the clock and flag facts and the arm fact. The per-run `CaRun` is discharged by `hRun` (S1aActCall's
  `…Arm.caRun`, `NtfnArm.caRun`).
* **`syscall.syscall.callGen.entCA`**: `RunVcpuInv` at the exit as well.
* **`callC3.entBA`** / **`callC3.entCA`** (arm `NtfnArm ∨ CnCpArm`) and **`callG2.entBA`** / **`callG2.entCA`** (`NtfnArm ∨ G2Arm`).

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

set_option maxHeartbeats 16000000 in
/-- **`SysCall` over any `Dec` / `Arm` keeps `SchedAct` and gives `CurRun`** (module docstring). -/
theorem syscall.syscall.callGen.entA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    {Dec Arm : S → U64 → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (CaQG st ar Dec H Cs OS Ac extra slot s2 a2 ∧
              ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr) ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s)
    (hEnt : CaPreG st ar Dec H Cs OS Ac extra slot s a →
      syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄)
    (hLk : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → InvLk st s2 cptr)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hInv : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → SchedAct st s2 → Dec s2 cptr → Arm s2 cptr →
      ID Ub2 s2 a2 cptr true true true false) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (CaQG st ar Dec H Cs OS Ac extra slot s2 a2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr) ∧ SchedAct st s2)
    (fun s2 a2 _ _ _ k hq => ⟨hq, SchedAct.ofCurKeep hs k⟩) hpre
  have h0 : CaPreG st ar Dec H Cs OS Ac extra slot s a :=
    WP.spec_mono hP fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr.1, hr.2.1.1⟩⟩
  refine WP.spec_mono (WP.spec_and (hEnt h0)
    (syscall.syscall.gen.schedAct hA a syscall.call_range D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  refine WP.spec_mono (WP.spec_and (syscall.dispatch_syscall.callGen.chainDK hA a2 D2 (Dec := Dec) hQ.1
      (fun _ h => hKD D2 h _ _ _ _))
    (syscall.dispatch_syscall.callGen.schedAct a2 D2 hsa fun cptr hc =>
      ⟨hLk (hQ.2 cptr hc), hInv D2 hsa (hQ.1 cptr hc).1 (hQ.2 cptr hc)⟩)) fun r h => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact h

/-- The per-run facts of `callGen.entBA` at the state after `update_timestamp`. -/
theorem CaQG.ofArm {s s2 : S} {a2 : A} {G : capability.Cap → U64 → Prop} {X : S → capability.Cap → U64 → Prop} {Dec Arm : S → U64 → Prop}
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hL : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → SnDecL st G X s2 cptr)
    (hFull : ∀ {s2 : S} {cptr : U64}, SnDecFull st G X H Cs OS U Ac s2 cptr → Dec s2 cptr)
    (hRun : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Dec s2 cptr →
      Arm s2 cptr → CaRun st ar H Cs OS Ac extra slot s2 a2 cptr)
    (d : ∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s2) (Pz2 : SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot)
    (hU2 : UserOK st H.tcbs Cs H.omega H U s2) (k : CurKeep st s s2)
    (hq : RunVcpuInv st H.tcbs s2 ∧ ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr) :
    CaQG st ar Dec H Cs OS Ac extra slot s2 a2 := fun cptr hc => by
  obtain ⟨_, _, D2⟩ := d
  have C2 := hC.of_keep k
  have ni2 := k.ni ni
  have harm := hq.2 cptr hc
  have m := SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL C2 ni2 (k.nvm nvm) hq.1 (hL harm))
  have hd := hFull (SnDecMinX.toFull D2 Pz2 hU2 m)
  exact ⟨hd, SnFlt.ofCur D2.ch.sys D2.ch.blk Pz2 C2 ni2 hq.1, hRun D2 Pz2 (LkDec.ofMinX D2 Pz2 hU2 m) hd harm⟩

set_option maxHeartbeats 16000000 in
/-- **`callGen.entA` from the start-state facts** (module docstring). -/
theorem syscall.syscall.callGen.entBA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    {G : capability.Cap → U64 → Prop} {X : S → capability.Cap → U64 → Prop} {Dec Arm : S → U64 → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr ⦄ ⦄ ⦄ ⦄)
    (hL : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → SnDecL st G X s2 cptr)
    (hFull : ∀ {s2 : S} {cptr : U64}, SnDecFull st G X H Cs OS U Ac s2 cptr → Dec s2 cptr)
    (hLk : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → InvLk st s2 cptr)
    (hRun : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Dec s2 cptr →
      Arm s2 cptr → CaRun st ar H Cs OS Ac extra slot s2 a2 cptr)
    (hEnt : CaPreG st ar Dec H Cs OS Ac extra slot s a →
      syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hInv : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → SchedAct st s2 → Dec s2 cptr → Arm s2 cptr →
      ID Ub2 s2 a2 cptr true true true false) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr)
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (CaQG st ar Dec H Cs OS Ac extra slot s2 a2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr))
    (fun s2 a2 d Pz2 hU2 k hq => ⟨CaQG.ofArm hC ni nvm hL hFull hRun d Pz2 hU2 k hq, hq.2⟩) hR
  exact syscall.syscall.callGen.entA hA a D Pz hP hU hs hEnt hLk hKD hInv

set_option maxHeartbeats 8000000 in
/-- **A `SysCall` entry also gives `RunVcpuInv` at the exit** (`sendGen.entCA`'s `SysCall` twin). -/
theorem syscall.syscall.callGen.entCA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    {G : capability.Cap → U64 → Prop} {X : S → capability.Cap → U64 → Prop} {Dec Arm : S → U64 → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr ⦄ ⦄ ⦄ ⦄)
    (hL : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → SnDecL st G X s2 cptr)
    (hFull : ∀ {s2 : S} {cptr : U64}, SnDecFull st G X H Cs OS U Ac s2 cptr → Dec s2 cptr)
    (hRun : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Dec s2 cptr →
      Arm s2 cptr → CaRun st ar H Cs OS Ac extra slot s2 a2 cptr)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    {Post : S → Prop} (hPost : syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => Post s' ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => Post s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr)
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU (Q' := CaQG st ar Dec H Cs OS Ac extra slot)
    (fun s2 a2 d Pz2 hU2 k hq => CaQG.ofArm hC ni nvm hL hFull hRun d Pz2 hU2 k hq) hR
  refine WP.spec_mono (WP.spec_and hPost (syscall.syscall.gen.rv hA a syscall.call_range D Pz hP
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := Dec) hQ
      (fun _ h => hKD D2 h _ _ _ _)))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h

/-! ## The arm families -/

set_option maxHeartbeats 16000000 in
/-- **`SysCall` over the C3 gate on the Notification signal and CNode `Copy` / `Mint` arms, from the start-state facts.** -/
theorem syscall.syscall.callC3.entBA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := SnArmC3)
    (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    (fun h => SnDecFull.toC3' h) (fun h => h.elim InvLk.ofNtfn InvLk.ofCnCp)
    (fun D2 Pz2 hLk2 hd harm => harm.elim (fun h => NtfnArm.caRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.caRun D2 Pz2 hLk2 (KDec.ofSnC3' hA D2 hd _ _ _ _) h)
    (fun h => syscall.syscall.callC3.entK' hA a D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (fun D2 hsa h harm => harm.elim (fun hn => InvDec.ofNtfnC hA D2 (KDec.ofSnC3' hA D2 h _ _ _ _) h.lk hsa hn)
      fun hc => InvDec.ofCnCpC D2 (KDec.ofSnC3' hA D2 h _ _ _ _) h.lk hsa hc)

set_option maxHeartbeats 16000000 in
/-- **`SysCall` over the G2 gate on the Notification signal, `SetTLSBase`, `SetFlags` and Domain arms, from the start-state facts.** -/
theorem syscall.syscall.callG2.entBA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ G2Arm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ G2Arm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))))
      SnDecL.ofG2) (fun h => SnDecFull.toG2' h) (fun h => h.elim InvLk.ofNtfn InvLk.ofG2)
    (fun D2 Pz2 hLk2 hd harm => harm.elim (fun h => NtfnArm.caRun hA D2 Pz2 hLk2 h)
      fun h => h.elim (fun h => TlsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
        fun h => h.elim (fun h => FlagsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
          fun h => DomainArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
    (fun h => syscall.syscall.callG2.entK hA a D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (fun D2 hsa h harm => harm.elim (fun hn => InvDec.ofNtfnC hA D2 (KDec.ofSnG2 hA D2 h _ _ _ _) h.lk hsa hn)
      fun hg => InvDec.ofG2C hA D2 h hsa hg)

set_option maxHeartbeats 16000000 in
/-- **`callC3.entBA` plus `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.callC3.entCA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.callGen.entCA hA a D Pz hU hC ni nvm hRV (G := SnArmC3)
    (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    (fun h => SnDecFull.toC3' h)
    (fun D2 Pz2 hLk2 hd harm => harm.elim (fun h => NtfnArm.caRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.caRun D2 Pz2 hLk2 (KDec.ofSnC3' hA D2 hd _ _ _ _) h)
    (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (syscall.syscall.callC3.entBA hA a D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
/-- **`callG2.entBA` plus `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.callG2.entCA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ G2Arm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.callGen.entCA hA a D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ G2Arm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))))
      SnDecL.ofG2) (fun h => SnDecFull.toG2' h)
    (fun D2 Pz2 hLk2 hd harm => harm.elim (fun h => NtfnArm.caRun hA D2 Pz2 hLk2 h)
      fun h => h.elim (fun h => TlsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
        fun h => h.elim (fun h => FlagsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
          fun h => DomainArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
    (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (syscall.syscall.callG2.entBA hA a D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
