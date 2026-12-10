import Fl4ProofsA64.P1.S1aActCallE
import Fl4ProofsA64.P1.S1aActRecvD
import Fl4ProofsA64.P1.S1aActExit

/-!
P1 (aarch64, A64-P1 Wave-30 slot 1): **the `.entD` form of the `Send`, `Call` and receive entries** (the chain with `DelIn` at the exit).

* **`S1aPre st ar s a Q`**: an entry's per-run prefix premise (the prefix returns, the trap flag is clear, `BudgetSuff`, and `Q` after
  `update_timestamp`); **`S1aPre.mono`**: weaker `Q`.
* **`sendGen.entD`**, **`callGen.entD`**: over the same hooks as `sendGen.entCA` / `callGen.entCA`: `S1aStepEnt`, `SchedAct`, `CurRun`,
  [J] `RunVcpuInv` and `∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD …` at the exit. Over `gen.chainKD`.
* **`recv.entDP`**: the same for a receive over any per-run arm (`recv.entP`'s hooks).

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start; each entry's per-run premise. No `[S]`.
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
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')

/-- **An entry's per-run prefix premise** (module docstring). -/
abbrev S1aPre {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (s : S) (a : A)
    (Q : S → A → Prop) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄

theorem S1aPre.mono {s : S} {a : A} {Q Q' : S → A → Prop} (h : S1aPre st ar s a Q) (m : ∀ s2 a2, Q s2 a2 → Q' s2 a2) :
    S1aPre st ar s a Q' :=
  WP.spec_mono h fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
    ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      exact ⟨hr.1, m _ _ hr.2⟩⟩

/-- The arm condition `Arm` on the invoked cptr, read after the prefix. -/
abbrev S1aCapArm {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (Arm : S → U64 → Prop) (s2 : S) (_ : A) :
    Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr

set_option maxHeartbeats 8000000 in
/-- **A `Send` / `NBSend` entry with the chain at the exit** (module docstring). -/
theorem syscall.syscall.sendGen.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    {G : capability.Cap → U64 → Prop} {Dec Arm : S → U64 → Prop} (hpre : S1aPre st ar s a (S1aCapArm st Arm))
    (hL : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → SnDecL st G XnoneG s2 cptr)
    (hFull : ∀ {s2 : S} {cptr : U64}, SnDecFull st G XnoneG H Cs OS U Ac s2 cptr → Dec s2 cptr)
    (hRun : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Arm s2 cptr →
      SnRun st ar H Cs OS Ac extra slot blk s2 a2 cptr)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hPost : syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ := by
  have hP := syscall.syscall.sendGen.pre hA a D Pz hU hC ni nvm hRV hpre hL hFull hRun
  refine WP.spec_mono (WP.spec_and
    (syscall.syscall.sendGen.entCA hA a hnum D Pz hU hC ni nvm hRV hpre hL hFull hRun hKD
      (Post := fun s' => S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') hPost)
    (syscall.syscall.gen.chainKD hA a (syscall.send_range hnum) D Pz hP
      (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := Dec) hQ
        (fun _ h => hKD D2 h _ _ _ _)))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, Ac', Ub', hs, c, -⟩ := h
    exact ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', hs, c⟩

set_option maxHeartbeats 8000000 in
/-- **A `SysCall` entry with the chain at the exit** (module docstring). -/
theorem syscall.syscall.callGen.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    {G : capability.Cap → U64 → Prop} {Dec Arm : S → U64 → Prop} (hpre : S1aPre st ar s a (S1aCapArm st Arm))
    (hL : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → SnDecL st G XnoneG s2 cptr)
    (hFull : ∀ {s2 : S} {cptr : U64}, SnDecFull st G XnoneG H Cs OS U Ac s2 cptr → Dec s2 cptr)
    (hRun : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Dec s2 cptr →
      Arm s2 cptr → CaRun st ar H Cs OS Ac extra slot s2 a2 cptr)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hPost : syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ED s' ⦄ := by
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧ S1aCapArm st Arm s2 a2) (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU (Q' := CaQG st ar Dec H Cs OS Ac extra slot)
    (fun s2 a2 d Pz2 hU2 k hq => CaQG.ofArm hC ni nvm hL hFull hRun d Pz2 hU2 k hq) hR
  refine WP.spec_mono (WP.spec_and
    (syscall.syscall.callGen.entCA hA a D Pz hU hC ni nvm hRV hpre hL hFull hRun hKD
      (Post := fun s' => S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') hPost)
    (syscall.syscall.gen.chainKD hA a syscall.call_range D Pz hP
      (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := Dec) hQ
        (fun _ h => hKD D2 h _ _ _ _)))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, Ac', Ub', hs, c, -⟩ := h
    exact ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **A receive entry with the chain at the exit, over any per-run arm** `Arm` (module docstring). -/
theorem syscall.syscall.recv.entDP (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s) {Arm : S → A → Prop}
    (harm : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, CD Ub2 s2 → SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot →
      UserOK st H.tcbs Cs H.omega H U s2 → SchedAct st s2 → CanBlock st H.tcbs Ac s2 (L.curW s2) →
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE → (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) →
      RunVcpuInv st H.tcbs s2 → L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM → Arm s2 a2 →
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄)
    (hpre : S1aPre st ar s a (fun s2 a2 => (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ Arm s2 a2)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ := by
  have hP := syscall.syscall.recv.pre hA a D Pz hU hC ni nvm hRV harm hpre
  refine WP.spec_mono (WP.spec_and
    (syscall.syscall.recv.entP hA a hnum D Pz hU hC ni nvm hRV harm hpre)
    (syscall.syscall.gen.chainKD hA a (syscall.recv_range hnum) D Pz hP
      (fun hQ D2 => WP.spec_mono (syscall.dispatch_syscall.recv.pre hA hnum hQ D2) fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact ⟨h.1, h.2.1⟩))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨h1, Ac', Ub', hs, c, -⟩ := h
    exact ⟨h1, Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
