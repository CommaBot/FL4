import Fl4ProofsA64.P1.S1aActEntDGen

/-!
P1 (aarch64, A64-P1 Wave-30 slot 1): **`.entD` for each entry family** that has an `.entCA` / `.entCN` / `.entCS` (`Yield`'s is `yield.entD`,
W29). Each takes its family's premises unchanged and gives `S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv` and the chain with `DelIn`
at the exit.

* `Send` / `NBSend`: **`sendC3.entD`** (Notification signal, CNode `Copy` / `Mint`), **`sendG2.entD`** (Notification signal, `SetTLSBase`,
  `SetFlags`, Domain), **`sendE.entD`** (Endpoint). **`sendC.entD`** and **`send.entD`** (Notification signal alone) have premises that
  imply `sendC3.entD`'s.
* `Call`: **`callC3.entD`**, **`callG2.entD`**, **`callE.entD`**.
* receive: **`recv.entDN`** (`recv.entCN`'s arms), **`recv.entDS`** (`recv.entCS`'s arms).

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
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')
local notation "SendNum" number:max blk:max =>
  ((number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
local notation "RecvNum" number:max blk:max rep:max =>
  ((number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
    (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
    (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
    (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))

set_option maxHeartbeats 16000000 in
theorem syscall.syscall.sendC3.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : SendNum number blk) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ CnCpArm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.sendGen.entD hA a hnum D Pz hU hC ni nvm hRV (G := SnArmC3)
    (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    (fun h => SnDecFull.toC3' h)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h) fun h => CnCpArm.snRun D2 Pz2 hLk2 h)
    (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (syscall.syscall.sendC3.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

theorem syscall.syscall.sendC.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : SendNum number blk) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ CnCpArm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.sendC3.entD hA a hnum D Pz hU hC ni nvm hRV hpre

theorem syscall.syscall.send.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : SendNum number blk) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.sendC3.entD hA a hnum D Pz hU hC ni nvm hRV (hpre.mono fun _ _ h c e => Or.inl (h c e))

set_option maxHeartbeats 16000000 in
theorem syscall.syscall.sendG2.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : SendNum number blk) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ G2Arm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.sendGen.entD hA a hnum D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ G2Arm st s c) hpre
    (fun h => h.elim
      (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))))
      SnDecL.ofG2)
    (fun h => SnDecFull.toG2' h)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => h.elim (fun h => TlsArm.snRun hA D2 Pz2 hLk2 h)
        fun h => h.elim (fun h => FlagsArm.snRun hA D2 Pz2 hLk2 h) fun h => DomainArm.snRun hA D2 Pz2 hLk2 h)
    (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (syscall.syscall.sendG2.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
theorem syscall.syscall.sendE.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : SendNum number blk) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => EpArm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.sendGen.entD hA a hnum D Pz hU hC ni nvm hRV (G := SnArmE)
    (Dec := fun s c => SnDecE st H Cs OS U Ac s c) (Arm := fun s c => EpArm st s c) hpre
    (fun h => SnDecL.ofEp h) (fun h => SnDecFull.toE h)
    (fun D2 Pz2 hLk2 harm => EpArm.snRun hA D2 Pz2 hLk2 harm)
    (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (syscall.syscall.sendE.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
theorem syscall.syscall.callC3.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ CnCpArm st s c)) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := SnArmC3)
    (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    (fun h => SnDecFull.toC3' h)
    (fun D2 Pz2 hLk2 hd harm => harm.elim (fun h => NtfnArm.caRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.caRun D2 Pz2 hLk2 (KDec.ofSnC3' hA D2 hd _ _ _ _) h)
    (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (syscall.syscall.callC3.entBA hA a D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
theorem syscall.syscall.callG2.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ G2Arm st s c)) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ G2Arm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))))
      SnDecL.ofG2) (fun h => SnDecFull.toG2' h)
    (fun D2 Pz2 hLk2 hd harm => harm.elim (fun h => NtfnArm.caRun hA D2 Pz2 hLk2 h)
      fun h => h.elim (fun h => TlsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
        fun h => h.elim (fun h => FlagsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
          fun h => DomainArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) h)
    (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (syscall.syscall.callG2.entBA hA a D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
theorem syscall.syscall.callE.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => EpArm st s c)) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := SnArmE)
    (Dec := fun s c => SnDecE st H Cs OS U Ac s c) (Arm := fun s c => EpArm st s c) hpre
    (fun h => SnDecL.ofEp h) (fun h => SnDecFull.toE h)
    (fun D2 Pz2 hLk2 hd harm => EpArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnE hA D2 hd _ _ _ _) harm)
    (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (syscall.syscall.callE.entBA hA a D Pz hU hC ni nvm hRV hpre)

theorem syscall.syscall.recv.entDN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : RecvNum number blk rep) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (fun s2 a2 => (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ RecvN st H ar s2 a2)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.recv.entDP hA a hnum D Pz hU hC ni nvm hRV (Arm := fun s2 a2 => RecvN st H ar s2 a2)
    (fun D2 Pz2 _ hs2 hc _ h3 hRV2 hvm hRS => RecvN.harm hA D2 Pz2 hs2 hc h3 hRV2 hvm hRS) hpre

theorem syscall.syscall.recv.entDS (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : RecvNum number blk rep) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (fun s2 _ => (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ RecvA st s2)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.recv.entDP hA a hnum D Pz hU hC ni nvm hRV (Arm := fun s2 _ => RecvA st s2)
    (fun {_ _ a2} D2 Pz2 hU2 hs2 hc hrun h3 hRV2 hvm hRS =>
      syscall.handle_recv.sndr hA a2 blk rep D2 Pz2 hU2 hs2 hc hrun h3 hRV2 hvm hRS) hpre

end Fl4ProofsA64.P1.W7.R.ST
