import Fl4ProofsA64.P1.S1aActSend
import Fl4ProofsA64.P1.S1aActRv

/-!
P1 (aarch64, A64-P1 Wave-28 slot 1): **[J] `RunVcpuInv` at the exit of the `Send` / `NBSend` entries**.

* **`syscall.syscall.gen.rv`**: the entry walk with `RunVcpuInv` through `finish` (`finish.rvi`); the dispatch hook is
  `gen.chainK`'s, whose conclusion already has `RunVcpuInv`. Re-walks `gen.chainK` (`S1aKsbGen`).
* **`syscall.syscall.sendGen.entCA`**: for any gate `G`, decode predicate `Dec` and per-run arm fact `Arm`: whatever a `Send` / `NBSend`
  entry theorem gives at the exit (`hPost`), `RunVcpuInv` holds there too, from the start-state facts. The hooks `hL`, `hFull`, `hRun`,
  `hKD` are those an `entBA`-shaped theorem takes.
* **`syscall.syscall.send.entCN`**: `send.entBN`'s premises (the Notification signal arm) give `SchedAct`, `CurRun` and `RunVcpuInv`.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) gives `RunVcpuInv` at the exit** over any dispatch that does. -/
theorem syscall.syscall.gen.rv (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainDK (Q := Q) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, ⟨Ub2, hs2, D2, k2⟩, hQ⟩
  subst hb
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind (hd hQ D2) ?_
  rintro ⟨s3, a3⟩ ⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩
  refine WP.spec_bind (syscall.finish.rvi hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  exact (WP.spec_ok _).2 hr

set_option maxHeartbeats 8000000 in
/-- **The entry prefix of a `Send` / `NBSend` entry from the start-state facts**: the post-prefix state satisfies `SnQG`. -/
theorem syscall.syscall.sendGen.pre (hA : P0.ArchTotal ar) {s : S} (a : A) {blk : Bool}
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
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Arm s2 cptr →
      SnRun st ar H Cs OS Ac extra slot blk s2 a2 cptr) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SnQG st ar Dec H Cs OS Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr)
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  exact syscall.prefix.addKeep hA a D Pz hU (Q' := SnQG st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 a2 d Pz2 hU2 k hq cptr hc => by
      obtain ⟨_, _, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      have harm := hq.2 cptr hc
      have m := SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL C2 ni2 (k.nvm nvm) hq.1 (hL harm))
      exact ⟨hFull (SnDecMinX.toFull D2 Pz2 hU2 m), fun _ => SnFlt.ofCur D2.ch.sys D2.ch.blk Pz2 C2 ni2 hq.1,
        hRun D2 Pz2 (LkDec.ofMinX D2 Pz2 hU2 m) harm⟩) hR

set_option maxHeartbeats 8000000 in
/-- **A `Send` / `NBSend` entry also gives `RunVcpuInv` at the exit** (module docstring). -/
theorem syscall.syscall.sendGen.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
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
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Arm s2 cptr →
      SnRun st ar H Cs OS Ac extra slot blk s2 a2 cptr)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    {Post : S → Prop} (hPost : syscall.syscall st ar s a number false ⦃ _ s' _ => Post s' ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => Post s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hP := syscall.syscall.sendGen.pre hA a D Pz hU hC ni nvm hRV hpre hL hFull hRun
  refine WP.spec_mono (WP.spec_and hPost (syscall.syscall.gen.rv hA a (syscall.send_range hnum) D Pz hP
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := Dec) hQ
      (fun _ h => hKD D2 h _ _ _ _)))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h

set_option maxHeartbeats 8000000 in
/-- **The `Send` / `NBSend` entry on a Notification signal gives `SchedAct`, `CurRun` and `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.send.entCN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → NtfnArm st s2 cptr) ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_mono (syscall.syscall.sendGen.entCA hA a hnum D Pz hU hC ni nvm hRV (G := SnArm)
    (Dec := fun s c => SnDec st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c) hpre
    (fun harm r1 cap buf info e er ec _ _ _ => by
      obtain ⟨r1', nn, b, rv, _, _, _, hlk, hcap, -⟩ := harm
      rw [er] at hlk
      cases ok_inj_ff hlk
      rw [ec] at hcap
      exact ⟨Or.inl ⟨nn, b, true, rv, ok_inj_ff hcap⟩, trivial⟩)
    (fun h => SnDecFull.toSn h) (fun D2 Pz2 hLk h => NtfnArm.snRun hA D2 Pz2 hLk h)
    (fun D2 h _ _ _ _ => KDec.ofSn hA D2 h _ _ _ _)
    (syscall.syscall.send.entBN hA a hnum D Pz hU hC ni nvm hRV hpre)) fun r h => ?_
  obtain ⟨x, y, z⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

end Fl4ProofsA64.P1.W7.R.ST
