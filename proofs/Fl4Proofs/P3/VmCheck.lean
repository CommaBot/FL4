/-
P3 (line mmuAD, gen 42b81, item 4 step 1): **`vcpu::check` at `VmEptState`, paired with `vmCheckF`** (the exit's
VCPU check of `finish`, spec `fl4KernelExitVF`'s last step), without routing through `JAtZV3`.

* P3/JAtZV3Check's `vcpu::check` proof is generalised in place over the record (`vmCheckNPG` / `vmCheckG`, taking
  `VmBase` of the record, a report step `CkRep` and the notification idling `CkIdle`; `JAtZV3.checkNP` /
  `JAtZV3.checkJ` their instances, statements unchanged; `JAtZB.repCur` the base form of `JAtZV3.repCur`).
* **`VmEptState.ntfnIdle`**: FL4's `set_state(NTFN_IDLE)` of an active notification at `VmEptState` — a native step
  (`set_idle_relI`, P1's `ntfn_idle_all`, `JAtZB.signal_badge_post`, the footprint by `JAtZB.badgeN`,
  `VmEptState.ofNat`).
* `VmEptState.ckRep` (P3/EptReport's `VmEptState.reportJ3`), `VmEptState.ckIdle`.
* **`VmEptState.checkJ`**: FL4's `vcpu.check t` of the current thread `t` at `VmEptState`: one outcome
  `vmCheckF t σ = {((), σ')}`, `VmEptState` after (the same `Z`, `H`, `Cs`, `D`), the arch state unchanged.
  **`VmEptState.checkCur`**: the same for the thread `sched.cur_thread` reads (what `finish` checks).

Premises: [P] `ZvVirtAgree arI`, `P0.ArchTotal arI` (those of `VmEptState.reportJ3`). No named premise; no existing
statement changed. New file.
-/
import Fl4Proofs.P3.VmSignal
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **An active notification made idle at `VmEptState`** (module docstring). -/
theorem VmEptState.ntfnIdle (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N)
    {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x)) {b0 : Fl4Spec.Badge}
    (hact : x.ntfnObj = .activeNtfn b0) :
    obj.Ntfn.set_state st n s obj.NTFN_IDLE ⦃ s1 =>
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s1 a
        (updK σ n.bv (.notification (Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x))) ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  refine WP.spec_mono (P1.obj.Ntfn.set_state.val s n _) fun s1 e1 => ?_
  subst e1
  obtain ⟨hR2, hW2, hS2⟩ := set_idle_relI B.ip hI.1 hn hk hact
  have hnH : n ∈ P1.Heap.ntfns H := B.zH.2.2.2 n hn
  have hx := hI.1.toN.at_ntfn hn hk
  have hst : L.epState s n = 2#u64 := by
    rw [epState_eq, stOf_active hx.obj hact, P1.ntfn_active_val]
  obtain ⟨⟨Q0, R0, h0'⟩, hB0, hX0, hS0, hSg0⟩ := B.blk
  obtain ⟨h2, hB2, hX2, hS2', hSg2, -⟩ := P1.ntfn_idle_all h0' hB0 hX0 hS0 hSg0 hnH hst
  have hrel : SingleRelI (st := st) Z.N Z.T Z.E Z.R Z.B s σ
      ({((), updK σ n.bv (.notification (Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x)))}, False) _ :=
    ⟨_, rfl, hR2, hS2, hW2, NoBlock.ntfnUpd _ _ _⟩
  obtain ⟨σ', h1, -, B'⟩ := B.signal_badge_post (y := Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x) hn hk
    (by rw [hact]; intro l e; cases e) (fun l e => by simp [Fl4Spec.ntfnObjUpdate] at e) rfl rfl rfl hrel
    ⟨⟨Q0, R0, h2⟩, hB2, hX2, hS2', hSg2⟩
  have e : σ' = updK σ n.bv (.notification (Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x)) :=
    (congrArg Prod.snd (Set.singleton_injective (Prod.mk.inj h1).1)).symm
  subst e
  exact J.ofNat (V' := Z.vs) B' (B.badgeN hk hrel)

theorem VmEptState.ckRep (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) :
    CkRep st arI Z.th fun Ac Lst s a σ => VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ :=
  fun J _ ht hrun b => WP.spec_mono (J.reportJ3 hA hVA ht hrun b) fun _ ⟨σr, Ac', Lst', h1, J', _, _⟩ =>
    ⟨σr, Ac', Lst', h1, J'⟩

theorem VmEptState.ckIdle :
    CkIdle st Z.N fun Ac Lst s a σ => VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ :=
  fun J _ hn _ hk _ hact => WP.spec_mono (J.ntfnIdle hn hk hact) fun _ J' => ⟨_, _, J'⟩

/-- **`vcpu::check` of the current thread at `VmEptState`, paired with `vmCheckF`** (module docstring). -/
theorem VmEptState.checkJ (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : Z.th t = some .tcb)
    (hcur : σ.curThread = t.bv) :
    vcpu.check st arI s a t ⦃ r => ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.vmCheckF (Z := Unit) t.bv σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧ r.2 = a ⦄ :=
  vmCheckG (P := fun Ac Lst s a σ => VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) VmEptState.toB
    (VmEptState.ckRep hA hVA) VmEptState.ckIdle J ht hcur

/-- **`vcpu::check` of the thread `sched.cur_thread` reads, at `VmEptState`** (module docstring). -/
theorem VmEptState.checkCur (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (hct : sched.cur_thread st s = ok t) :
    vcpu.check st arI s a t ⦃ r => ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.vmCheckF (Z := Unit) σ.curThread σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧ r.2 = a ⦄ := by
  obtain ⟨hcur, -⟩ := J.1.1.curEq hct
  rw [hcur]
  exact J.checkJ hA hVA (J.1.1.thTcb (TopSR.cur_mem J.1.1.xtop.fin.1 hcur.symm)) hcur

end

end

end Fl4Proofs.P3
