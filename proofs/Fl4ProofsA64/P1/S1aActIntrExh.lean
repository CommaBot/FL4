import Fl4ProofsA64.P1.S1aActExh
import Fl4ProofsA64.P1.S1aCXferTy
import Fl4ProofsA64.P1.S1aActExitNS

/-!
P1 (aarch64, Wave 32 slot 5): **the interrupt entry with an insufficient budget.** `handle_interrupt_entry` is `update_timestamp; check_budget;
handle_interrupt; finish`; the result of `check_budget` is dropped, so with an insufficient budget (a budget-expiry timer interrupt) the
entry charges the budget (timeout fault included, `sched.check_budget.exh`, S1aActExh) and **still handles the interrupt**.

* **`SysPlace.ofXfer2`**: the decode's placement across the two transfers of a timeout-fault walk (`XferSlots2`), with `MdbS` at the end only
  (`SlotTy.ofXfer2`).
* **`syscall.handle_interrupt_entry.exh.entD` / `.exit`**: from an entry state with `¬ BudgetSuff` after `update_timestamp`, the entry ends in an
  exit state. Its per-run premise (`¬ BudgetSuff`, `SysPlace`, [J] `RunVcpuInv` after `update_timestamp`) is instantiated at no concrete state here [V?].
* **`syscall.handle_interrupt_entry.exh.exitX`**: the same from an exit state, with `idle ≠ cur` as a premise.

**Not covered**: an interrupt after an exit that switched to the idle thread with an insufficient budget. `charge_budget` skips the accounting for
`idle_sc` and runs `end_timeslice` only for a schedulable thread; the initial refill of the idle SC (`smp.rs`) was not checked, and the chain lemmas
used (`CanBlock`, `CurRun`) need `idle ≠ cur`. No [S] / [W]; no new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **`SlotTy` across two transfers in a row**, with `MdbS` at the end only (`SlotTy.ofXfer` twice for the capabilities; the links from `MdbS`). -/
theorem SlotTy.ofXfer2 {T Ω Sg Rp Nt : Set U64} {s r : S} (hO : OSOK T Ω Sg OS)
    (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbS st OS r) (X : XferSlots2 st H OS Vc s r) :
    SlotTy st T Ω Sg H Rp Nt OS r := by
  obtain ⟨q, X1, -, X2, -⟩ := X
  have step : ∀ {a b : S}, (∀ z ∈ OS, CapTy T Ω Sg H Rp Nt OS (capA st a z)) → XferSlots st OS a b →
      ∀ z ∈ OS, CapTy T Ω Sg H Rp Nt OS (capA st b z) := by
    intro a b hT X z hz
    rcases X with same | ⟨src, hs, dest, hd, -, -, ⟨q, c, der, new⟩, turned, others⟩
    · rw [same z hz]; exact hT z hz
    · by_cases e1 : z = dest
      · subst e1
        rw [new]
        have D := objects.derive_cap.ty (st := st) q src (capA st a src)
        rw [der] at D
        rcases (WP.spec_ok _).1 D c rfl with e | h
        · rw [e]; exact hT src hs
        · exact capTy_triv (by rcases h with h | h | h <;> simp [h])
      · by_cases e2 : z = src
        · subst e2
          rcases turned with e | ⟨p, b, i, e, i1, -, hd', -⟩
          · rw [e]; exact hT z hz
          · rw [hd']; exact capTy_triv (Or.inr (Or.inr (Or.inr rfl)))
        · rw [others z hz e2 e1]; exact hT z hz
  have cap := step (step (fun z hz => (hT z hz).capTy) X1) X2
  intro z hz
  obtain ⟨l1, l2⟩ := hm.lnk hO hz
  refine SlotOK.ofCap (cap z hz) ?_ fun n e => ?_
  · by_cases e : L.mem r (core.num.U64.wrapping_add z 16#u64) = 0#u64
    · exact Or.inl e
    · exact Or.inr (l1 e)
  · have e' : sxF (L.mem r (core.num.U64.wrapping_add z 24#u64)) = n := okinj ((sext48_eq _).symm.trans e)
    subst e'
    by_cases e0 : NxA st r z = 0#u64
    · exact Or.inl e0
    · exact Or.inr (l2 e0)

/-- **The decode's placement after two transfers** (`SysPlace.ofXfer` for `XferSlots2`). -/
theorem SysPlace.ofXfer2 {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s r : S}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hm : MdbS st OS r) (X : XferSlots2 st H OS Vc s r)
    (hk : L.ksb r = L.ksb s) : SysPlace st H Cs H.frame Rp Nt OS r extra slot :=
  { P with ty := SlotTy.ofXfer2 P.os P.ty hm X, wu := by rw [hk]; exact P.wu }

set_option maxHeartbeats 16000000 in
/-- **The interrupt entry with an insufficient budget, with the exit chain** (module docstring): `check_budget.exh`, then the interrupt and `finish`
as in `handle_interrupt_entry.entD`. -/
theorem syscall.handle_interrupt_entry.exh.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_interrupt_entry
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.schedAct hA a D hs)) (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨⟨Ub1, hs1, D1, k1⟩, hx, Pz, hRV1⟩, hsA1⟩, ck⟩ := h1
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have g := C1 ni1
  have hB := D1.ch.blk
  refine WP.spec_bind (sched.check_budget.exh hA a1 D1.I D1.ch.sys D1.ch.sym hB D1.ch.hks Pz g.2.2.2.2.2.2
    (na_of_act D1.ch.sys hB g.1) (cur_ac hB.2.1 (BlkOK.curMem hB) g.1 g.2.2.2.2.2.2).2
    (CanBlock.ofCur D1.ch.sys hB C1 ni1) hRV1 hsA1 D1.ch.hc0 hx) ?_
  rintro ⟨b, s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨-, P2, hsA2, hRV2, -⟩ := h2
  obtain ⟨Ub2, hs2, D2⟩ := S1aChainD.ofRpPI D1 P2
  have Pz2 := SysPlace.ofXfer2 Pz P2.1.1.sys.stz.1.1.mdbS P2.1.2.2.2.2.2 (RpPI.ksb P2)
  refine WP.spec_bind (WP.spec_and (WP.spec_and (interrupt.handle_interrupt.chainDK hA a2 irq D2 Pz2 hRV2)
    (interrupt.handle_interrupt.rvi hA a2 irq D2.I D2.ch.sys D2.ch.sym D2.ch.blk D2.ch.hks Pz2 hRV2))
    (interrupt.handle_interrupt.schedAct hA a2 irq D2.I D2.ch.sys D2.ch.sym D2.ch.blk D2.ch.hks Pz2 hRV2 hsA2)) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩, hsA3⟩ := h3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsA3 hU (k3.trans ((RpPI.ksb P2).trans k1))) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hsub hx))), c⟩

/-- **The interrupt entry with an insufficient budget, from an entry state, ends in an exit state** (module docstring). -/
theorem syscall.handle_interrupt_entry.exh.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_interrupt_entry.exh.entD hA a irq D hU (SchedAct.ofCurRun hC) hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

/-- **The same from an exit state** (`idle ≠ cur` as a premise; module docstring). -/
theorem syscall.handle_interrupt_entry.exh.exitX (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (E : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, hSE, hsa, hC, -⟩ := E
  refine WP.spec_mono (syscall.handle_interrupt_entry.exh.entD hA a irq D hSE.2.2.2.2.1 hsa hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

set_option maxHeartbeats 16000000 in
/-- **`update_timestamp` from an entry state keeps `SysPlace` and [J] `RunVcpuInv`, and the seven `CurRun` words** (the common part of the per-run premises of the
entries; the witnesses at `S2` combine it with `¬ BudgetSuff`). -/
theorem sched.update_timestamp.entPre (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s) :
    sched.update_timestamp st ar s a ⦃ s1 _ => SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      RunVcpuInv st H.tcbs s1 ∧ CurKeep st s s1 ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  have C := D.ch
  have q1 := C.blk.1.choose_spec.choose_spec
  have hT := sched.update_timestamp.chainDK hA a D
  have hK := sched.update_timestamp.keepS (Vc := Vc) (Vc' := Vc) (Ub' := Uq) (Pt' := Pt) hA a C.sys C.sym C.blk C.del.heap
    C.del.os C.hc0 C.del.vr C.del.wu
  have hu := sched.update_timestamp.rvSt hA a q1.tcbs (q1.nodes _ q1.cur)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and hT hK) hu) (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s2, a2⟩ h
  simp only [WP.uncurry'_pair] at h
  obtain ⟨⟨⟨⟨Ub2, hs2, D2, k2⟩, ⟨⟨-, -, -, ok⟩, -⟩⟩, fu⟩, ck⟩ := h
  exact ⟨Pz.keepO ok k2, hRV.rvSt fu, ck⟩

end Fl4ProofsA64.P1.W7.R.ST
