/-
P3 (aarch64, A64-P3 non-vacuity witness 2, W4, part 2): **a sufficient budget prefix is the identity where the
timestamp rewrites the words it reads.**

`JSyscallA.budgetOkIdA`: at the syscall-entry record, if the stored `CUR_TIME` is the raw read (`hT`), the head refill is
sufficient (`hsuf`, at every spec state the timestamp reaches) and the store rewrites a word it reads to itself (`hwr`),
then `syscall.budget_ok` returns `true` and the same store: `update_timestamp` writes `CUR_TIME := now` and
`CONSUMED := consumed + (now - cur_time)`, and the sufficient `check_budget_restart` changes nothing.

Named premises: `hT` [S], `hsuf` [S] (the witness's), `hwr` (the concrete store); the clock [P], `hC` [P], `hvp` [J] as in
`JSyscallA.budgetOkSysA`. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryBudgetSysA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **A sufficient budget prefix at a fixpoint of the timestamp is the identity** (module docstring). -/
theorem JSyscallA.budgetOkIdA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (C : CounterStepA σ)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hT : (L.curTime s).bv = rawNextA σ.machineState)
    (hsuf : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False))
    (hwr : ∀ b, L.wr s b (L.mem s b) = s) :
    ∃ a1, syscall.budget_ok st ar s a = ok (true, s, a1) ∧ sched.update_timestamp st ar s a = ok (s, a1) := by
  have E0 := J.toJStage3A.yieldQueueA
  have hw := update_timestamp_wordsA E0.sched.toSchedSRN a P hClock
  obtain ⟨⟨s1, a1⟩, e1, now0, hn, -, hs⟩ := spec_existsA hw
  have hnow0 : now0 = L.curTime s := UScalar.eq_of_val_eq (congrArg BitVec.toNat (hn.trans hT.symm))
  have hs1 : s1 = s := by
    have hs' : s1 = L.wr (L.wr s (L.nodeA s layout.node.CUR_TIME) now0) (L.nodeA s layout.node.CONSUMED)
        (core.num.U64.wrapping_add (L.mem s (L.nodeA s layout.node.CONSUMED))
          (core.num.U64.wrapping_sub now0 (L.curTime s))) := hs
    have z : core.num.U64.wrapping_sub now0 (L.curTime s) = 0#u64 := by
      rw [hnow0]
      have hx : (L.curTime s).val < U64.size := by
        have := (L.curTime s).bv.isLt
        simpa [U64.size_def, U64.numBits] using this
      have e : ∀ x c : Nat, x < c → (x + (c - x)) % c = 0 := fun x c h => by
        rw [Nat.add_sub_cancel' (Nat.le_of_lt h)]; exact Nat.mod_self c
      exact UScalar.eq_of_val_eq (by
        simp [core.num.U64.wrapping_sub_val_eq]
        exact e _ _ hx)
    rw [hs', z, SFF.wadd0', hnow0]
    have h1 : L.wr s (L.nodeA s layout.node.CUR_TIME) (L.curTime s) = s := hwr _
    rw [h1]
    exact hwr _
  rw [hs1] at e1
  refine ⟨a1, ?_, e1⟩
  have ts := J.toJStage3A.timestampA J.sact J.noSwitch hvp P hClock hnd J.validTime C J.curInv J.offReady J.actIdle
    hNow hAr
  obtain ⟨⟨s2, a2⟩, e2, σ1, e1σ, J1, sa1, -, V1, CI1, R1, Act1, Cl1, Ent1⟩ := spec_existsA ts
  have eq2 : (s2, a2) = (s, a1) := ok_inj_ff (e2.symm.trans e1)
  obtain ⟨hs2, ha2⟩ := Prod.mk.inj eq2
  obtain ⟨b, dec, spec, off⟩ := spec_existsA
    (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a2 (hmb a2))
  have hb : b = true := by
    have h := hsuf σ1 e1σ
    rw [spec] at h
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).1
  subst hb
  rw [hs2, ha2] at dec
  obtain ⟨code, -⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
  unfold syscall.budget_ok
  rw [e1, bind_ok]
  simp only [uncurry_apply_pair]
  unfold sched.check_budget_restart
  rw [code, bind_ok]
  simp only [uncurry_apply_pair]
  rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) s)]
  simp only [bind_ok, ↓reduceIte]

end

end

end Fl4ProofsA64.P3
