/-
# P2 (P2-A64S gen 6, AArch64): `ReadOnce` of the syscall entry's tree, but the accepted ReplyRecv run

x86_64 `SlOnce.lean`'s `sl_hro` over the AArch64 P2 chain (the `Pre` of `sl_localPathG`, P2/ProgGenSyLP.lean, with
its entry bundles `SlPreB` / `SlEntJ` / `SlHereJ` / `SlAccK` and the new [J] `SlNUK`), by cases on the entry
state's own run and the decided thread's home:

* **accepted, trap arm**: guarded on `SlRS s ∧ NU K` (`sl_acc` met with `sl_trap_acc_guardN`, P2/SlNUF.lean);
* **declined, decided thread homed here**: `sl_home` met with `sl_dec_guardN`;
* **decided thread homed elsewhere**: the walks `sl_once_trap_away` / `sl_once_rr_away` (P2/SlOnceA.lean, SlOnceB);
* **accepted, ReplyRecv arm**: an alternative's run is the entry's (`once_agree` on `SlRS s`), so `Once` there is
  `Once` at the entry: **`hRR`** [W] (`SlRROnce`), discharged in P2/SlOnceT2.lean (`sl_rr_once`).

* `SlRROnce`; **`sl_hro`**: `hro` of `sl_localPathG` from `hRR` [W] and `hNk` [J] (`SlNUK` at every `Pre` state),
  with `sl_localPathG`'s own premises.
-/
import Fl4ProofsA64.P2.SlOnceB
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

variable (st) in
/-- **`Once` of an accepted ReplyRecv run at its own entry state** [W] (as x86_64's `SlRROnce`, at the `Pre`
states `P`; the run reads the replier's IPC buffer, user words). -/
def SlRROnce (P : S → Prop) (Locks : S → U64 → Prop) (n : I64) (found : U64 × U64) (K : KLayout) : Prop :=
  ∀ s a s1 a1, P s → ¬ SlTrap st s → syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1) →
    Once st ar (SlRS (st := st) K Locks s) (· ∈ K.user) ∅ ∅ (R.syscall.handle_syscall_local n found) s a

set_option maxHeartbeats 4000000 in
/-- **`hro` of `sl_localPathG`** (module docstring). Premises: `sl_localPathG`'s (`hSt`, `hA`, `hK`, `hX`, `hm`,
`hSe`, `hUu`, `a0`, `hPE`, `hEj`, `hHj`, `hAk`), `hNk` [J] and `hRR` [W]. -/
theorem sl_hro (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K)
    (hm : Fl4ProofsA64.P2.E2E.MasksWr st) (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s)
    (hRR : SlRROnce st ar P Locks n found K) :
    ReadOnce st ar (R.syscall.handle_syscall_local n found) (OwnMap.cls K) (OwnMap.ko K m0)
      (· ∈ K.user) P (SlRS (st := st) K Locks) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hSe
  subst e0; subst e1; subst e2; subst e3; subst e4; subst e5
  intro s s' a r hP Al h
  have hp : ∀ (mm : machine.Store S) (x : S) (a : A),
      syscall.handle_syscall_local mm ar x a n found = interp mm ar (R.syscall.handle_syscall_local n found) x a :=
    fun mm x a => congrFun (congrFun (sl_isProg S n found A ar mm) x) a
  have F := slOF_of ar hSt hA hK hX hUu a0 (hPE s hP) (hEj s hP) (hHj s hP) (hAk s hP) (hNk s hP)
  obtain ⟨⟨b0, s1, a1⟩, h0, -⟩ :=
    spec_ex_fd (Fl4ProofsA64.P0.syscall.handle_syscall_local.p0 st ar s a n found L.total hA)
  cases b0
  · -- declined at the entry
    by_cases hh : L.mem s (affA (slThr st found.1 s)) = L.cpu s
    · have g1 := sl_home ar hA F.P F.I F.D h0 Bool.false_ne_true hh
      have g2 := sl_dec_guardN ar hA F h0 Bool.false_ne_true
      rw [hp] at g1 g2
      exact sl_once_accN ar hm (W0 := fun q => SlDS (L := L) s q ∧ True)
        (fun w hw => (SlDS.ws F.P.preG hw.1).1) Al
        (interp_guard_meet _ (sl_noZero n found) s a _ g1 g2)
    · obtain ⟨rp, ep⟩ := found
      by_cases hS : SlTrap st s
      · exact sl_once_trap_away ar hA F Al hS hh h
      · exact sl_once_rr_away ar hA F Al hS hh h
  · -- accepted at the entry
    have g1 := sl_acc ar hA F.P h0
    by_cases hS : SlTrap st s
    · have g2 := sl_trap_acc_guardN ar hA F hS h0
      rw [hp] at g1 g2
      exact sl_once_accN ar hm (W0 := fun q => SlWS (st := st) K Locks s q ∧ True)
        (fun w hw => hw.1.1) Al (interp_guard_meet _ (sl_noZero n found) s a _ g1 g2)
    · rw [hp] at g1
      exact once_agree hm (R0 := SlRS (st := st) K Locks s) (W0 := SlWS (st := st) K Locks s)
        (fun w hw => hw.1) (fun w hw => hw.1) _ (sl_noZero n found) s s' a _ ∅ ∅ Al.ksb Al.cpu Al.masks Al.read g1
        (hRR s a s1 a1 hP hS h0)

end

end Fl4ProofsA64.P2.PathObl
