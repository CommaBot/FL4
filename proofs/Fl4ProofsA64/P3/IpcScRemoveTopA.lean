/-
P3 (AArch64): full reply removal via a head pop, a live stack cut, or a detached splice.
[P] The caller supplies ScReplyCovA for the removed reply. The joint SC heap
coverage witness ScCovA implies it. [S] A head pop that returns an SC uses the
local donation scope of reply_pop_relA.
-/
import Fl4ProofsA64.P3.IpcScRemoveCutA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem replyRemoveAtHeadA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {rest : List U64} (hl : stack sc = r :: rest)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hpost : ∀ σ', ((replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
      schedContextDonate (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr t)) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc rest) ∧
      ReplyIsolatedA (L.mem out.1) Z.C (Function.update stack sc rest) r ⦄ := by
  obtain ⟨rwNext, decNext, _⟩ := replyHeadWordsA H PE HS hc hl
  have nx := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans (congrArg ok decNext)
  have hh := nx_head1 (L.mem s (rNextA r))
  rw [decNext, ← rwNext] at hh
  rw [replyRemoveHeadProgramA (ar := ar) s a r t sc nx hsc0 hh]
  obtain ⟨⟨x, n, hk, hL⟩, _⟩ := HS.stackRel sc hc
  have hm : r ∈ stack sc := by simp [hl]
  rw [replyRemoveSomeA hkr hb (HS.scWithReply_some hc hm cov) hk hkt, hL]
  exact reply_pop_relA (ar := ar) a H P PE HE HS hc hsc0 ht hl hkt hkr hb hst hq hlocal hpost

/-- Refine l4v reply_remove with the caller's [P] reply-specific SC coverage.
The head case takes the same [S] donation facts as reply_pop_relA. -/
theorem reply_remove_relA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T) (cov : ScReplyCovA Z.C m σ (specPtr r))
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hpost : ∀ sc ∈ Z.C, (stack sc).head? = some r → ∀ σ',
      ((replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
        schedContextDonate (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr t)) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack' r ⦄ := by
  classical
  by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
  · refine WP.spec_mono (replyRemoveDetachedRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hr ht hd
      cov hkt hkr hb hst hq) ?_
    rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
    exact ⟨ha, σ', stack, hu, hS, hE, hR, hi⟩
  · have hLive : ∃ sc ∈ Z.C, r ∈ stack sc := by push_neg at hd; exact hd
    obtain ⟨sc, hc, hm⟩ := hLive
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
    cases k with
    | zero =>
        have hh : (stack sc).head? = some r := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, he]
        obtain ⟨rest, hl⟩ : ∃ rest, stack sc = r :: rest := by
          cases ee : stack sc with
          | nil => rw [ee] at hh; cases hh
          | cons d l =>
              rw [ee] at hh
              cases hh
              exact ⟨l, rfl⟩
        refine WP.spec_mono (replyRemoveAtHeadA (ar := ar) a H P PE HE HS hc (hsc0 sc hc hh) ht hl cov
          hkt hkr hb hst hq (hlocal sc hc hh) (hpost sc hc hh)) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        exact ⟨ha, σ', Function.update stack sc rest, hu, hS, hE, hR, hi⟩
    | succ k =>
        refine WP.spec_mono (replyRemoveCutRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hc ht hk he cov
          hkt hkr hb hst hq) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        exact ⟨ha, σ', Function.update stack sc ((stack sc).take (k + 1)), hu, hS, hE, hR, hi⟩

end
end Fl4ProofsA64.P3.Endp
