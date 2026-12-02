/-
P3 (AArch64): the concrete write footprint of `reply_remove` as one statement.

Dispatch is the same as `reply_remove_relA`: a reply on no SC stack is a
detached splice, a reply at an SC's stack head is a pop, and a reply below
the head is a cut. The post is `WritesIn` over `ReplyFootW`, the endpoint
words, the MCS (SC and scheduler) words and the reply link words. The
hypotheses are those of `reply_remove_relA`.
-/
import Fl4ProofsA64.P3.ReplyRemoveTopFootA
import Fl4ProofsA64.P3.ReplyRemoveKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- Head arm: `reply_remove` is `reply_pop` when the NEXT word's head bit is set. -/
theorem replyRemoveHeadFootA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {rest : List U64} (hl : stack sc = r :: rest)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hpost : ∀ σ', ((replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
      schedContextDonate (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr t)) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  obtain ⟨rwNext, decNext, _⟩ := replyHeadWordsA H PE HS hc hl
  have nx := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans (congrArg ok decNext)
  have hh := nx_head1 (L.mem s (rNextA r))
  rw [decNext, ← rwNext] at hh
  rw [replyRemoveHeadProgramA (ar := ar) s a r t sc nx hsc0 hh]
  obtain ⟨⟨x, n, hk, hL⟩, _⟩ := HS.stackRel sc hc
  have hm : r ∈ stack sc := by simp [hl]
  have hSome := replyRemoveSomeA hkr hb (HS.scWithReply_some hc hm cov) hk hkt
  refine WP.spec_mono (replyPopFootA a H P PE HE HS hc hsc0 ht hl hkt hkr hb hst hq hlocal hpost) ?_
  rintro out ⟨w, σ', hpop, hkeep⟩
  refine ⟨w, σ', ?_, hkeep⟩
  rw [hSome, hL]
  exact hpop

/-- **`reply_remove` writes only `ReplyFootW`.** Same hypotheses as `reply_remove_relA`. -/
theorem reply_remove_footA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hpost : ∀ sc ∈ Z.C, (stack sc).head? = some r → ∀ σ',
      ((replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
        schedContextDonate (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr t)) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  classical
  by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
  · exact replyRemoveDetachedFootA a H P PE HE HS hr ht hd hkt hkr hst hq hb cov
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
        exact replyRemoveHeadFootA a H P PE HE HS hc (hsc0 sc hc hh) ht hl hkt hkr hb hst hq cov
          (hlocal sc hc hh) (hpost sc hc hh)
    | succ k =>
        subst he
        exact replyRemoveCutFootA a H P PE HE HS hc ht hk hkt hkr hst hq hb cov

end Store
end
end Fl4ProofsA64.P3.Endp
