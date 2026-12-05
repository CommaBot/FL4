/- P3 (AArch64): the concrete reply-link clears shared by the non-head remove arms. -/
import Fl4ProofsA64.P3.IpcScPopA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

private def replyLinkAddr (next : Bool) (r : U64) : U64 :=
  if next then rNextA r else rPrevA r

section Store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem replyLinkAddrPlace (PE : EPlaced Z.T E R Bf) (next : Bool) {r : U64} (hr : r ∈ R) :
    Aligned (replyLinkAddr next r) ∧ (replyLinkAddr next r).val = r.val + (if next then 16 else 8) := by
  cases next
  · exact replyPrevPlaceA (Z := Z) PE hr
  · exact replyNextPlaceA (Z := Z) PE hr

private theorem replyLinkAddrEq {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {q r : U64} (hq : q ∈ R) (hr : r ∈ R) (i j : Bool) :
    replyLinkAddr i q = replyLinkAddr j r ↔ i = j ∧ q = r := by
  constructor
  · intro eq
    have vq := (replyLinkAddrPlace PE i hq).2
    have vr := (replyLinkAddrPlace PE j hr).2
    have va := congrArg UScalar.val eq
    by_cases same : q = r
    · subst r
      have e : (if i then 16 else 8 : Nat) = (if j then 16 else 8 : Nat) := by omega
      refine ⟨?_, rfl⟩
      cases i <;> cases j <;> first | rfl | cases e
    · obtain split | split := replyWordsApartA H P hq hr same <;>
        cases i <;> cases j <;> simp at vq vr <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

private def clearReplyFieldA (s : S) (next : Bool) (r : U64) : Result S :=
  if (r != 0#u64) = true then
    if next then obj.Reply.set_next st r s 0#u64 false else obj.Reply.set_prev st r s 0#u64
  else ok s

private theorem clearReplyFieldRefA {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (side : Bool) (r : U64) (hr : r ≠ 0#u64 → r ∈ R) :
    clearReplyFieldA (st := st) s side r ⦃ s' =>
      SchedSRA st Z m κ s' σ ∧ FootEq Z.T E R Bf (L.mem s) (L.mem s') ∧
      (∀ b, Aligned b → L.mem s' b = if r ≠ 0#u64 ∧ b = replyLinkAddr side r then 0#u64 else L.mem s b) ⦄ := by
  by_cases hn : r = 0#u64
  · unfold clearReplyFieldA
    rw [show (r != 0#u64) = false by simp [hn]]
    refine (WP.spec_ok _).2 ⟨H, fun _ _ _ => rfl, ?_⟩
    intro b hb
    simp [hn]
  · have hR := hr hn
    have ea : clearReplyFieldA (st := st) s side r = ok (L.wr s (replyLinkAddr side r) 0#u64) := by
      unfold clearReplyFieldA
      rw [show (r != 0#u64) = true by simpa using hn]
      cases side
      · exact setPrevZeroEq _ _
      · exact setNextZeroEq _ _
    rw [ea, WP.spec_ok]
    have ha := replyLinkAddrPlace PE side hR
    have hb : r.val < (replyLinkAddr side r).val ∧ (replyLinkAddr side r).val < r.val + 32 := by
      cases side <;> simp at ha <;> omega
    obtain ⟨H', HE⟩ := writeLinkFrames (v := 0#u64) H P PE hR ha.1 hb.1 hb.2
    refine ⟨H', HE, fun b hb => ?_⟩
    rw [L.mem_wr _ _ _ _ ha.1 hb]
    by_cases eq : replyLinkAddr side r = b
    · simp [eq, hn]
    · simp [eq, Ne.symm eq, hn]

/-- The four link writes before `reply_unlink` in a non-head remove. -/
def replySplicePrepareA (s : S) (r next prev : U64) : Result S := do
  let s1 ← clearReplyFieldA (st := st) s false next
  let s2 ← clearReplyFieldA (st := st) s1 true prev
  let s3 ← obj.Reply.set_prev st r s2 0#u64
  obj.Reply.set_next st r s3 0#u64 false

variable {A : Type} {ar : machine.Arch A}

theorem replyRemoveHeadProgramA (s : S) (a : A) (r t sc : U64)
    (hn : obj.Reply.next st r s = ok sc) (h0 : sc ≠ 0#u64)
    (hh : headBit (L.mem s (rNextA r)) = true) :
    ipc.reply_remove st ar s a r t = ipc.reply_pop st ar s a r t := by
  unfold ipc.reply_remove
  rw [hn, bind_ok, eq_of_spec_fd (obj.Reply.prev.spec s r), bind_ok,
    if_pos (show (sc != 0#u64) = true by simpa using h0),
    eq_of_spec_fd (obj.Reply.next_is_head.spec s r), bind_ok, hh, if_pos rfl]

theorem replyRemoveSpliceProgramA (s : S) (a : A) (r t nx pv : U64)
    (hn : obj.Reply.next st r s = ok nx) (hp : obj.Reply.prev st r s = ok pv)
    (hh : headBit (L.mem s (rNextA r)) = false) :
    ipc.reply_remove st ar s a r t = (do
      let s1 ← replySplicePrepareA (st := st) s r nx pv
      let s2 ← ipc.reply_unlink st s1 r t
      ok (s2, a)) := by
  unfold ipc.reply_remove
  rw [hn, bind_ok, hp, bind_ok]
  by_cases h : (nx != 0#u64) = true
  · rw [if_pos h, eq_of_spec_fd (obj.Reply.next_is_head.spec s r), bind_ok, hh,
      if_neg Bool.false_ne_true]
    simp only [replySplicePrepareA, clearReplyFieldA, h, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
  · rw [if_neg h]
    simp only [replySplicePrepareA, clearReplyFieldA, h, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]

/-- A splice removes each neighbouring link and clears the removed reply. -/
theorem replySplicePrepareRefA {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {r next prev : U64} (hr : r ∈ R) (hn : next ≠ 0#u64 → next ∈ R) (hp : prev ≠ 0#u64 → prev ∈ R) :
    replySplicePrepareA (st := st) s r next prev ⦃ s' =>
      SchedSRA st Z m κ s' σ ∧ EpStateRel Z.T E R Bf (L.mem s') σ ∧
      (∀ d ∈ R, d ≠ r → d ≠ next → L.mem s' (rPrevA d) = L.mem s (rPrevA d)) ∧
      (∀ d ∈ R, d ≠ r → d ≠ prev → L.mem s' (rNextA d) = L.mem s (rNextA d)) ∧
      (next ≠ 0#u64 → L.mem s' (rPrevA next) = 0#u64) ∧
      (prev ≠ 0#u64 → L.mem s' (rNextA prev) = 0#u64) ∧
      L.mem s' (rPrevA r) = 0#u64 ∧ L.mem s' (rNextA r) = 0#u64 ⦄ := by
  have hr0 : r ≠ 0#u64 := fun e => (PE.rep r hr).2.1 (by rw [e]; rfl)
  unfold replySplicePrepareA
  refine WP.spec_bind (clearReplyFieldRefA H P PE false next hn) ?_
  rintro s1 ⟨H1, E1, m1⟩
  refine WP.spec_bind (clearReplyFieldRefA H1 P PE true prev hp) ?_
  rintro s2 ⟨H2, E2, m2⟩
  have ep s0 : clearReplyFieldA (st := st) s0 false r = obj.Reply.set_prev st r s0 0#u64 := by
    unfold clearReplyFieldA
    rw [show (r != 0#u64) = true by simpa using hr0]
    rfl
  have en s0 : clearReplyFieldA (st := st) s0 true r = obj.Reply.set_next st r s0 0#u64 false := by
    unfold clearReplyFieldA
    rw [show (r != 0#u64) = true by simpa using hr0]
    rfl
  rw [← ep s2]
  refine WP.spec_bind (clearReplyFieldRefA H2 P PE false r (fun _ => hr)) ?_
  rintro s3 ⟨H3, E3, m3⟩
  rw [← en s3]
  refine WP.spec_mono (clearReplyFieldRefA H3 P PE true r (fun _ => hr)) ?_
  rintro s4 ⟨H4, E4, m4⟩
  have epn (d : U64) (hd : d ∈ R) (n : U64) (hN : n ≠ 0#u64 → n ∈ R) :
      ¬ (n ≠ 0#u64 ∧ rPrevA d = replyLinkAddr true n) :=
    fun e => (by decide : false ≠ true) ((replyLinkAddrEq H.toSchedSRN P PE hd (hN e.1) false true).1 e.2).1
  have enp (d : U64) (hd : d ∈ R) (n : U64) (hN : n ≠ 0#u64 → n ∈ R) :
      ¬ (n ≠ 0#u64 ∧ rNextA d = replyLinkAddr false n) :=
    fun e => (by decide : true ≠ false) ((replyLinkAddrEq H.toSchedSRN P PE hd (hN e.1) true false).1 e.2).1
  have epp (d : U64) (hd : d ∈ R) (n : U64) (hN : n ≠ 0#u64 → n ∈ R) (hne : d ≠ n) :
      ¬ (n ≠ 0#u64 ∧ rPrevA d = replyLinkAddr false n) :=
    fun e => hne ((replyLinkAddrEq H.toSchedSRN P PE hd (hN e.1) false false).1 e.2).2
  have enn (d : U64) (hd : d ∈ R) (n : U64) (hN : n ≠ 0#u64 → n ∈ R) (hne : d ≠ n) :
      ¬ (n ≠ 0#u64 ∧ rNextA d = replyLinkAddr true n) :=
    fun e => hne ((replyLinkAddrEq H.toSchedSRN P PE hd (hN e.1) true true).1 e.2).2
  refine ⟨H4, HE.frame PE (E1.trans (E2.trans (E3.trans E4))) (KView.refl _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hd1 hd2
    have ha := (replyPrevPlaceA (Z := Z) PE hd).1
    rw [m4 _ ha, if_neg (epn d hd r (fun _ => hr)), m3 _ ha, if_neg (epp d hd r (fun _ => hr) hd1),
      m2 _ ha, if_neg (epn d hd prev hp), m1 _ ha, if_neg (epp d hd next hn hd2)]
  · intro d hd hd1 hd2
    have ha := (replyNextPlaceA (Z := Z) PE hd).1
    rw [m4 _ ha, if_neg (enn d hd r (fun _ => hr) hd1), m3 _ ha, if_neg (enp d hd r (fun _ => hr)),
      m2 _ ha, if_neg (enn d hd prev hp hd2), m1 _ ha, if_neg (enp d hd next hn)]
  · intro h
    have ha := (replyPrevPlaceA (Z := Z) PE (hn h)).1
    rw [m4 _ ha, if_neg (epn next (hn h) r (fun _ => hr)), m3 _ ha]
    by_cases e : next = r
    · rw [e, if_pos ⟨hr0, rfl⟩]
    · rw [if_neg (epp next (hn h) r (fun _ => hr) e), m2 _ ha, if_neg (epn next (hn h) prev hp),
        m1 _ ha, if_pos ⟨h, rfl⟩]
  · intro h
    have ha := (replyNextPlaceA (Z := Z) PE (hp h)).1
    rw [m4 _ ha]
    by_cases e : prev = r
    · rw [e, if_pos ⟨hr0, rfl⟩]
    · rw [if_neg (enn prev (hp h) r (fun _ => hr) e), m3 _ ha, if_neg (enp prev (hp h) r (fun _ => hr)),
        m2 _ ha, if_pos ⟨h, rfl⟩]
  · have ha := (replyPrevPlaceA (Z := Z) PE hr).1
    rw [m4 _ ha, if_neg (epn r hr r (fun _ => hr)), m3 _ ha, if_pos ⟨hr0, rfl⟩]
  · rw [m4 _ (replyNextPlaceA (Z := Z) PE hr).1, if_pos ⟨hr0, rfl⟩]

end Store
end
end Fl4ProofsA64.P3.Endp
