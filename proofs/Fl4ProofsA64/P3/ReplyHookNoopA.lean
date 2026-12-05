/-
P3 (AArch64, delete hooks W3 Reply): **the Reply finaliser's no-op arms** (`finHookReplyA_noopA`): a non-final cap, or a
final cap whose reply object has no thread. The conclusion is that of `finHookEpA_atA`, in the same `W` / `Rd` / `Rz`.

The final arm with a thread in any state is **not** a no-op of the spec (`cancel_ipc` clears the fault first), so a
thread state other than blocked-on-reply / blocked-on-receive has to be excluded by the reply invariant, not stuttered.

`hdet` (a final reply is on no SC stack) is the part of `DelRdA` the record does not give for a reply with no thread:
it holds from A64 P1's `ValidReplies`, which `JStage3TA` does not carry. New module.
-/
import Fl4ProofsA64.P3.DelEpHookA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

/-- **The Reply finaliser hook at a state, no-op arms** (module docstring). -/
theorem finHookReplyA_noopA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    {s : S} {a : A} {σ : State Unit} {G : MdbGhostA} {sl : CslotPtr} {p : U64} {g : Bool}
    {ac : Fl4SpecA64.Cap} {f : Bool}
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G)
    (hsl : AbsSlotA Z.th sl) (hc : capA st s (cslotAddrA sl) = .Reply p g)
    (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False)) (hac : CapEqA (.Reply p g) ac)
    (hf : f = true ↔ isFinalCap' ac σ) (hno : f = false ∨ L.mem s (Endp.rTcbA p) = 0#u64)
    (hdet : f = true → ∀ q y k, σ.kheap q = some (.schedContext y k) → specPtr p ∉ y.scReplies) :
    objects.finalise_cap st ar s a (.Reply p g) f false ⦃ r =>
      r.1.1 = .Null ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) ∧
        DStateA st Z.th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = .Reply p g ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
          r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → DelRdXA st ar Z H OS ipa Rv r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q zt k, r.1.1 = .Zombie q zt k → DelRzA st r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  have eac : ac = absCapA (.Reply p g) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := W
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hH : H p = some .reply := (J.capTy _ hOSx).2.2.1 p g hc
  have hp : p ∈ Rp := J.ipcHeapCov.reply p hH
  have unread : ¬ S1aR2Reads (capability.Cap.Reply p g) := fun h => h
  have rd : DelRdA st Rv s a σ G (cslotAddrA sl) ∧ RdThA st OS s (cslotAddrA sl) := by
    refine ⟨⟨fun r g' h hfin => ?_, fun r g' h => (by rw [hc] at h; cases h), fun v h => (by rw [hc] at h; cases h)⟩,
      rdThA_of_ne fun t h => by rw [hc] at h; cases h⟩
    rw [hc] at h hfin
    cases h
    have ft : f = true := hf.2 (by rw [eac]; exact hfin)
    refine ⟨hdet ft, ?_⟩
    rcases hno with h0 | h0
    · rw [ft] at h0; cases h0
    · exact h0
  have j7x := J.j7.pinUnreadA (by rw [hc]; exact unread)
  rw [fin_cap_eq_obj (by simp)]
  have e : objects.finalise_cap_object st ar s a (.Reply p g) f =
      ok ((capability.Cap.Null, capability.Cap.Null), s, a) := by
    rcases hno with rfl | h0
    · rfl
    cases f
    · rfl
    have et : obj.Reply.tcb st p s = ok 0#u64 :=
      (eq_of_spec_fd (obj.Reply.tcb.spec (L := L) s p)).trans (congrArg ok h0)
    have en : obj.Tcb.is_null 0#u64 = ok true :=
      (eq_of_spec_fd (obj.Tcb.is_null.spec 0#u64)).trans (by simp)
    simp only [objects.finalise_cap_object, ↓reduceIte, et, en, bind_ok]
  have hnoop : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ) ∈
      (fl4FinaliseCap (Z := Unit) ac f σ).1 := by
    rw [eac]
    simp only [absCapA]
    rw [fl4FinaliseCap_plainA (by intro h; exact h)]
    refine mem_bindA.2 ⟨((), σ), ?_, rfl⟩
    rcases hno with rfl | h0
    · exact rfl
    cases f
    · exact rfl
    obtain ⟨x, hk, hx⟩ := J.ep.reply p hp
    rw [h0, optRef_zero] at hx
    refine mem_bindA.2 ⟨(x.replyTcb, σ), by rw [getReplyTcb_eq hk]; rfl, ?_⟩
    dsimp only
    rw [hx]
    exact rfl
  rw [e, WP.spec_ok]
  refine ⟨rfl, trivial, trivial, σ, G, ⟨f, hf, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, ?_, ?_,
    fun _ _ _ h => by cases h⟩
  · exact ⟨fun h => absurd (Or.inl rfl) h, fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, 
      J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩
  · exact fun _ => ⟨rd, m, j7x⟩

end

end

end Fl4ProofsA64.P3
