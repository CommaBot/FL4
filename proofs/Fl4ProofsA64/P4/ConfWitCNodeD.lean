/-
P4 (DESIGN.md §9), confidentiality **W1 at `DetExt`**: the outcome of `capMove` exists (forward run) on the `emb`-embedded witness states.

E2's `capMove_decomp` / `capMoveExt_mem` characterise every outcome of `capMove` at `DetExt`; the witness needs the converse: an outcome exists. `NEat m s` ("`m` has an outcome from `s`") with `bind_of` (give the
intermediate outcome) is enough for the deterministic tail of `capMove`; `setCap` of a CNode slot has its outcome (`setCap_cnode_memD`, the `Z = DetExt` copy of `EmptyA.setCap_cnode_memA`), and `capMoveExt` is
three `updateCdtList`s. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitCNode
import Fl4ProofsA64.P4.ConfWitEmb
import Fl4ProofsA64.P4.ConfInvCNodeMove
import Fl4ProofsA64.P4.ConfInvExtCdt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- `m` has an outcome from `s`. -/
def NEat {α : Type} (m : NonDet (State DetExt) α) (s : State DetExt) : Prop := ∃ y, y ∈ (m s).1

theorem NEat.bind_of {α β : Type} {m : NonDet (State DetExt) α} {f : α → NonDet (State DetExt) β} {s : State DetExt} (a : α) (s1 : State DetExt)
    (h : (a, s1) ∈ (m s).1) (hf : NEat (f a) s1) : NEat (m >>= f) s := by
  obtain ⟨y, hy⟩ := hf
  exact ⟨y, ⟨(a, s1), h, hy⟩⟩

theorem NEat.pure {α : Type} (a : α) (s : State DetExt) : NEat (NonDet.pure a) s := ⟨(a, s), Set.mem_singleton _⟩

theorem updateCdtList_memD (σ : State DetExt) (f : CdtList → CdtList) :
    ((), cdtListUpdate (fun _ => f (cdtList σ)) σ) ∈ ((updateCdtList f : NonDet DetState Unit) σ).1 := by
  unfold updateCdtList setCdtList
  exact ⟨(cdtList σ, σ), Set.mem_singleton _, ⟨(σ, σ), Set.mem_singleton _, Set.mem_singleton _⟩⟩

theorem capMoveExt_ne (σ : State DetExt) (src dest : CslotPtr) (srcP destP : Option CslotPtr) :
    NEat (capMoveExt src dest srcP destP : NonDet DetState Unit) σ := by
  unfold capMoveExt
  refine NEat.bind_of () _ (updateCdtList_memD σ _) ?_
  split
  · exact NEat.pure _ _
  · refine NEat.bind_of () _ (updateCdtList_memD _ _) ?_
    exact ⟨_, updateCdtList_memD _ _⟩

theorem doExtendedOp_memD {σ σ'' : State DetExt} {eop : NonDet DetState Unit} (h : ((), σ'') ∈ (eop σ).1) :
    ((), { σ with exst := σ''.exst }) ∈ ((doExtendedOp eop : SMonad DetExt Unit) σ).1 :=
  ⟨(σ, σ), Set.mem_singleton _, ⟨(((), σ''), σ), ⟨h, rfl⟩, rfl⟩⟩

theorem NEat.doExt_bind {eop : NonDet DetState Unit} {g : Unit → NonDet (State DetExt) Unit} {s : State DetExt} (hne : NEat eop s)
    (hg : ∀ s', NEat (g ()) s') : NEat (doExtendedOp eop >>= g) s := by
  obtain ⟨⟨u, σ''⟩, h⟩ := hne
  exact NEat.bind_of () _ (doExtendedOp_memD h) (hg _)

theorem assertOpt_some_memD {α : Type} {o : Option α} {a : α} (h : o = some a) (σ : State DetExt) :
    (a, σ) ∈ ((NonDet.assertOpt o : NonDet (State DetExt) α) σ).1 := by
  rw [h]; rfl

theorem setCap_cnode_memD {σ : State DetExt} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} (a : Cap)
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (hl : idx.length = r) :
    ((), { σ with kheap := Function.update σ.kheap p (some (.cnode r (Function.update cs idx (some a)))) }) ∈
      ((setCap a (p, idx) : SMonad DetExt Unit) σ).1 := by
  have hd : idx ∈ dom cs := by rw [hwf]; exact hl
  have hty : aType (.cnode r cs) = aType (.cnode r (Function.update cs idx (some a))) := by
    simp only [aType, hwf, wf_updA a hwf hl, ↓reduceIte]
  unfold setCap
  refine ⟨(.cnode r cs, σ), assertOpt_some_memD hk σ, ?_⟩
  simp only [hd, hwf, and_self, ↓reduceIte]
  refine ⟨(_, σ), rfl, ?_⟩
  unfold setObject
  refine ⟨(.cnode r cs, σ), assertOpt_some_memD hk σ, ?_⟩
  exact ⟨((), σ), ⟨hty, rfl⟩, ⟨(σ, σ), rfl, rfl⟩⟩

/-- `capMove` has an outcome after its two `setCap`s. -/
theorem capMove_ne {σ s1 s2 : State DetExt} {newCap : Cap} {src dest : CslotPtr}
    (h1 : ((), s1) ∈ ((setCap newCap dest : SMonad DetExt Unit) σ).1) (h2 : ((), s2) ∈ ((setCap .nullCap src : SMonad DetExt Unit) s1).1) :
    NEat (capMove newCap src dest : SMonad DetExt Unit) σ := by
  unfold capMove
  refine NEat.bind_of () s1 h1 (NEat.bind_of () s2 h2 ?_)
  refine NEat.bind_of (s2.cdt src) s2 (Set.mem_singleton _) (NEat.bind_of (s2.cdt dest) s2 (Set.mem_singleton _)
    (NEat.bind_of s2.cdt s2 (Set.mem_singleton _) (NEat.bind_of (s2.cdt src) s2 (Set.mem_singleton _) (NEat.bind_of _ s2 (Set.mem_singleton _) ?_))))
  refine NEat.bind_of () _ ⟨(s2, s2), Set.mem_singleton _, Set.mem_singleton _⟩ ?_
  refine NEat.doExt_bind (capMoveExt_ne _ _ _ _ _) fun s' => ?_
  refine NEat.bind_of s'.isOriginalCap s' (Set.mem_singleton _) ?_
  refine NEat.bind_of () _ ⟨(s'.isOriginalCap, s'), Set.mem_singleton _, Set.mem_singleton _⟩ ?_
  exact ⟨_, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩

end

end Fl4ProofsA64.P4
