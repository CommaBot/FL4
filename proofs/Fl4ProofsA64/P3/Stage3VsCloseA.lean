/-
P3 (AArch64, merge line, D8 step 4 (b)): **closing the VSpace footprints into `JStage3A`** where no cap word is
written, and composing the frame-unmap arm.

* `vsWord_s1A` / `vsWord_t2A`: an entry word of a Stage-1 / Stage-2 table of the joint relation (`Z.S1`, `Z.T2`) is a
  `VsWordA` word (so the leaf the unmap tops already export, `UnmapRelA`'s `∃ p ∈ Tb, slot = peAF p i`, fits).
* **`JStage3A.of_leafWriteA`**: `of_vsWordsA` for one `VsWordA` word write `L.wr s x v` (the unmap leaf clear).
* **`frame_unmap_footA`**: `frame_unmap_shapeA` composed with `ept_unmap_footA` / `unmap_page_footA`: after the
  Restart, the unmap walk's leaf entry (a stage-2 or stage-1 lookup result) and the invoked cap slot (`SlotWordA`,
  closed by step 5's `of_capFrame`).
* A flush arm (`FlushFootA`) needs no lemma here: its post state is the Restart state, so `JStage3A.of_restartCurA`
  is its closure.

Pure facts; no existing statement changed; no named premise.
-/
import Fl4ProofsA64.P3.Stage3VsFootFlushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- An entry word of a Stage-1 table of the joint relation is a `VsWordA` word. -/
theorem vsWord_s1A {Z : XSetsA} {OS : Set U64} {s : S} {p i : U64} (hp : p ∈ Z.S1) (hi : i.val < 512) :
    VsWordA st Z OS s (peAF p i) :=
  vsWord_entryA (Or.inr (Or.inl hp)) hi

/-- An entry word of a Stage-2 table of the joint relation is a `VsWordA` word. -/
theorem vsWord_t2A {Z : XSetsA} {OS : Set U64} {s : S} {p i : U64} (hp : p ∈ Z.T2) (hi : i.val < 512) :
    VsWordA st Z OS s (peAF p i) :=
  vsWord_entryA (Or.inr (Or.inr (Or.inl hp))) hi

/-- **`of_vsWordsA` for one word write** (the unmap leaf clear). -/
theorem JStage3A.of_leafWriteA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {hw : HwRootA} {x v : U64} (hx : Aligned x) (hv : VsWordA st Z OS s x)
    (HS : VsSpecA σ σ')
    (hdp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (jx : JAtZAX (L := L) AR { Z with hw := hw } (L.wr s x v) a' σ' m)
    (sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie (L.wr s x v))
    (vsOk' : UtVsOkA st H OS Z.V Pp Tb Lv (L.wr s x v))
    (bufVs' : ∀ b, BufW Bf b → ¬ VsR (L.ksb (L.wr s x v)) (utVsPtA st Pp Tb Lv (L.wr s x v)) b)
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H (L.wr s x v) Z.Q Z.R)
    (poolOff : PoolOff st H Z.Cs OS (L.wr s x v))
    (unmPt : UnmPtSpecA st { Z with hw := hw } m OS (L.wr s x v) σ')
    (j5 : J5 { Z with hw := hw } H OS (L.wr s x v) σ' m)
    (j7 : J7A st Rj { Z with hw := hw } H OS (L.wr s x v) σ' m)
    (symL : SymL st H Z.Cs (L.wr s x v)) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) :
    JStage3A st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) (L.wr s x v) a' σ'
      m :=
  J.of_vsWordsA (P := (· = x)) (writesIn_wr hx) (fun b hb => hb ▸ hv) HS hdp jx sys vsOk' bufVs' sq poolOff unmPt
    j5 j7 symL hsub

/-- **The `ARMPageUnmap` arm of `decode_frame`, composed**: after the Restart, one unmap walk's leaf entry (a stage-2
or stage-1 lookup result, or nothing) and the invoked cap slot. -/
theorem frame_unmap_footA {ar : machine.Arch A} {s : S} {a : A} {length slot buf : U64} {cap : capability.Cap}
    {f : vspace.FrameCap} {call : Bool} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hf : vspace.as_frame cap = ok (some f)) (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64))
    (hal2 : ∀ s1 root bits lu, ept.lookup_slot st s1 root f.vaddr bits = ok lu → Aligned lu.slot)
    (hal1 : ∀ s1 root lu, vspace.lookup_pt_slot st s1 root f.vaddr = ok lu → Aligned lu.slot)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length slot cap call buf ex = ok r) :
    r.1 = .Ok () → ∃ s1 : S, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      WritesIn st s1 r.2.1 (fun b => SlotWordA slot b ∨
        (∃ root bits lu, ept.lookup_slot st s1 root f.vaddr bits = ok lu ∧ b = lu.slot) ∨
        ∃ root lu, vspace.lookup_pt_slot st s1 root f.vaddr = ok lu ∧ b = lu.slot) := by
  intro hr
  obtain ⟨s1, s2, hs1, hu, hw⟩ := frame_unmap_shapeA hf hx hx8 h hr
  refine ⟨s1, hs1, ?_⟩
  have hw' : WritesIn st s2 r.2.1 (fun b => SlotWordA slot b ∨
      (∃ root bits lu, ept.lookup_slot st s1 root f.vaddr bits = ok lu ∧ b = lu.slot) ∨
      ∃ root lu, vspace.lookup_pt_slot st s1 root f.vaddr = ok lu ∧ b = lu.slot) :=
    hw.mono (fun _ hb => Or.inl hb)
  rcases hu with rfl | ⟨i, a1, -, hu⟩ | ⟨a1, hu⟩
  · exact hw'
  · rcases ept_unmap_footA (fun root bits lu h => hal2 s1 root bits lu h) hu with e | ⟨root, bits, lu, hlu, w⟩
    · have e' : s2 = s1 := e
      rw [e'] at hw'; exact hw'
    · exact (w.mono (fun b hb => Or.inr (Or.inl ⟨root, bits, lu, hlu, hb⟩))).trans1 hw'
  · rcases unmap_page_footA (fun root lu h => hal1 s1 root lu h) hu with e | ⟨root, lu, hlu, w⟩
    · have e' : s2 = s1 := e
      rw [e'] at hw'; exact hw'
    · exact (w.mono (fun b hb => Or.inr (Or.inr ⟨root, lu, hlu, hb⟩))).trans1 hw'

end

end

end Fl4ProofsA64.P3
