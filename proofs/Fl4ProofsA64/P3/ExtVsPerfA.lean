/-
P3 (aarch64, A64-P3 S3 gen 24, ruling 21:50Z item 1): **the `performExtVSpace` unmap tops** — FL4's `decode_frame`
at `ARMPageUnmap` on a mapped frame cap and `decode_page_table` at `ARMPageTableUnmap` on a final mapped table cap
(`vspace.rs`: the caller's restart, the unmap, then `set_cap` of the unmapped cap) against the spec's
`performExtVSpace` `.pageUnmap` / `.tableUnmap` (`Ext/Stage2`). The x86 counterparts are `P3/EptFrameUnmap`
(`performFrameUnmap_eq`, `EptCore.frameUnmapF`) and `P3/EptTableUnmapDec`.

* **Spec runs**: `perform_pgUnmapS2A` (a `stage2FrameCap`: `extUnmapPage .stage2` whatever `k`), `perform_pgUnmapFrA`
  (a plain frame cap: `extUnmapPage .high` when `k = .high`, else nothing), `perform_tabUnmapA` (`extUnmapTable k`, then
  the table's zeroing `mapMx storePte` over its slots, then the cap): each is the cap write (and for a table the
  zeroing) run at the state the Ext unmap leaves (`extUnmapPageStX` / `extUnmapTableStX`, `P3/ExtVsSpecA`).
* **FL4's arms**: `page_unmap_eqA` (a mapped frame with ASID ≠ 0: restart, `is_ept ? ept::unmap : unmap_page`,
  `set_cap` of `unmapped_frame`) and `pt_unmap_eqA` (a final mapped table: restart, `unmap_page_table`, `zero(ptr,
  4096)`, `set_cap` of the unmapped table cap).
* **`perform_pgUnmapXA`** (the frame top): under `VsRelA` / `ExtVsRelA` at the restart's state, FL4's unmap of the
  frame and the spec's `performExtVSpace (.pageUnmap k …)` meet at the state `σu` the spec's unmap leaves: the spec
  run is the cap write at `σu`, and FL4's unmap and `σu` are `ExtUnmapRelE`-related (nothing on both sides, or one
  zero write with both VSpace relations at `σu`), FL4's continuation an arch step. `k` is the decoder's
  (`extKindOfAsid`: the ASID names an FL4 root) for a plain frame; a Stage-2 frame cap ignores it.
* **`perform_tabUnmapXA`** (the table top's unmap half): FL4's `unmap_page_table` and the spec's `extUnmapTable k`
  (`k` an FL4 root kind the ASID names) meet in the same way, and the spec run is the zeroing and the cap write at that
  state.

(S3 gen 25, ruling Q2) `perform_tabUnmapZA` pins the zeroing's slot list; **changed statement (sanctioned by
Q2): `perform_tabUnmapXA`'s `∃ zs` is replaced by that list** (`perform_tabUnmapA` unchanged, now its corollary). The
zeroing's correspondence and the `JAtZAX` tops are `P3/TabZeroA` / `P3/UnmapTopJA`.

(S3 gen 26, ruling Q4) **Changed statements (forced by Q4)**: `perform_pgUnmapXA` / `perform_tabUnmapXA` expose FL4's
continuation as a flush of the entry's arch state (`ArchFlE ar a fk`, was `ArchContE fk`), so `P3/UnmapTopJA`'s tops
relate the returned arch state.

Named premises: none new (`S2IpaE` [P] of `P3/ExtVsTopA`). Lemma hypotheses as `unmap_frameXE` (`hK`, `hT`, `hX`,
`hVa`). No existing statement changed.
-/
import Fl4ProofsA64.P3.FinVsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec

noncomputable section

/-! ## Spec runs -/

section spec
variable {σ : Fl4SpecA64.State Unit} {asid : Fl4SpecA64.Asid} {va : Fl4SpecA64.VSpaceRef} {p : Fl4SpecA64.ObjRef}
  {R : Fl4SpecA64.CapRights} {sz : Fl4SpecA64.VMPageSize} {dev : Bool} {slot : Fl4SpecA64.CslotPtr}

/-- **`ARMPageUnmap` of a Stage-2 frame cap** (module docstring). -/
theorem perform_pgUnmapS2A (k : Fl4SpecA64.ExtRootKind) :
    Fl4SpecA64.performExtVSpace (Z := Unit)
        (.pageUnmap k (.ext (.stage2FrameCap p R sz dev (some (asid, va)))) slot) σ =
      (do Fl4SpecA64.setCap (Z := Unit)
            (.archObjectCap (Fl4SpecA64.extUnmappedFrame (.ext (.stage2FrameCap p R sz dev (some (asid, va)))))) slot
          return ([] : List Fl4SpecA64.Data)) (extUnmapPageStX σ .stage2 sz asid va p) := by
  unfold Fl4SpecA64.performExtVSpace
  dsimp only
  rw [nd_bind_oneD (extUnmapPage_runX .stage2 sz asid va p σ)]

/-- **`ARMPageUnmap` of a plain frame cap in an FL4 root of kind `k`** (module docstring). -/
theorem perform_pgUnmapFrA (k : Fl4SpecA64.ExtRootKind) :
    Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k (.frameCap p R sz dev (some (asid, va))) slot) σ =
      (do Fl4SpecA64.setCap (Z := Unit)
            (.archObjectCap (Fl4SpecA64.extUnmappedFrame (.frameCap p R sz dev (some (asid, va))))) slot
          return ([] : List Fl4SpecA64.Data))
        (if k = Fl4SpecA64.ExtRootKind.high then extUnmapPageStX σ .high sz asid va p else σ) := by
  unfold Fl4SpecA64.performExtVSpace
  dsimp only
  by_cases hk : k = .high
  · subst hk
    rw [if_pos rfl]
    exact nd_bind_oneD (extUnmapPage_runX .high sz asid va p σ) _
  · rw [if_neg hk]
    exact nd_bind_oneD (m := NonDet.when (k = .high) _) (by unfold NonDet.when; rw [if_neg hk]; rfl) _

/-- (S3 gen 25) **`ARMPageTableUnmap` of a mapped table cap in an FL4 root of kind `k`, the slot list pinned**
(module docstring): the zeroing over the table's slots `uptoEnumStep p (p + 2^pteBits) (p + mask (ptBits t))` and the
cap write, at the state `extUnmapTable` leaves. -/
theorem perform_tabUnmapZA (k : Fl4SpecA64.ExtRootKind) (t : Fl4SpecA64.PtType) :
    Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap p t (some (asid, va))) slot) σ =
      (NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) t sl .invalidPTE)
          (Fl4SpecA64.uptoEnumStep p (p + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (p + Fl4SpecA64.mask (Fl4SpecA64.ptBits t))) >>= fun _ => do
        Fl4SpecA64.setCap (Z := Unit)
          (.archObjectCap (Fl4SpecA64.updateMapData (.pageTableCap p t (some (asid, va))) none)) slot
        return ([] : List Fl4SpecA64.Data)) (extUnmapTableStX σ k asid va p) := by
  unfold Fl4SpecA64.performExtVSpace
  dsimp only
  rw [nd_bind_oneD (extUnmapTable_runX k asid va p σ)]
  all_goals rfl

/-- **`ARMPageTableUnmap` of a mapped table cap in an FL4 root of kind `k`** (module docstring): the zeroing over the
table's slots `zs` and the cap write, at the state `extUnmapTable` leaves. (Gen 25: `perform_tabUnmapZA` pins `zs`.) -/
theorem perform_tabUnmapA (k : Fl4SpecA64.ExtRootKind) (t : Fl4SpecA64.PtType) :
    ∃ zs : List Fl4SpecA64.ObjRef,
      Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap p t (some (asid, va))) slot) σ =
        (NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) t sl .invalidPTE) zs >>= fun _ => do
          Fl4SpecA64.setCap (Z := Unit)
            (.archObjectCap (Fl4SpecA64.updateMapData (.pageTableCap p t (some (asid, va))) none)) slot
          return ([] : List Fl4SpecA64.Data)) (extUnmapTableStX σ k asid va p) :=
  ⟨_, perform_tabUnmapZA k t⟩

end spec

/-- Two single-outcome runs with the same value: their states agree. -/
theorem sing_stA {α σ : Type} {c : α} {x y : σ} (h : ({(c, x)}, False) = (({(c, y)}, False) : Set (α × σ) × Prop)) :
    x = y := by
  have e := congrArg Prod.fst h
  simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
  exact e

/-! ## FL4's arms -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **FL4's `ARMPageUnmap` of a mapped frame with ASID ≠ 0** (module docstring). -/
theorem page_unmap_eqA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (length : U64) (slot : obj.Slot)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev isEpt call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (h0 : asid ≠ 0#u64) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length slot (.Frame fp sz rt dev true isEpt asid va)
        call buf ex =
      (do let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let (s2, a1) ← (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s1 a asid va fp i false)
            else vspace.unmap_page st ar s1 a sz asid va fp)
          let s3 ← obj.Slot.set_cap st slot s2 (.Frame fp sz rt dev false false 0#u64 0#u64)
          ok (core.result.Result.Ok (), s3, a1)) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hne : ¬ fl4_abi.label.ARMPageUnmap = fl4_abi.label.ARMPageMap := by
    unfold fl4_abi.label.ARMPageUnmap fl4_abi.label.ARMPageMap; decide
  have hb : (asid != 0#u64) = true := by simp [h0]
  unfold vspace.decode_frame
  simp only [vspace.as_frame, hct, bind_ok, hne, hb, eq_self_iff_true, if_true, ↓reduceIte, vspace.unmapped_frame]

/-- **FL4's `ARMPageTableUnmap` of a final mapped table cap** (module docstring). -/
theorem pt_unmap_eqA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (length : U64) (slot : obj.Slot)
    (ptr asid va buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (hf : cdt.is_final_capability st s slot = ok true) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length slot (.PageTable ptr true asid va) buf ex =
      (do let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let (s2, a1) ← (do
            let (s3, a2) ← vspace.unmap_page_table st ar s1 a asid va ptr
            let s4 ← st.zero s3 ptr 4096#u64
            ok (s4, a2))
          let s3 ← obj.Slot.set_cap st slot s2 (.PageTable ptr false 0#u64 0#u64)
          ok (core.result.Result.Ok (), s3, a1)) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  unfold vspace.decode_page_table
  simp only [hct, hf, bind_ok, ↓reduceIte]

/-! ## The tops -/

variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

set_option maxHeartbeats 2000000 in
/-- **The `ARMPageUnmap` top** (module docstring). -/
theorem perform_pgUnmapXA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights) (dev : Bool)
    (k : Fl4SpecA64.ExtRootKind)
    (hk : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (slot : Fl4SpecA64.CslotPtr) :
    ∃ σu fk, ArchFlE ar a fk ∧
      Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) slot) σ =
        (do Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.extUnmappedFrame (absFrameE isEpt (specPtr pptr)
              Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))) slot
            return ([] : List Fl4SpecA64.Data)) σu ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
        (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
          else vspace.unmap_page st ar s a sz asid va pptr) ({((), σu)}, False) := by
  rcases unmap_frameXGE R E hK hT hX hIpa h16 sz va pptr isEpt hVa Rt dev true with
    ⟨he, hn, -, -⟩ | ⟨σ', fk, hfk, hF, hU⟩
  · obtain ⟨hs, hk1⟩ := hk he
    rcases hn with h | h <;> rw [h] at hs
    · cases hs
    · exact (hk1 (Option.some.inj hs).symm).elim
  refine ⟨σ', fk, hfk, ?_, hU⟩
  cases isEpt with
  | true =>
    rw [show absFrameE true (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
      .ext (.stage2FrameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) from rfl,
      perform_pgUnmapS2A k]
    rw [show absFrameE true (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
      .ext (.stage2FrameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) from rfl,
      fl4FinaliseCap_s2frame_runX] at hF
    rw [sing_stA hF]
  | false =>
    obtain ⟨hs, hk1⟩ := hk rfl
    rw [show absFrameE false (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
      .frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) from rfl,
      perform_pgUnmapFrA k]
    rw [show absFrameE false (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
      .frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) from rfl] at hF
    cases k with
    | stage1 => exact (hk1 rfl).elim
    | stage2 =>
      rw [if_neg (by decide), sing_stA (hF.symm.trans (fl4FinaliseCap_frame_s2X hs))]
    | high =>
      rw [if_pos rfl, sing_stA (hF.symm.trans (fl4FinaliseCap_frame_runX hs))]

set_option maxHeartbeats 2000000 in
/-- **The `ARMPageTableUnmap` top's unmap half** (module docstring). -/
theorem perform_tabUnmapXA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) (k : Fl4SpecA64.ExtRootKind)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k) (hk1 : k ≠ .stage1)
    (slot : Fl4SpecA64.CslotPtr) :
    ∃ σu fk, ArchFlE ar a fk ∧
      Fl4SpecA64.performExtVSpace (Z := Unit)
          (.tableUnmap k (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) slot) σ =
        (NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
            (Fl4SpecA64.uptoEnumStep (specPtr pt) (specPtr pt + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
              (specPtr pt + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) >>= fun _ => do
          Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.updateMapData
            (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) none)) slot
          return ([] : List Fl4SpecA64.Data)) σu ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk (vspace.unmap_page_table st ar s a asid va pt) ({((), σu)}, False) := by
  rcases unmap_page_tableXGE R E hK hT hX hIpa h16 va pt with ⟨hn, -, -⟩ | ⟨k', fk, -, hfk, hF, hU⟩
  · rcases hn with h | h <;> rw [h] at hk
    · cases hk
    · exact (hk1 (Option.some.inj hk).symm).elim
  have hz := perform_tabUnmapZA (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv) (p := specPtr pt)
    (slot := slot) k .normalPtT
  have e : extUnmapTableStX σ k' (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) =
      extUnmapTableStX σ k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) :=
    sing_stA (hF.symm.trans (fl4FinaliseCap_pt_runX hk hk1))
  refine ⟨_, fk, hfk, hz, ?_⟩
  rw [extUnmapTable_runX, e] at hU
  exact hU

end

end

end Fl4ProofsA64.P3
