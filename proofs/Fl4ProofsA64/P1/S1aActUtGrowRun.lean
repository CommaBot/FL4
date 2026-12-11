import Fl4ProofsA64.P1.S1aActUtGrowDec
import Fl4ProofsA64.P1.S1aActUtGrowVc
import Fl4ProofsA64.P1.MdbGrowO

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 8): **the decode-level post: the chain over the grown heap after an Endpoint / Notification retype** (`untyped.decode.growChain`).

`untyped::decode` of an `Untyped` cap from a chain state `D0 : S1aChainD … H … s`: either nothing was created (`H' = H`, `OS' = OS`, `q = s`), or there is a creation record `rt : S1aRtIn … H1 H' OS1 s1 q …`
over `OS' = s1aRtSlots …`, and **when the creation is an Endpoint or a Notification (`nt = 2 ∨ 3`) without a reset (`H1 = H`) the chain with `DelIn` holds at the grown heap**:
`S1aChainD … H' … OS' … q`, at the old `Vc Uq Pt Pp Tb Te Lv K Ty` (module `S1aActUtGrowCh`, `S1aChainD.ofGrowEn`).

**`untyped.decode.growChainOf`** (Wave 34) joins the post of `growRec` (the record at the same `(H', OS')`, R2, the kernel-table columns) by `WP.spec_and` with three keep specs it takes as hypotheses.
**`growChain`** is its corollary at `keepTcbWords`, `keepVcpuWords` and `vsKeep`; the corollary at the `hfresh` lemmas is `growChainF` (`S1aActUtGrowF`).
Named premises of `growChain` beyond the chain: `hresT`, `hresV` (under a RAM reset of a childless source every TCB and VCPU lies off the region), `hown` ([S]: every `PtW Pt` word is owned, so a reset cannot drop it;
not a chain invariant, provable at a concrete state), `hsp : SlotPlaced H OS`. No other premise.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`OSOK` at a creation's end** (S1aCEntGrow's `untyped.decode.s1aEnt`, `hO`). -/
theorem S1aRtIn.osokEnd {U0 Ac0 : Set U64} {q s1 : S} {lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {H1 H' : Heap} {OS1 : Set U64}
    (E : S1aRtIn st H Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hp0 : dev = false → 0 < p.val) :
    OSOK H'.tcbs H'.omega H'.frame (s1aRtSlots OS1 dev nt us aligned win) := by
  have U := E.creation
  have X := E.kept
  by_cases hd : dev = false
  · exact U.osok X (lt_of_lt_of_le (hp0 hd) U.A.pa)
  · have hN : NewSl dev nt us aligned win = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hy => hd hy.1
    unfold s1aRtSlots
    rw [hN, Set.union_empty]
    refine U.os1.mono fun w hw' => ?_
    rcases hw' with ⟨t, ht, K', hK, e⟩ | ⟨⟨ha, q', k, hq, hk, hin⟩, hn⟩  -- audit:anon-ok existential witnesses of an `OSOK.mono` set membership, not an `OSOK` record
    · exact Or.inl ⟨t, U.grow t .tcb ht, K', hK, e⟩
    · refine Or.inr ⟨⟨ha, q', k, U.grow q' k hq, hk, hin⟩, ?_⟩  -- audit:anon-ok existential witnesses of an `OSOK.mono` set membership, not an `OSOK` record
      rintro ⟨-, q'', k', hq', hk', hin'⟩
      rcases U.ex q'' k' hq' with h1 | ⟨hd', -⟩
      · exact hn ⟨ha, q'', k', U.sub q'' k' h1, hk', hin'⟩
      · exact hd hd'

set_option maxHeartbeats 16000000 in
/-- **`growChain` over three keep specs**: the same conclusion, taking what the decode keeps (the TCB words, the VCPU words, the page-table / ASID-table words) as WP facts
about this decode, instead of the conditions (`hresT`, `hresV`, `hown`) one way of proving them needs. -/
theorem untyped.decode.growChainOf (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U : Set U64} {Ac0 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac0 s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (pools : PoolNamed st OS s) (hal : ∀ b ∈ Ub, Aligned b)
    (hsp : SlotPlaced H OS)
    (a : A) (lbl len buf : U64)
    (tcbKeep : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
        L.mem q (runVcpuA t) = L.mem s (runVcpuA t) ⦄)
    (vcpuKeep : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o) ⦄)
    (tableKeep : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      VsKeep st (L.ksb s) Pt s q ⦄) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' : Set U64),
        (∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
            S1aRtIn st H Cs OS U Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
            OS' = s1aRtSlots OS1 dev nt us aligned win ∧
            ((nt.val = 2 ∨ nt.val = 3) → H1 = H →
              ∃ (Hr' Ac' : Set U64), S1aChainD st ar H' Cs OS' Vc Uq Ub Pt Pp Tb Hr' Te Kt Lv Re bits KLv n ia ie Ac' K Ty q)) ∨
        (H' = H ∧ OS' = OS ∧ q = s) ⦄ := by
  have R := UtDecP.of_live D D0.ch.sys.sys P source D0.ch.sys.ln D0.ch.sys.vr D0.ch.sys.ly
  have capSource : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans source)
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have hp0 : dev = false → 0 < p.val := fun hd => by
    subst hd
    exact D0.ch.sys.ly.ut0 slot P.src p sb fi capSource
  refine WP.spec_mono (WP.spec_and
    (untyped.decode.growRec hA KT D P D0.ch.sys D0.ch.sym source masks D0.ch.del.vr pools D0.ch.col D0.ch.kc hal
      D0.ch.vcc D0.ch.df D0.ch.r2.highHeaders D0.ch.hks D0.ch.r2 D0.ch.sep D0.ch.hik a lbl len buf)
    (WP.spec_and tcbKeep (WP.spec_and vcpuKeep tableKeep))) ?_
  rintro ⟨x, q, a'⟩ ⟨⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, hrec⟩, ktw, kvw, kvs⟩
  refine ⟨H', OS', ?_⟩
  rcases hrec with ⟨H1, OS1, s1, lo, hi', aligned, nt, us, dest, off, win, rt, rfl, r2, sep', hik', df', hdr'⟩ | none
  · refine Or.inl ⟨H1, OS1, s1, lo, hi', aligned, nt, us, dest, off, win, rt, rfl, fun hnt hr1 => ?_⟩
    have U := rt.creation
    have hole' : ∀ q' k, H q' = some k → q'.val + 2 ^ k.bits ≤ lo ∨ hi' ≤ q'.val := fun q' k hq =>
      U.hole q' k (by rw [hr1]; exact hq)
    have hoff := PtHG.offHole D0.ch.r2.footprint hole'
    have hTeH := D0.ch.r2.core.heap
    have hTe1 : ∀ p0 ∈ Te, H' p0 = some (.other (bits p0)) := fun p0 hp0 =>
      U.grow p0 _ (by rw [hr1]; exact (hTeH p0 hp0).1)
    have hTe2 : ∀ p0 ∈ Te, p0.val + 2 ^ bits p0 ≤ lo ∨ hi' ≤ p0.val := fun p0 hp0 => by
      have := hole' p0 _ (hTeH p0 hp0).1
      simpa [HKind.bits] using this
    rw [s1aRtPt_en hnt hoff, s1aRtTb_en hnt hoff D0.ch.r2.place.tables, s1aRtTe_en hTe1 hTe2,
      s1aRtLv_en hnt] at r2
    obtain ⟨Ac', blk'⟩ := h1.2.2.1
    have col' : S1aArmCol st H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Ub q :=
      { h5 with vh := fun v hv => U.grow v _ (by rw [hr1]; exact D0.ch.col.vh v hv) }
    exact ⟨_, Ac', S1aChainD.ofGrowEn rt hnt hr1 D0 hsp offState (rt.osokEnd hp0) (fun t ht => (ktw t ht).1)
      (fun t ht => (ktw t ht).2) kvw kvs h1.1 h1.2.1 blk' col' h6 df' r2 sep' hik'⟩
  · exact Or.inr none

/-- **The chain over the grown heap after an Endpoint / Notification retype** (module docstring). -/
theorem untyped.decode.growChain (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U : Set U64} {Ac0 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac0 s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (pools : PoolNamed st OS s) (hal : ∀ b ∈ Ub, Aligned b)
    (hsp : SlotPlaced H OS)
    (hresT : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ t ∈ H.tcbs, t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val)
    (hresV : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ v ∈ Vc, v.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ v.val)
    (hown : ∀ b, PtW Pt b → S1aRetypeWordOwner st H OS Kt s b)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' : Set U64),
        (∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
            S1aRtIn st H Cs OS U Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
            OS' = s1aRtSlots OS1 dev nt us aligned win ∧
            ((nt.val = 2 ∨ nt.val = 3) → H1 = H →
              ∃ (Hr' Ac' : Set U64), S1aChainD st ar H' Cs OS' Vc Uq Ub Pt Pp Tb Hr' Te Kt Lv Re bits KLv n ia ie Ac' K Ty q)) ∨
        (H' = H ∧ OS' = OS ∧ q = s) ⦄ :=
  untyped.decode.growChainOf hA KT D0 D P source masks pools hal hsp a lbl len buf
    (untyped.decode.keepTcbWords hA D P D0.ch.sys source masks hsp D0.ch.hks (T0 := H.tcbs)
      (Set.Subset.refl _) hresT a lbl len buf)
    (untyped.decode.keepVcpuWords hA D P D0.ch.sys source masks D0.I.vty D0.ch.del.vc D0.ch.col.vh hresV
      a lbl len buf)
    (untyped.decode.vsKeep hA D P D0.ch.sys source masks D0.ch.del.vr D0.ch.sep hown a lbl len buf)

end Fl4ProofsA64.P1.W7.R.ST
