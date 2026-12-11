import Fl4ProofsA64.P1.S1aActUtKtS2
import Fl4ProofsA64.P1.S1aHiRetype

/-!
P1 (aarch64, Wave 33 slot 4, W34 Step-0 first item): **what `growChain`'s `hown` / `hresT` / `hresV` were for, from `hfresh` alone.**

`hfresh`: a childless RAM Untyped has free index `0` (so the reset, if the decode asks for one, clears nothing). Under it a Retype writes no word of any heap object (`ValidUntypedA`).

* **`ut_hresT_fresh`**, **`ut_hresV_fresh`**: `growChain`'s `hresT` and `hresV`, as stated there.
* **`untyped.decode.vsKeepF`**: the **conclusion** of `untyped.decode.vsKeep` (`VsKeep`: no page-table or ASID-table word changes) with `hown` replaced by `hfresh` and `PtHG` (every table lies in a heap object).
* **`ut_fresh`**: the three at the Retype state over `AR1` (`fi = 0`).

**`hown` itself is not derived, and does not follow.** It says every table word has an owner (a live range-keyed cap, or a kernel table); `ValidUntypedA` and `PtHG` say where the words are, not that a cap names them, and a table whose last cap was deleted has none.
So `growChain` as stated still needs `hown`; using `vsKeepF` in its place takes a split of `growChain` (an existing file, not touched here).

Premises: `hfresh` (a per-run condition on the invoked Untyped). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {A : Type _} {ar : machine.Arch A} {H : Heap} {Cs OS Pt : Set U64} {s : S} {ia ie : Nat}
  {slot p sb fi : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {U Ac Sg Scs Vc Ub : Set U64} {Z : U64 → Nat}

/-- Under `hfresh`, every heap object lies off the region of a childless RAM source. -/
theorem ut_regionOff_fresh (V : ValidUntypedA st H OS s) (src : slot ∈ OS)
    (cap : capA st s slot = .Untyped p sb fi dev)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    (ram : dev = false) (childless : cdt.ensure_no_children st s slot = ok (.Ok ()))
    {t : U64} {k : HKind} (obj : H t = some k) :
    t.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
  have source := cap
  rw [ram, hfresh ram childless] at source
  have off := V slot src p sb 0#u64 source t k obj
  have zero : (0#u64 : U64).val = 0 := rfl
  rw [zero, Nat.add_zero] at off
  exact off

/-- **`growChain`'s `hresT` from `hfresh`.** -/
theorem ut_hresT_fresh (V : ValidUntypedA st H OS s) (src : slot ∈ OS)
    (cap : capA st s slot = .Untyped p sb fi dev)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64) :
    dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ t ∈ H.tcbs, t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := fun ram childless t ht => by
  have off := ut_regionOff_fresh V src cap hfresh ram childless (t := t) (k := .tcb) ht
  have e : (2 : Nat) ^ HKind.tcb.bits = 4096 := by simp [HKind.bits]
  rwa [e] at off

/-- **`growChain`'s `hresV` from `hfresh`** (each VCPU of `Vc` is a 4 KiB object, `VcH`). -/
theorem ut_hresV_fresh (V : ValidUntypedA st H OS s) (src : slot ∈ OS)
    (cap : capA st s slot = .Untyped p sb fi dev)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64) (vh : VcH H Vc) :
    dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ v ∈ Vc, v.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ v.val := fun ram childless v hv => by
  have off := ut_regionOff_fresh V src cap hfresh ram childless (vh v hv)
  have e : (2 : Nat) ^ (HKind.other 12).bits = 4096 := by simp [HKind.bits]
  rwa [e] at off

set_option maxHeartbeats 4000000 in
/-- **A Retype under `hfresh` keeps every `VsR` word** (`vsKeep`'s conclusion without `hown`). -/
theorem untyped.decode.vsKeepF (total : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt) (tables : PtHG H Pt)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ s' _ =>
      VsKeep st (L.ksb s) Pt s s' ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have hks : dev = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun hd => by
    subst hd
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have hkw := B.ly.ksw
  have source : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans cap)
  have asv : ∀ b, AsW (L.ksb s) b → (L.ksb s).val + 772352 ≤ b.val ∧ b.val < (L.ksb s).val + 773376 := by
    rintro b ⟨o, o1, o2, -, rfl⟩
    have : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_val, Nat.mod_eq_of_lt (by omega)]
    omega
  -- a table word lies in a heap object, so off the free part of the source
  have tableOff : dev = false → ∀ i : U64, capA st s slot = .Untyped p sb i false → ∀ b, PtW Pt b →
      ¬ (p.val + i.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
    rintro - i c b ⟨t, ht, o, ho, -, rfl⟩
    obtain ⟨-, base, z, obj, low, high⟩ := tables t ht
    have fit := P.heap.fits base _ obj
    have off := B.sys.stz.1.2.2.1 slot P.src p sb i c base _ obj
    simp only [HKind.bits] at fit off
    have v : (wa t o).val = t.val + o.val := wadd_val (by omega)
    omega
  refine WP.spec_mono (untyped.decode.keepVsWords total D P B cap masks vr (X := {b | VsR (L.ksb s) Pt b})
    (fun b hb => hb) ?_ ?_ a lbl len buf) fun r h => ?_
  · intro ram b hb touch
    rcases hb with table | asid
    · exact tableOff ram fi (ram ▸ source) b table touch
    · have := asv b asid
      rcases hks ram with g | g <;> omega
  · intro ram childless b hb touch
    rcases hb with table | asid
    · have c := source
      rw [ram, hfresh ram childless] at c
      have zero : (0#u64 : U64).val = 0 := rfl
      exact tableOff ram 0#u64 c b table (by rw [zero, Nat.add_zero]; exact touch)
    · have := asv b asid
      have pos := Nat.two_pow_pos sb.val
      rcases hks ram with g | g <;> omega
  · obtain ⟨x, s', a'⟩ := r
    exact fun b hb => h b hb

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

/-- **Closed**: at the Retype state over `AR1`, `hfresh` holds (`fi = 0`), and with it `hresT`, `hresV` and the decode keeps every table word. No premises. -/
theorem ut_fresh {mn mu : U64} {r mt sl : U64} {uw : U64 → U64} (a : WA) (lbl len buf : U64) :
    (∀ t ∈ (HK).tcbs, t.val + 4096 ≤ (bwv UTb).val ∨ (bwv UTb).val + 2 ^ (20#u64).val ≤ t.val) ∧
    (∀ v ∈ (∅ : Set U64), v.val + 4096 ≤ (bwv UTb).val ∨ (bwv UTb).val + 2 ^ (20#u64).val ≤ v.val) ∧
    untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a lbl len (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) buf witExtra ⦃ _ q _ =>
      VsKeep bst (bL.ksb (witSuN mn mu r wNow mt sl uw)) (w1Pt ∪ {bwv KTb}) (witSuN mn mu r wNow mt sl uw) q ⦄ := by
  obtain ⟨_, _, _, D⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have V := D.ch.sys.sys.stz.1.2.2.1
  have P := ut_sysPlaceK (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : capA bst (witSuN mn mu r wNow mt sl uw) (bwv (RRb + 32 * 53)) =
      .Untyped (bwv UTb) 20#u64 0#u64 false := wit_capU
  have childless : cdt.ensure_no_children bst (witSuN mn mu r wNow mt sl uw) (bwv (RRb + 32 * 53)) =
      ok (.Ok ()) → (0#u64 : U64) = 0#u64 := fun _ => rfl
  refine ⟨?_, fun v hv => hv.elim, ?_⟩
  · intro t ht
    have valid := V _ P.src (bwv UTb) 20#u64 0#u64 source t .tcb ht
    have e : (2 : Nat) ^ HKind.tcb.bits = 4096 := by simp [HKind.bits]
    have zero : (0#u64 : U64).val = 0 := rfl
    rw [e, zero, Nat.add_zero] at valid
    exact valid
  · exact untyped.decode.vsKeepF Wit2.ar1_total ut_decPreK P D.ch.sys ((capA_eq _ _).trans (congrArg ok source)) rfl
      D.I.del.vr D.ch.r2.footprint (fun _ => childless) a lbl len buf

end

end Fl4ProofsA64.P3.Wit
