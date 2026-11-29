/-
P1 (aarch64, gen 67): **`CoverZ` beside `StZ ∧ FrameOK` at the untyped decode** (Architect ruling of 2026-11-28
09:52Z, the decode-level `CoverZ` retype top) — gen 66's `untyped.retype.covZD` is retype-level (the destination's
`retype_dest` read at the state the retype runs from); the decode runs the retype from its restart state `s2`, with
`UtArgs` read at its start `s0`:

* **`untyped.retype.stZFCA`**: gen 66's `untyped.retype.stZFA` (same hypotheses) with `CoverZ` at `s0` carried to the
  end — MdbCovR's `untyped.retype.covR` at `CovZ` run from `s2`: `CoverZ` at `s2` by `CoverZ.keepO` (the restart
  keeps every `OS` cap), each destination slot covered by the CNode cap `retype_dest` read at `s0`
  (`untyped.retype_dest.covC`, moved to `s2` by `OSKeep`), the node-word facts from the scheduler invariant and the
  debug lists after the restart (`restart_qd`, as MdbFrU's `frQ`); **`untyped.retype.stZFCP`**: `Runnable` from
  `DecPre.run`.
* **`untyped.decode.stZFC`**: `untyped::decode` keeps `∃ H', StZ H' ∧ FrameOK H' ∧ CoverZ` (QueueDecUt's `decG`, the
  restart keeping `CoverZ` by `OSKeep`); `hsh` / `hRet` as in gen 64's `untyped.decode.stZF`, with `CoverZ` added.

(gen 70) `stZFCA`'s `hHn` is asked for a RAM retype only (`dev = false →`, as MdbUtA's `stZFA`).

No named premise; new theorems only. Case hypotheses those of `untyped.retype.stZFA`.
-/
import Fl4ProofsA64.P1.MdbCovZD
import Fl4ProofsA64.P1.MdbUtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section arch
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`stZFA` with `CoverZ`** (module docstring). -/
theorem untyped.retype.stZFCA (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega) {s0 s2 : S} {H' : Heap}
    (hT0 : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (hSt : StZ st H Cs OS s0) (hF : FrameOK st H OS s0)
    (hCZ : CoverZ st OS s0)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hDb : DbgTz st H.tcbs Cs s0)
    (hrun : Runnable (L.mem s0 (Fl4ProofsA64.P1.stA (L.curW s0))))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (h0 : 0#u64 ∈ Cs) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} (hsrc : slot ∈ OS)
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : aligned.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hinj : ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l)
    (hcan : ∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r => r.1 = .Ok () ∧
      StZ st H' Cs OS r.2.1 ∧ FrameOK st H' OS r.2.1 ∧ CoverZ st OS r.2.1 ⦄ := by
  obtain ⟨k, w⟩ := restart_frame (OS := OS) hO q e
  obtain ⟨q2, hDb2⟩ := restart_qd q hDb (runnable_ok hrun).1 e
  have hSt2 := StZ.restart hH hO q hSt k w
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -⟩ := id hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hdc' := untyped.retype_dest.covC hO hT0 hSt.1.1 (hx x hxm hx0) erd
  have hdn := UtArgs.hdn hT0 hx hU
  obtain ⟨hS2, -, hV2, hUZ2, -⟩ := hSt2.1
  obtain ⟨G, par, hM, -, -, hN, -, hTr, hUi⟩ := id hS2
  have hN0 := q2.nodes _ h0
  refine WP.spec_mono (WP.spec_and (untyped.retype.stZFA hA hH hO hW hT0 hSt hF q hDb hrun e h0 a hx hsrc hcs hU
      hdev hal hfi hA0 hAw hH' hHH' hHn hinj hcan)
    (untyped.retype.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hA hH hO ⟨hM, hTr, hUi⟩ hN hV2 hUZ2
      (hCZ.keepO k w.1) a hsrc (by rw [k.capA hsrc]; exact hcs) nt us dest off win aligned dev rfl hn
      (by rw [← hval]; exact hv64) hdev hal hfi hA0 hAw
      (nodeAt_aligned hN0 (by rw [debug_val]; omega) (by rw [debug_val]))
      (fun hb => capw_ne_node q2 hb h0 (by rw [debug_val]; omega) rfl)
      (KsOffA.node hSt2.2.2 h0 hN0 (by rw [debug_val]; omega)) (hDb2.dh _ h0) (fun j hj => (hdc' j hj).1)
      (fun j hj => by rw [k.capA (hdc' j hj).1]; exact hdn j hj) (fun j hj => hO.canon hW (hdc' j hj).1) hinj
      hcan hus fun j hj => ?_)) fun _ ⟨⟨e1, h1, h2⟩, _, h3⟩ => ⟨e1, h1, h2, h3⟩
  obtain ⟨z, hz, _, _, _, _, ez, hcv⟩ := (hdc' j hj).2
  exact ⟨z, hz, by rw [k.capA hz, ez]; exact CovZ.cnode hcv⟩

/-- **`stZFCA` with `Runnable` read off the decode's precondition** (`DecPre.run`). -/
theorem untyped.retype.stZFCP (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega) {s0 s2 : S} {H' : Heap}
    (hT0 : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (hSt : StZ st H Cs OS s0) (hF : FrameOK st H OS s0)
    (hCZ : CoverZ st OS s0)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hDb : DbgTz st H.tcbs Cs s0)
    {Scs : Set U64} {Z : U64 → Nat} {U Ac : Set U64} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H Sg Rp Scs Nt Z U Ac s0 cap extra)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (h0 : 0#u64 ∈ Cs) (a : A)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} (hsrc : slot ∈ OS)
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : aligned.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hHn : ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hinj : ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l)
    (hcan : ∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r => r.1 = .Ok () ∧
      StZ st H' Cs OS r.2.1 ∧ FrameOK st H' OS r.2.1 ∧ CoverZ st OS r.2.1 ⦄ :=
  untyped.retype.stZFCA hA hH hO hW hT0 hSt hF hCZ q hDb D.run e h0 a hx hsrc hcs hU hdev hal hfi hA0 hAw hH' hHH'
    (fun _ => hHn) hinj hcan

/-- **`untyped::decode` keeps `StZ ∧ FrameOK ∧ CoverZ`** (module docstring). -/
theorem untyped.decode.stZFC (hA : P0.ArchTotal ar) {s : S} (hSt : StZ st H Cs OS s) (hF : FrameOK st H OS s)
    (hCZ : CoverZ st OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) (lbl len slot buf ptr sb fi : U64)
    (dev : Bool)
    (hsh : machine.sharing_enabled st s = ok true →
      untyped.retype_shared st ar s a len slot (.Untyped ptr sb fi dev) buf extra ⦃ r s' _ =>
        ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ∧ CoverZ st OS s' ⦄)
    (hRet : ∀ (s2 : S) (reset : Bool) (aligned nt us dest off win : U64),
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 →
      UtArgs st s extra slot ptr sb fi dev reset aligned nt us dest off win → StZ st H Cs OS s2 →
      FrameOK st H OS s2 → CoverZ st OS s2 →
      untyped.retype st ar s2 a slot reset aligned nt us dest off win dev ⦃ r s' _ =>
        ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ∧ CoverZ st OS s' ⦄)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {X : Set U64} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) :
    untyped.decode st ar s a lbl len slot (.Untyped ptr sb fi dev) buf extra ⦃ r s' _ =>
      ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ∧ CoverZ st OS s' ⦄ :=
  untyped.decode.decG (P := fun _ s' => ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ∧ CoverZ st OS s') hA
    a lbl len slot buf ptr sb fi dev (fun _ => ⟨H, hSt, hF, hCZ⟩) hsh fun s2 reset aligned nt us dest off win e hU =>
      hRet s2 reset aligned nt us dest off win e hU (StZ.restartEq hH hO q hSt e)
        (hF.keepO (restart_frame hO q e).1)
        (hCZ.keepO (restart_frame hO q e).1 (restart_frame hO q e).2.1)

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1
