/-
P1 (aarch64, gen 64): **`FrameOK` beside `StZ` through retype and the untyped decode, and the node-word case
hypotheses `hnC` / `hhd0` from the decode's start** (goal 2 of the 2026-11-28 07:33Z ruling).

* **`hnC` / `hhd0`.** Gen 62's `untyped.retype.stZQ` already derives them from facts at the retype's start state:
  `hnC` (node 0's `DEBUG_TCBS` word is no cap-slot word) from the scheduler invariant's node placement
  (`capw_ne_node`: the nodes lie off the TCBs' low words and off `Ω`, `SchedQueuesInvX`'s `omega` / `nodes`; not a
  boot fact over `H`: the nodes are placed by the invariant itself), `hhd0` (node 0's head `0` or a heap TCB) from
  `DbgTz.dh`. **`untyped.retype.frQ`** does the same for gen 63's `untyped.retype.fr`.
* The decode runs the retype from the restart state `s2`, so those facts are needed at `s2`. **`restart_qd`**: the
  decode's restart (`set_thread_state` of the current thread to `Restart`) keeps `SchedQueuesInvX` (P1
  `sched.set_thread_state.inv`, the new state runnable; the exception set loses the current thread) and `DbgTz` (its
  footprint is TCB fields and node words, `Foot0.dbg`), given that the current thread is not blocked (`hnb`, case
  hypothesis: l4v `ct_active` at a system call).
* **`untyped.retype.stZFU`**: a non-reset retype the decode checked carries `StZ ∧ FrameOK` with the scheduler
  invariant and the debug lists taken **at the decode's start** (no `hnC` / `hhd0`, no facts at `s2`): gen 62's
  `untyped.retype.stZU` and `frQ` at the restart state.
* **`untyped.decode.stZF`**: `untyped::decode` keeps `∃ H', StZ H' ∧ FrameOK H'` (QueueDecUt's `decG`; the restart
  keeps `FrameOK` by `OSKeep`); `hsh` / `hRet` as in gen 62's `untyped.decode.stZ`, with `FrameOK` added.

(gen 70) `frQ` / `stZFU`'s `hHn` is asked for a RAM retype only (`dev = false →`; device frames are no ghost-heap
objects, ruling of 2026-11-28 11:32Z).

No named premise; new definitions and theorems only. Case hypotheses: `untyped.retype.stZU`'s and `fr`'s (`hH'`,
`hHH'`, `hHn` on the grown heap), `hnb`.
-/
import Fl4ProofsA64.P1.MdbFrK
import Fl4ProofsA64.P1.MdbUtD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **The decode's restart keeps the scheduler invariant and the debug lists** (module docstring). -/
theorem restart_qd {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s s2 : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hDb : DbgTz st H.tcbs Cs s)
    (hnb : ¬ Blocked (L.mem s (stA (L.curW s))))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2) :
    SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ X ∧ y ≠ L.curW s} s2 Q Rq ∧ DbgTz st H.tcbs Cs s2 := by
  have h1 := sched.set_thread_state.inv s (L.curW s) _ Q Rq q q.curT not_blocked_restart (Or.inr hnb)
    ⟨fun _ _ _ _ _ => runnable_restart, fun _ _ _ => runnable_restart, fun _ => runnable_restart⟩
  have h2 := sched.set_thread_state.kw (Sg := ∅) (Scs := ∅) (Z := fun _ => 0) (Es := ∅) s (L.curW s)
    sched.TS_RESTART q q.curT
  rw [e, WP.spec_ok] at h1 h2
  exact ⟨h1, Foot0.dbg q.tcbs (fun c hc => q.nodes c hc) h2 hDb⟩

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped.retype.fr` with `hnC` / `hhd0` from the scheduler invariant and the debug lists** (module
docstring; gen 62's `stZQ` derivation). -/
theorem untyped.retype.frQ (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} {H' : Heap} (hSt : StZ st H Cs OS s)
    (hF : FrameOK st H OS s) (hHH' : ∀ q k, H q = some k → H' q = some k)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hDb : DbgTz st H.tcbs Cs s) (h0 : 0#u64 ∈ Cs) (a : A)
    {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (nt us dcn off len base : U64) (device : Bool) (hdv : device = dev) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : base.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hHn : dev = false →
      ∀ j, j < len.val → ∀ k, newKind nt.val us.val = some k → H' (bjA base (zA nt.val us) j) = some k)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => FrameOK st H' OS r.2.1 ⦄ :=
  untyped.retype.fr hA hH hO hSt hF hHH' a hsrc hcs nt us dcn off len base device hdv hn hz hdev hal hfi hA0 hAw
    hHn h0 (q.nodes _ h0) (fun hb => capw_ne_node q hb h0 (by rw [debug_val]; omega) rfl) (hDb.dh _ h0) hdO hdn
    hdc hinj hcan hus

set_option maxHeartbeats 1000000 in
/-- **A non-reset retype the decode checked carries `StZ ∧ FrameOK`, the scheduler invariant and the debug lists
taken at the decode's start** (module docstring). -/
theorem untyped.retype.stZFU (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega) {s0 s2 : S} {H' : Heap}
    (hT0 : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (hSt : StZ st H Cs OS s0) (hF : FrameOK st H OS s0)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hDb : DbgTz st H.tcbs Cs s0)
    (hnb : ¬ Blocked (L.mem s0 (Fl4ProofsA64.P1.stA (L.curW s0))))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (h0 : 0#u64 ∈ Cs) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} (hsrc : slot ∈ OS)
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : aligned.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hdn : ∀ j, j < win.val → capA st s0 (djA dest off j) = .Null)
    (hinj : ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l)
    (hcan : ∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r => r.1 = .Ok () ∧
      StZ st H' Cs OS r.2.1 ∧ FrameOK st H' OS r.2.1 ⦄ := by
  obtain ⟨k, w⟩ := restart_frame (OS := OS) hO q e
  obtain ⟨q2, hDb2⟩ := restart_qd q hDb hnb e
  have hSt2 := StZ.restart hH hO q hSt k w
  obtain ⟨x, hxm, hx0, _, _, _, -, -, erd, -⟩ := id hU
  have hdO : ∀ j, j < win.val → djA dest off j ∈ OS := fun j hj =>
    (untyped.retype_dest.cov hO hT0 hSt.1.1 (hx x hxm hx0) erd j hj).1
  exact WP.spec_mono (WP.spec_and (untyped.retype.stZU hA hH hO hW hT0 hSt.1.1 k hSt2 q2 hDb2 h0 a hx hsrc hcs hU
      hn hz hdev hal hfi hA0 hAw hH' hdn hinj hcan hus)
    (untyped.retype.frQ hA hH hO hSt2 (hF.keepO k) hHH' q2 hDb2 h0 a hsrc (by rw [k.capA hsrc]; exact hcs)
      nt us dest off win aligned dev rfl hn hz hdev hal hfi hA0 hAw hHn hdO
      (fun j hj => by rw [k.capA (hdO j hj)]; exact hdn j hj) (fun j hj => hO.canon hW (hdO j hj)) hinj hcan hus))
    fun _ ⟨⟨e1, h1⟩, h2⟩ => ⟨e1, h1, h2⟩

/-- **`untyped::decode` keeps `StZ ∧ FrameOK`** (module docstring). -/
theorem untyped.decode.stZF (hA : P0.ArchTotal ar) {s : S} (hSt : StZ st H Cs OS s) (hF : FrameOK st H OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) (lbl len slot buf ptr sb fi : U64) (dev : Bool)
    (hsh : machine.sharing_enabled st s = ok true →
      untyped.retype_shared st ar s a len slot (.Untyped ptr sb fi dev) buf extra ⦃ r s' _ =>
        ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ⦄)
    (hRet : ∀ (s2 : S) (reset : Bool) (aligned nt us dest off win : U64),
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 →
      UtArgs st s extra slot ptr sb fi dev reset aligned nt us dest off win → StZ st H Cs OS s2 →
      FrameOK st H OS s2 →
      untyped.retype st ar s2 a slot reset aligned nt us dest off win dev ⦃ r s' _ =>
        ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ⦄)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {X : Set U64} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) :
    untyped.decode st ar s a lbl len slot (.Untyped ptr sb fi dev) buf extra ⦃ r s' _ =>
      ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s' ⦄ :=
  untyped.decode.decG (P := fun _ s' => ∃ H' : Heap, StZ st H' Cs OS s' ∧ FrameOK st H' OS s') hA a lbl len slot
    buf ptr sb fi dev (fun _ => ⟨H, hSt, hF⟩) hsh fun s2 reset aligned nt us dest off win e hU =>
      hRet s2 reset aligned nt us dest off win e hU (StZ.restartEq hH hO q hSt e)
        (hF.keepO (restart_frame hO q e).1)

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1
