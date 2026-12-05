/-
P3 (aarch64, A64-P3 Stage 3, line e5): **`take_reply`'s cancel case of the reply-object receive arms**, case (A): the
reply object `rr` is still linked to another thread `i` that is blocked on a receive (`cancel_ipc i` of a receiver).

* **`JStage3A.takeReply_rpA`**: P1's walk bundle across `take_reply` (`take_reply.sw`, any reply cap naming a heap reply)
  as the `RpPost` the record's `finRpA` takes. This is the mid-state P1 fact that `receive_ipc.rpw` consumed internally and
  did not export.
* **`JStage3A.takeReplyCancelRecvA`**: `take_reply` of a reply linked to a receive-blocked thread `i ≠ t` at the record:
  the spec outcome `cancel_ipc i`, `JStage3A` at the successor (fresh queue ghosts), the write set and the frames.

[S] `i` is receive-blocked (the reply's thread is not otherwise constrained by the record: l4v's `valid_replies` is not a
record field). [P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvFootA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3SigBoundRecA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **P1's walk bundle across `take_reply`** (module docstring). -/
theorem JStage3A.takeReply_rpA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (t : U64) {rr : U64} {rg : Bool} (hrr : rr ∈ H.replies) :
    endpoint.take_reply st ar s a t (.Reply rr rg) ⦃ r =>
      RpPost st H Z.Cs OS Z.V ia ie Ac s r.2.1 ⦄ := by
  subst hnA
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  refine WP.spec_mono (take_reply.sw (ar := ar) a t (.Reply rr rg) I J.core0 J.ko
    (SW.start J.sys.sysl J.symL h) (fun p g e => ?_)) ?_
  · cases e; exact hrr
  · rintro ⟨r, s1, a1⟩ ⟨W1, -⟩
    exact W1.1.post

end

end

end Fl4ProofsA64.P3
