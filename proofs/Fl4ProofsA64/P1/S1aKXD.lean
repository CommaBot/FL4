/-
P1 (aarch64, Wave 19 slot 2, layer A, part 1): **`S1aKX`, the chain with the kernel base kept and R2's witnesses existentially quantified**.

`S1aChain` indexes `r2 : S1aR2 … Pp Tb Hr Te … Lv Re bits …` by the witnesses `Pp Tb Hr Te Lv Re bits` (`highRoots : Hr = HvRt st OS s`); every
other field is free of them. An arm that deletes a capability can shrink `HvRt`, so its post can only be a chain at *other* witnesses
(`S1aR2Ex`). The frozen `S1aKD` / `KDec` / `gen.chainK` fix the witnesses along a whole run; this layer (new files only) quantifies them.

* **`S1aKX Ub s0 s`**: `∃ Pp Tb Hr Te Lv Re bits, S1aKD …` (`Pt Kt KLv n K Ty` stay fixed, the `S1aR2Ex` set); `S1aKX.ofKD`, `S1aKX.tr`.
* **`KDecX`**: `KDec` with the post `S1aKX`; it does not mention the start witnesses; **`KDecX.ofKD`** turns every existing `KDec` into one.
* Lifting method: a stage lemma `chainDK` (chain at fixed witnesses `→` `S1aKD` at the same witnesses) is lifted by `S1aKX.ofKD` at its use,
  so no stage lemma is copied; only the bodies that *continue from the arm's post state* (S1aKXInv, S1aKXTop) are re-proved.
Named premises: none new ([P] `P0.ArchTotal` as the stages). No [J]/[W]/[S]; no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbGen

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The chain with the kernel base kept, at some R2 witnesses** (module docstring). -/
def S1aKX (H : Heap) (Cs OS Vc Uq Ub Pt Kt : Set U64) (KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s0 s : S) : Prop :=
  ∃ (Pp Tb Hr Te : Set U64) (Lv Re bits : U64 → Nat),
    S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

variable (st ar) in
/-- **`KDec` with the post `S1aKX`** (the start witnesses are those of the chain in scope, not part of the type). -/
def KDecX (H : Heap) (Cs OS Vc Uq Ub Pt Kt : Set U64) (KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) (a : A) (cptr : U64)
    (call blk don fp : Bool) : Prop :=
  ∀ r1 cap buf info e length, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
    obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
    syscall.decode_invocation st ar s a info.label length r1.slot cap blk call don fp buf e ⦃ _ s1 _ =>
      S1aKX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s s1 ⦄

local notation "KX" Ub:max s0:max s:max => S1aKX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s0 s

/-- A `S1aKD` step is a `S1aKX` step (witnesses unchanged). -/
theorem S1aKX.ofKD {s0 s : S} (h : S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s) :
    KX Ub s0 s :=
  ⟨_, _, _, _, _, _, _, h⟩

/-- **Compose** (`S1aKD.tr` at the witnesses of the last step). -/
theorem S1aKX.tr {s0 s1 s2 : S} {Ub1 : Set U64} (hs : Ub1 ⊆ Ub) (k : L.ksb s1 = L.ksb s0) (h : KX Ub1 s1 s2) :
    KX Ub s0 s2 :=
  let ⟨_, _, _, _, _, _, _, h⟩ := h
  ⟨_, _, _, _, _, _, _, S1aKD.tr hs k h⟩

/-- **Every `KDec` is a `KDecX`.** -/
theorem KDecX.ofKD {s : S} {a : A} {cptr : U64} {call blk don fp : Bool}
    (h : KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a cptr call blk don fp) :
    KDecX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s a cptr call blk don fp :=
  fun r1 cap buf info e length er ec ei eb er2 =>
    WP.spec_mono (h r1 cap buf info e length er ec ei eb er2) fun r hr => by
      obtain ⟨_, s1, _⟩ := r
      exact S1aKX.ofKD hr

end Fl4ProofsA64.P1.W7.R.ST
