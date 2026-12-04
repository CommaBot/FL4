/-
P3 (aarch64, A64-P3 Stage 3, Integration round 2): **the IPC arms in the dispatch top's shape** (`DispPostA` with
`Sched.BodyOKA`), one wrapper per arm of lift 2b whose spec step changes nothing past the caller's `Restart`.

* `JSyscallA.sendNoblockDispA`: `sendNoblockA`; `JSyscallA.replyDetachedDispA`: `replyDetachedA`. Both end at the
  caller's `Restart`, so `BodyEndA` is `BodyEndA.ofKeep` with `BodyKeepA.refl`.

No named premise beyond those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3SendNoblockA
import Fl4ProofsA64.P3.Stage3ReplyDetachedA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **Non-blocking send with no receiver in the dispatch top's shape.** -/
theorem JSyscallA.sendNoblockDispA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot false call don fp buf extra (fun σ' =>
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
      sendIpc (Z := Unit) false call badge.bv grant grantReply don σ.curThread (specPtr p) σ' =
        ({((), σ')}, False)) := by
  obtain ⟨xc, σ1, s1, hkc, e1, hsp, hspec, hdec, J1⟩ :=
    J.sendNoblockA (lbl := lbl) (len := len) (buf := buf) (call := call) (don := don) (fp := fp) hslot hcov hcap hext
      hp hk hc
  have B : BodyEndA σ σ1 m := BodyEndA.ofKeep J hkc (e1 ▸ BodyKeepA.refl _)
  exact ⟨.Ok (), s1, a, σ1, hdec, ⟨hsp, hspec⟩, curW_keptA J.toJStage3A J1 B.2, A64RelS3.ofJ J1 B.1⟩

/-- **Reply on a detached reply object in the dispatch top's shape.** -/
theorem JSyscallA.replyDetachedDispA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hr : r ∈ Rp) {x : Reply} (hk : σ.kheap (specPtr r) = some (.reply x)) (hdet : x.replyTcb = none) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot blk call don fp buf extra (fun σ' =>
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
      doReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ' = ({((), σ')}, False)) := by
  obtain ⟨xc, σ1, s1, hkc, e1, hsp, hspec, hdec, J1⟩ :=
    J.replyDetachedA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp) hslot
      hcov hcap hext hr hk hdet
  have B : BodyEndA σ σ1 m := BodyEndA.ofKeep J hkc (e1 ▸ BodyKeepA.refl _)
  exact ⟨.Ok (), s1, a, σ1, hdec, ⟨hsp, hspec⟩, curW_keptA J.toJStage3A J1 B.2, A64RelS3.ofJ J1 B.1⟩

end

end

end Fl4ProofsA64.P3
