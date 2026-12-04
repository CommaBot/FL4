/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **a Reply invocation on a detached reply object, at the record.**

**`JSyscallA.replyDetachedA`**: `decode_invocation` on a Reply cap at a syscall entry whose reply object names no
thread. FL4's and the spec's reply transfer do nothing past the caller's Restart, so the record is the one
`of_restartCurA` gives. **`JSyscallA.replyDetachedDispA`** is the same arm in the dispatch top's shape (`DispPostA`),
for an IPC group.

No named premise beyond those of the record. New module.
-/
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3DispBaseA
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

set_option maxHeartbeats 1000000 in
/-- **Reply on a detached reply object, at a syscall entry** (module docstring). -/
theorem JSyscallA.replyDetachedA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hr : r ∈ Rp) {x : Reply} (hk : σ.kheap (specPtr r) = some (.reply x)) (hdet : x.replyTcb = none) :
    ∃ xc σ1 s1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      doReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1 = ({((), σ1)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s1, a) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a σ1 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ne1 : specPtr r ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr r) = some (.reply x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  -- the reply word is zero
  have h0 : L.mem s1 (Endp.rTcbA r) = 0#u64 := by
    obtain ⟨y, hy, he⟩ := J1.ep.reply r hr
    rw [hk1] at hy
    obtain rfl := KernelObject.reply.inj (Option.some.inj hy)
    exact optRef_none (he ▸ hdet)
  have htr : obj.Reply.tcb st r s1 = ok 0#u64 :=
    (eq_of_spec_fd (obj.Reply.tcb.spec (st := st) s1 r)).trans (by rw [h0])
  have hspec := replyTransfer_detached_specA (grant := grant) (t := σ.curThread) hk1 hdet
  refine ⟨xc, σ1, s1, hkc, rfl, hsp, hspec, ?_, J1⟩
  rw [hcap, decodeReply_programA]
  simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok, hst]
  rw [show ipc.do_reply_transfer st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (L.curW s) r grant =
      ok (L.wr s (stA (L.curW s)) sched.TS_RESTART, a) from replyTransfer_detachedA htr]
  simp only [bind_ok]
  rfl

/-- **The arm in the dispatch top's shape** (module docstring). -/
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
  obtain ⟨-, σ1, s1, -, -, hsp, hspec, hdec, J1⟩ :=
    J.replyDetachedA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp) hslot
      hcov hcap hext hr hk hdet
  exact ⟨.Ok (), s1, a, σ1, hdec, ⟨hsp, hspec⟩, A64RelS3.ofJ J1⟩

end

end

end Fl4ProofsA64.P3
