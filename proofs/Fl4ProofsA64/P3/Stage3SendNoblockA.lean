/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **non-blocking Endpoint send / call with no receiver, at the record.**

**`JSyscallA.sendNoblockA`**: `decode_invocation` on an Endpoint send cap at a syscall entry with `block = false` and an
endpoint that is idle or holds waiting senders. FL4 and the spec's `send_ipc` do nothing past the caller's Restart, so
the record is the one `of_restartCurA` gives. Any `call` / `donate` / grant flags.

**`JSyscallA.sendNoblockDispA`** is the same arm in the dispatch top's shape (`DispPostA`), for an IPC group.

No named premise beyond those of the record. New module.
-/
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.EpSendBlkA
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
/-- **Non-blocking send with no receiver, at a syscall entry** (module docstring). -/
theorem JSyscallA.sendNoblockA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    ∃ xc σ1 s1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendIpc (Z := Unit) false call badge.bv grant grantReply don σ.curThread (specPtr p) σ1 =
        ({((), σ1)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) false call don fp buf extra =
        ok (.Ok (), s1, a) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a σ1 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  have body := send_ipc_noblockA (st := st) (ar := ar) s1 a σ1 J1.ep hp hk1 hc call badge grant grantReply don
    (L.curW s)
  obtain ⟨r, eb, hr, hspec⟩ := exists_of_specA body
  subst hr
  refine ⟨xc, σ1, s1, hkc, rfl, hsp, ct ▸ hspec, ?_, J1⟩
  rw [hcap, decodeEndpoint_programA]
  simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, hst]
  rw [show endpoint.send_ipc st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a false call badge grant grantReply don
      (L.curW s) p = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART, a) from eb]
  simp only [bind_ok]
  rfl

/-- **The arm in the dispatch top's shape** (module docstring). -/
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
  obtain ⟨-, σ1, s1, -, -, hsp, hspec, hdec, J1⟩ :=
    J.sendNoblockA (lbl := lbl) (len := len) (buf := buf) (call := call) (don := don) (fp := fp) hslot hcov hcap hext
      hp hk hc
  exact ⟨.Ok (), s1, a, σ1, hdec, ⟨hsp, hspec⟩, A64RelS3.ofJ J1⟩

end

end

end Fl4ProofsA64.P3
