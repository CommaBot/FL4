/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **blocking `Recv` without a reply object for any bound notification**:
the two blocking arms behind one selector. `JStage3A.bndOK_blockA` splits `BndOKA ... false` into the arm that keeps
the receiver's SC (`recvBlockA`, `BndOKA ... true`) and the arm that returns it (`recvBlockUnbA`, `BndUnbA`), so
`hbn` is the weak `BndOKA ... false` and the post is the disjunction of the two arms' posts.

[S] as `recvBlockA` / `recvBlockUnbA` (endpoint idle or with waiting receivers; `can_reply = false`; `numNodes = 1`).
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockUnbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- `HRecvPostA` is monotone in its outcome. -/
theorem HRecvPostA.monoA {nA : U64} {n : Nat} {Cs : Set U64} {blocking canReply : Bool} {O O' : State Unit → Prop}
    (h : HRecvPostA st AR ar nA n Cs s a m blocking canReply σ O) (hO : ∀ σ', O σ' → O' σ') :
    HRecvPostA st AR ar nA n Cs s a m blocking canReply σ O' := by
  obtain ⟨s1, a1, σ1, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s1, a1, σ1, h1, h2, hO _ h3, h4, h5, h6⟩

set_option maxHeartbeats 4000000 in
/-- **Blocking `Recv` without a reply object** with any bound notification (`BndOKA ... false`). -/
theorem RecvPreA.recvBlockAnyA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send grant grantReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true false σ
      (fun σ' => (∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
          σ' = blkRecvA σ σ.curThread (specPtr p) x y) ∨
        (∃ y sc xs ns, σ.kheap σ.curThread = some (.tcb y) ∧ y.tcbSchedContext = some sc ∧
          σ.kheap sc = some (.schedContext xs ns) ∧
          σ' = blkRecvA (unbWaitA (preschedA σ) σ.curThread sc xs ns y) σ.curThread (specPtr p) x
            { y with tcbSchedContext := none })) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨xt, hkt, -⟩ := J.ep.tcb (L.curW s) htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  rcases J.toJStage3A.bndOK_blockA hcm htZ hkt (hbn xt hkc) with hb | hb
  · exact (J.recvBlockA hA hPl hCs h1 hmb hmax htu hcap hslot hcov hsc hp hk hcb
      (fun y hy => by rw [hkc] at hy; cases hy; exact hb)).monoA (fun _ h => Or.inl h)
  · exact (J.recvBlockUnbA hA hPl hCs h1 hmb hmax htu hcap hslot hcov hsc hp hk hcb
      (fun y hy => by rw [hkc] at hy; cases hy; exact hb)).monoA (fun _ h => Or.inr h)

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvBlockAnyA` at a syscall entry.** -/
theorem JSyscallA.recvBlockAnyA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send grant grantReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true false σ
      (fun σ' => (∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
          σ' = blkRecvA σ σ.curThread (specPtr p) x y) ∨
        (∃ y sc xs ns, σ.kheap σ.curThread = some (.tcb y) ∧ y.tcbSchedContext = some sc ∧
          σ.kheap sc = some (.schedContext xs ns) ∧
          σ' = blkRecvA (unbWaitA σ σ.curThread sc xs ns y) σ.curThread (specPtr p) x
            { y with tcbSchedContext := none })) := by
  have h := RecvPreA.recvBlockAnyA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hp hk hcb hbn
  rw [preschedA_noswitchA J.noSwitch] at h
  exact h

end
end

end Fl4ProofsA64.P3
