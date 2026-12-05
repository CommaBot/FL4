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

set_option maxHeartbeats 8000000 in
/-- **`take_reply` of a reply linked to a receive-blocked thread `i ≠ t`, at the record** (module docstring). -/
theorem JStage3A.takeReplyCancelRecvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (t : U64) {rr : U64} {rg : Bool} (hrr : rr ∈ H.replies)
    {i : U64} (hi : L.mem s (Endp.rTcbA rr) = i) (hi0 : i ≠ 0#u64) (hit : i ≠ t)
    (hiT : i ∈ Z.T) {xi : Tcb} (hki : σ.kheap (specPtr i) = some (.tcb xi))
    {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload} (hs : xi.tcbState = .blockedOnReceive e' ro d) :
    endpoint.take_reply st ar s a t (.Reply rr rg) ⦃ r =>
      r.1 = rr ∧ r.2.2 = a ∧ ∃ σ1 x1 Q Rl,
        cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
        JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 a σ1 m ∧
        WritesIn st s r.2.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        SchedFrameA σ σ1 ∧ QKeepA σ σ1 ∧ σ1.kheap (specPtr i) = some (.tcb x1) ∧ x1.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr i → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ1.kheap q = σ.kheap q) ∧
        σ1.curThread = σ.curThread ∧ σ1.idleThread = σ.idleThread ∧ σ1.curSc = σ.curSc ⦄ := by
  have body : endpoint.take_reply st ar s a t (.Reply rr rg) ⦃ r =>
      r.1 = rr ∧ r.2.2 = a ∧ ∃ σ1 x1 Q Rl,
        cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
        JStage3BA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 a σ1 m ∧
        WritesIn st s r.2.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        SchedFrameA σ σ1 ∧ QKeepA σ σ1 ∧ σ1.kheap (specPtr i) = some (.tcb x1) ∧ x1.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr i → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ1.kheap q = σ.kheap q) ∧
        σ1.curThread = σ.curThread ∧ σ1.idleThread = σ.idleThread ∧ σ1.curSc = σ.curSc ⦄ := by
    subst hi
    simp only [endpoint.take_reply]
    step with obj.Reply.tcb.spec as ⟨i', hi'⟩
    step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
    subst hi'
    simp only [hbn, hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [tcb_ne_eqA]
    apply spec_ok_bindA
    simp only [hit, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine WP.spec_bind (JStage3A.toBA J |>.cancelRecvAny_recA hA hiT hki hs hCs hmb hmax htu) ?_
    rintro ⟨s1, a1⟩ ⟨ha1, σ1, x1, Q, R, hcan, J1, -, w1, -, F1, Qk1, hk1, hin, -, hoth, hct, hid, hcs⟩
    dsimp only at ha1 J1 w1 ⊢
    exact (WP.spec_ok _).2 ⟨rfl, ha1, σ1, x1, Q, R, hcan, J1, w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩
  refine WP.spec_mono (WP.spec_and (J.takeReply_rpA hA hPl hnA t hrr) body) ?_
  rintro ⟨rv, s1, a1⟩ ⟨regs, hrv, ha, σ1, x1, Q, Rl, hcan, J1, w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩
  dsimp only at regs hrv ha J1 w1 ⊢
  have hmem : ((), σ1) ∈ (cancelIpc (Z := Unit) (specPtr i) σ).1 := by rw [hcan]; exact Set.mem_singleton _
  have SV : SchedValidA σ1 := by
    have hI := SchedValidA.toFIA J.schedValid
    have hBA : BAs [specPtr i] σ := fun u hu y sc e hsc => by
      have hu' : u = specPtr i := List.mem_singleton.1 hu
      subst hu'
      rw [hki] at e
      obtain rfl := KernelObject.tcb.inj (Option.some.inj e)
      obtain ⟨y', k, ey, ea⟩ := hI.1.blk (specPtr i) xi sc hki (by rw [hs]; rfl) hsc
      exact ⟨xi, sc, hki, hsc, y', k, ey, ea⟩
    have hrecv : RecvSt (specPtr i) σ := fun y hy => by
      rw [hki] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      exact ⟨e', ro, d, hs⟩
    have hC := cancelIpcRecv_fia (specPtr i) σ σ ⟨hI, J.rqDomPrio, ⟨KI.refl _ σ, hBA⟩, hrecv⟩ ((), σ1) hmem
    exact SchedValidB.toA hC.1.1 hC.1.2
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.finRpA hA hPl hnA regs σ1
  exact ⟨hrv, ha, σ1, x1, Q, Rl, hcan,
    J.of_stepFinA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) w1 F1.1 F1.2.1 Qk1 F1.2.2
      (fun _ _ => rfl) bxi sysl symL userOK j7 J1.sr J1.ep J1.ntfn J1.reply J1.bufCover J1.bufAl
      J1.idleNoFault J1.mcp J1.yieldRel J1.sinv J1.sidle J1.runVcpu J1.blkQ SV,
    w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩

end

end

end Fl4ProofsA64.P3
