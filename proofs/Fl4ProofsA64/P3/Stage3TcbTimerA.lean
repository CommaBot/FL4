/-
P3 (aarch64, A64-P3 Stage 4, tcbtimer): **TCB SetTimer at the record**.

* **`JSyscallA.setTimerA`**: `decode_invocation` on a Thread cap with the `TCBSetTimer` label at a syscall entry: the
  caller's `Restart`, then `timer.insert target deadline badge` (`tcb::decode`; no reply, no `Running`). The spec is
  `invokeFl4Tcb (.setTimer ..)` (`fl4SetTcbTimer` on the queue read from the tree), whose only visible effect is
  `reprogramTimer := reprogramTimer || earliest`; the record follows `JStage3A.rec_tdrA`
  (`Stage3TcbTimerRecA`: the timer words and the current core's `REPROGRAM` word).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`: the remote
stall is a no-op and a previously armed target is owned by the current core). The timer-tree invariant comes from
the record (`BlkOK`, `TInv.rb`); `TimerRB` needs no new field. The decode succeeds (`2 ≤ len`); the `Err` returns are
not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbTimerRecA
import Fl4ProofsA64.P3.TcbInvokeTimerSpecA
import Fl4ProofsA64.P3.Stage3TcbTlsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **TCB SetTimer at a syscall entry** (module docstring). -/
theorem JSyscallA.setTimerA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t d bd : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetTimer) (hlen : ¬ len < 2#u64)
    (hd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok d)
    (hbd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok bd) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((invokeFl4Tcb (.setTimer (specPtr t) d.bv bd.bv)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have htT : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
  have blk1 := J1.blkA
  have hcpu : L.cpu s1 ∈ Z.Cs := J1.sr.sch.cpuCs
  have hT := TInv.tcbs blk1
  have hR := TInv.rb blk1
  have hN := TInv.nodes blk1
  obtain ⟨W, hW⟩ := hR.tree (L.cpu s1) hcpu
  have hlocal : L.mem s1 (tdA t) ≠ 0#u64 → (L.mem s1 (thA t)).val >>> 8 = (L.cpu s1).val := by
    intro hne
    obtain ⟨c, hc, W', hW', hyW⟩ := hR.armed t htT hne
    rw [hW'.core t hyW]
    have e1 := hCs c hc
    have e2 := hCs (L.cpu s1) hcpu
    rw [h1] at e1 e2
    omega
  have both := WP.spec_and (timer.insert.foot s1 t d bd blk1 htT)
    (tcbTimerInsert_queueA (T := H.tcbs) (Cs := Z.Cs) s1 t d bd hT htT hR hN hcpu hW hlocal)
  obtain ⟨s2, hins, ⟨blk2, -, w0, -⟩, hStore⟩ := exists_of_specA both
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      Fl4ProofsA64.P1.decode_set_timer ar hstall hlen]
    simp only [hd, hbd, hr, bind_ok, hins]
  -- the spec: the reprogram bit
  set pb : Bool := decide (L.mem s2 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) ≠ 0#u64) with hpbd
  have hprog : σ1.reprogramTimer = decide (L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) ≠ 0#u64) :=
    J1.sr.rest.repr
  have hbit : pb = (σ1.reprogramTimer ||
      (fl4SetTcbTimer (tcbTimerQueueOfA st s1 W) (specPtr t) d.bv bd.bv).2) := by
    have e := hStore.reprogram
    rw [nodeAt_of_ksb w0.1] at e
    rw [hpbd, e, timerReprogram_wordA, hprog]
  have hspec : (.ok [], { σ1 with reprogramTimer := pb }) ∈
      ((invokeFl4Tcb (.setTimer (specPtr t) d.bv bd.bv)).run σ1).1 := by
    rw [hbit]
    exact tcbSetTimer_specA σ1 (specPtr t) d.bv bd.bv (tcbTimerQueueOfA st s1 W)
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, Or.inr (Or.inl rfl)⟩)))))))
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    { σ1 with reprogramTimer := pb } m
  rw [J1.tcbs] at w0
  have w0' : WritesIn st s1 s2 (TDRA st Z s1) := w0.mono fun b hb => by
    rcases hb with (⟨y, hy, K, k1, k2, e⟩ | ⟨c, hc, o, ho, e⟩) | e
    · exact Or.inl (Or.inl ⟨y, hy, K, k1, by omega, e⟩)
    · exact Or.inl (Or.inr ⟨c, hc, o, by omega, e⟩)
    · exact Or.inr e
  have J2 := J1.rec_tdrA blk2 w0' (pb := pb) hpbd sysl symL
  exact ⟨xc, σ1, _, s2, hkc, rfl, hsp, hspec, hdec, Z.Q, Z.R, J2,
    Sched.BodyEndA.ofKeep J hkc
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ x h => ⟨x, h, rfl⟩⟩⟩

end

end

end Fl4ProofsA64.P3
