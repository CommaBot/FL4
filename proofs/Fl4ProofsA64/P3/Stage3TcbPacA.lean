/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB SetPACKeys at the record**.

* **`JStage3A.pacKeys_stepA`**: the twelve PAC words `[t + 1680, t + 1776)` keep the record; the spec state is
  unchanged (it has no PAC fields).
* **`JSyscallA.setPacKeysA`**: `decode_invocation` on a Thread cap with the SetPACKeys label at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [P] `hprobe`, `hsupported`, `hepoch`
(the architecture's PAC probe and epoch call) and `hk : TcbArchKeepsA ar AR` (the epoch call keeps the
hardware-root relation `AR`, quantified over the call);
`hbuf` (the argument words in the IPC buffer are not the words the caller's `Restart` writes); [S] `h1`
(`numNodes = 1`, the remote stall). The decode succeeds; the `Err` returns are not lifted.
New module.
-/
import Fl4ProofsA64.P3.Stage3TcbWordsA
import Fl4ProofsA64.P3.TcbArchKeepsA
import Fl4ProofsA64.P3.TcbInvokePacSelectA
import Fl4ProofsA64.P1.QueueDecTcb2
import Fl4ProofsA64.P1.QueueTcbInv
import Fl4ProofsA64.P3.Stage3TcbBodyA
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

set_option maxHeartbeats 2000000 in
/-- **SetPACKeys at the record** (module docstring). -/
theorem JStage3A.pacKeys_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t flags epoch : U64} (ht : t ∈ Z.T) (keys : Aeneas.Std.Array U64 10#usize) :
    let s' := tcbPacPostA st s t keys flags epoch
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (∀ a' : A, AR a' Z.hw → SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' σ m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s' a' σ m) := by
  intro s'
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have step : ∀ (q : S) (K v : U64), 1680 ≤ K.val → K.val < 1776 → K.val % 8 = 0 →
        BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
        BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr q (wa t K) v) :=
      fun q K v h1 h2 h8 h => (plainW_all (v := v) h htT (by omega) (by omega) h8 (by omega) (by omega)
        (by omega) (by omega)).1
    obtain ⟨p, ep, es⟩ : ∃ p, tcb.write_pac_keys st s t keys = ok p ∧
        tcbPacPostA st s t keys flags epoch =
          L.wr (L.wr p (wa t layout.tcb.PAC_FLAGS) flags) (wa t layout.tcb.PAC_EPOCH) epoch :=
      ⟨_, tcbWritePacKeys_exactA s t keys, rfl⟩
    have hp : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac p := by
      have h := tcb.write_pac_keys_loop.rf (st := st) (s := s) (t := t) (i := 0#u64) (keys := keys)
        (R := fun q => BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q)
        (fun q K v h1 h2 h8 h => step q K v (by omega) h2 h8 h) (BXI.blk J.sys.ent.bxi)
      unfold tcb.write_pac_keys at ep
      rw [ep, WP.spec_ok] at h
      exact h
    show BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (tcbPacPostA st s t keys flags epoch)
    rw [es]
    have f1 : layout.tcb.PAC_FLAGS.val = 1680 := by simp
    have f2 : layout.tcb.PAC_EPOCH.val = 1688 := by simp
    exact step _ _ _ (by omega) (by omega) (by omega) (step _ _ _ (by omega) (by omega) (by omega) hp)
  refine ⟨blk', fun a' har sysl symL userOK j7 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := tcbPacPost_frameA (st := st) s t hta keys flags epoch
  have wr : WritesIn st s s' (fun b => t.val + 1680 ≤ b.val ∧ b.val < t.val + 1776) :=
    ⟨k1, k2, fun b hb hn => k3 b hb (by omega)⟩
  have w : WritesIn st s s' (PlainRegW Z.T) := wr.mono fun b hb => ⟨t, ht, by omega, by omega⟩
  have off : ∀ b : U64, Aligned b → (b.val < t.val + 1680 ∨ t.val + 1776 ≤ b.val) → L.mem s' b = L.mem s b :=
    fun b hb h => wr.mem_eq hb fun c => by omega
  have feE : FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb ?_
    by_contra h
    have inT : t.val ≤ b.val ∧ b.val < t.val + 4096 := by omega
    rcases hf with ⟨e, he, h1⟩ | ⟨r, hr, h1⟩ | ⟨u, hu, h1⟩ | h1
    · have := hP.e.et e he t ht; omega
    · have := hP.e.rt r hr t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      rcases h1 with h1 | h1
      · unfold Endp.TF TOffN at h1
        omega
      · unfold TL at h1
        omega
    · have := hP.e.bt _ h1 t ht; omega
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ := J.ep.frame hP.e feE (Endp.KView.refl σ)
  have feN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb ?_
    by_contra h
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h1⟩
    · have := hP.n.disj q hq t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      have hv : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨ b.val = u.val + 3448 ∨
          b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rw [h1] <;>
          simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
            Notif.prevEp_eq] <;>
          rw [Notif.tfield_val hua] <;> simp
      omega
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ := J.ntfn.frame hP.n feN (Notif.KView.refl σ)
  obtain ⟨y, hy, -⟩ := J.mcp t ht
  have eσ : updKSc σ (specPtr t) (.tcb { y with tcbArch := y.tcbArch }) = σ := by
    have e : Function.update σ.kheap (specPtr t) (some (.tcb { y with tcbArch := y.tcbArch })) = σ.kheap := by
      rw [show some (KernelObject.tcb { y with tcbArch := y.tcbArch }) = σ.kheap (specPtr t) from by rw [hy]]
      exact Function.update_eq_self _ _
    unfold updKSc
    rw [e]
  have R := J.of_plainTcbA (s' := s') ht hy y.tcbArch rfl w blk' sysl symL userOK (eσ.symm ▸ j7) (eσ.symm ▸ ep)
    (eσ.symm ▸ ntfn)
  rw [eσ] at R
  exact { R with j := ⟨{ R.j.1 with ar := har }, R.j.2⟩ }

set_option maxHeartbeats 2000000 in
/-- **TCB SetPACKeys at a syscall entry** (module docstring). -/
theorem JSyscallA.setPacKeysA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t flags epoch : U64} {a' : A} {blk call don : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetPACKeys) (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : U64)
    (hlen : ¬ len < 11#u64)
    (hflags : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hmask : flags &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64)
    (hprobe : flags ≠ 0#u64 → ar.has_pauth a = ok fl4A64Platform.hasPauth)
    (hsupported : flags ≠ 0#u64 → fl4A64Platform.hasPauth = true)
    (hepoch : ar.next_pac_epoch a = ok (epoch, a')) (hk : TcbArchKeepsA ar AR)
    (hbuf : ∀ i : U64, i.val < 11 → ¬ i < msg.N_MSG_REGISTERS → buf ≠ 0#u64 →
      let b := bufWA buf (wa i 1#u64)
      Aligned b ∧ b ≠ stA (L.curW s) ∧ b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)
    (g0 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok k0)
    (g1 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 2#u64 = ok k1)
    (g2 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 3#u64 = ok k2)
    (g3 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 4#u64 = ok k3)
    (g4 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 5#u64 = ok k4)
    (g5 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 6#u64 = ok k5)
    (g6 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 7#u64 = ok k6)
    (g7 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 8#u64 = ok k7)
    (g8 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 9#u64 = ok k8)
    (g9 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 10#u64 = ok k9) :
    ∃ xc σ1 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ f ks, (invokeFl4Tcb (.setPacKeys (specPtr t) f ks)).run σ1 = ({(.ok [], σ1)}, False)) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a') ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a' σ1 m ∧ Sched.BodyEndA σ σ1 m := by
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
  have hq := J.sys.ent.bxi.1.choose_spec.choose_spec
  have hn : NodePlaced st Z.T s (L.cpu s) := J.tcbs ▸ hq.nodes _ hq.cur
  have R := J1.pacKeys_stepA (st := st) (flags := flags) (epoch := epoch) ht
    (Array.make 10#usize [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9])
  obtain ⟨-, K⟩ := R
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), tcbPacPostA st s1 t (Array.make 10#usize [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]) flags epoch,
        a') := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    exact tcbSetPacKeys_exactA (ctx := ⟨len, buf, call, slot, extra⟩) (T := Z.T) k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
      hstall hlen hflags hmask hprobe hsupported hepoch hr J.sr.curT (J.sr.core.tcbs _ J.sr.curT) hn hbuf
      g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ1 m
  have har : AR a' Z.hw := by
    have h := hk.next_pac_epoch a Z.hw J.toJStage3A.j.1.ar
    rw [hepoch, WP.spec_ok] at h
    exact h
  have J2 := K a' har sysl symL userOK j7
  exact ⟨xc, σ1, _, hkc, rfl, hsp, fun f ks => tcbSetPacKeys_specPostA σ1 _ f ks, hdec, Z.Q, Z.R, J2,
    Sched.BodyEndA.ofKeep J hkc (Sched.BodyKeepA.refl _)⟩

end

end

end Fl4ProofsA64.P3
