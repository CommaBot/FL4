import Fl4ProofsA64.P1.S1aActFaultX
import Fl4ProofsA64.P1.S1aActSendCur
import Fl4ProofsA64.P1.S1aActIpcR2
import Fl4ProofsA64.P1.S1aEntryRpWVD

/-!
P1 (aarch64, Wave 31 slot 1): **the timeout-fault tail** (`handle_timeout` on a thread `i` that can block and is not in
`TS_RUNNING_VM`), from the walk bundle `RpW s0 s` with the chain `DelIn` at `s0`; a chain state itself is the case `s0 = s`.

* **`faults.handle_timeout.viaSend`**: it is a `send_ipc` from the state after `set_fault`, or no step.
* **`.schedRvXWC`**: with `i` the current thread at the resume action, `SchedAct`, [J] `RunVcpuInv` and the current thread
  are kept (`.schedRvXW` without the last).
* **`.schedRvXWG`**: with that or `CurNeW i` (`i` not current), `SchedAct`, `RunVcpuInv`, the walk post `RpPI` and `CurNeW i`.

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt Ac : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 8000000 in
/-- **`send_ipc` without donation keeps `SchedAct` and the sender's non-currency, from start-state facts**
(`schedActG2C`; the transfer as in `schedActX`, `reply_push` by `.schedActN` as in `send_ipc.schedActN`). -/
theorem endpoint.send_ipc.curNeX (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (s : S) (a : A) (do_call : Bool)
    (badge : U64) (can_grant can_grant_reply : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hU : UserOK st H.tcbs Cs H.omega H ∅ s) (hc : CanBlock st H.tcbs Ac s t) (hH : H e = some .ep)
    (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    endpoint.send_ipc st ar s a true do_call badge can_grant can_grant_reply false t e
      ⦃ s' _ => SchedAct st s' ∧ (CurNeW st t s → CurNeW st t s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have ht := hc.mem
  have hcurN : L.epState s e = 2#u64 → L.actionW s = 0#u64 → L.curW s ≠ (L.epQ s e).head := fun e0 h0 hcc => by
    obtain ⟨-, -, -, hds⟩ := ep_head q hH (Or.inr rfl) e0
    exact hs.curNe hB (Or.inr (Or.inl (hds rfl))) h0 hcc
  refine WP.spec_mono (Fl4ProofsA64.P1.endpoint.send_ipc.schedActG2C hA s a true do_call badge can_grant can_grant_reply
    false t e Q R q hB hX hS hSg hU hc (fun x => by cases x) hH hRV hs hcurN (fun x => by cases x)
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1 => by
      obtain ⟨B1, Y1, -, P1, -⟩ := spec_of_eq (endpoint.ep_dequeue.sysL P h hSA B Y hH e0 hp) eq1
      refine WP.spec_mono (ipc.do_ipc_transfer.xferCallX hA a P1 hSA hTS B1 Y1 ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩ hc.mem
        (ep_head q hH (Or.inr rfl) e0).1 h1) fun s2 x => ⟨x, ?_⟩
      obtain ⟨-, -, -, -, -, ea, ec, ei, f, -⟩ := x
      have hc1 : L.curW s1 ∈ H.tcbs := h1.curT
      refine hP1.step (hP1.1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei
      · rw [stA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (by simp)
      · rw [inqA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (by simp))
    ?_) fun _ hh => ⟨hh.1, fun hn => hh.2 rfl hn⟩
  intro s3 cd i r hP3 hi hdT' hdt' hdi he hp
  obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
  obtain ⟨hdX, hiR, hiz⟩ := hpu3 hi
  have hi0 : i ≠ 0#u64 := by simpa using hi
  have hnb3 : ¬ Blocked (L.mem s3 (stA t)) := by rw [st3]; exact hc.nb
  have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
  have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
  have hidle3 : L.idleW s3 ≠ t := by rw [ei3]; exact hc.ni
  have hnrp3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [st3]; exact hc.nrp
  have hcold3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨hnrp3, fun e' => hnb3 (Or.inr (Or.inl e'))⟩
  obtain ⟨dq, dr, da⟩ := blocked_out h3 hdT' hnr3
  have htA3 : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac := fun h0 => by
    rw [sc3] at h0 ⊢; exact hc.ac h0
  have key := spec_of_eq (ipc.reply_push.schedActN hA s3 a t (L.epQ s e).head i cd Q R h3
    (fun y hy => absurd (hXc3 y hy ▸ hy) hdX) (Or.inr hnb3) hB3 hX3 hS3 hSg3 ht htq3 htr3 na3 hidle3 hcold3 hiR hi0 hiz hdT'
    hdt' dq dr da (by rw [ei3]; exact hdi) htA3 rv3 hp.1) he
  exact hp.step key.1 key.2.2.2 key.2.1 key.2.2.1

set_option maxHeartbeats 8000000 in
/-- **`handle_timeout` is a `send_ipc` from the state after `set_fault`, or no step** (module docstring). -/
theorem faults.handle_timeout.viaSend {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s)
    {Post : S → Prop} (h0P : Post s)
    (hsend : ∀ (s1 : S) (b p : U64) (g gr : Bool), SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot →
      SysL st H Cs OS ia ie s1 → SymL st H Cs s1 → (∀ k, H p = some k → ∃ z ∈ OS, NamesA (capA st s1 z) p k) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 → UserOK st H.tcbs Cs H.omega H ∅ s1 →
      CanBlock st H.tcbs Ac s1 i → RunVcpuInv st H.tcbs s1 → H p = some .ep →
      L.mem s1 (stA i) = L.mem s (stA i) → SchedAct st s1 → L.actionW s1 = L.actionW s → L.curW s1 = L.curW s →
      L.idleW s1 = L.idleW s → endpoint.send_ipc st ar s1 a true false b g gr false i p ⦃ s' _ => Post s' ⦄) :
    faults.handle_timeout st ar s a i f ⦃ s' _ => Post s' ⦄ := by
  have R := RV
  have hSA := I.del.sca
  have hTS := I.ts
  have ht := hc.mem
  have q0 := R.blk.1.choose_spec.choose_spec
  have hT := q0.tcbs
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hx : slotIdx i layout.tcb.SLOT_TIMEOUT_HANDLER ∈ OS :=
    hTS i ht _ (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])
  have hsl : obj.Tcb.slot i layout.tcb.SLOT_TIMEOUT_HANDLER = ok (slotIdx i layout.tcb.SLOT_TIMEOUT_HANDLER) := by
    simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
  have hty := (P.ty _ hx).capTy
  unfold faults.handle_timeout
  rw [hsl, bind_ok, capA_eq, bind_ok]
  unfold faults.send_fault_ipc
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => Post r.2.1) ?_ ?_
  swap
  · rintro ⟨x, s2, a2⟩ h2
    exact (WP.spec_ok _).2 h2
  split
  all_goals first | exact (WP.spec_ok _).2 h0P | skip
  rename_i p b x y g gr hcx
  have hpH : H p = some .ep := by
    have := hty.1.1.1 p b x y g gr
    rw [hcx] at this; exact this rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (WP.spec_and
    (faults.set_fault.blk (U := ∅) s i f R.blk ht (fun b hb => absurd hb (Set.notMem_empty b)) hc)
    (faults.set_fault.rv s i f hT ht)) (faults.set_fault.fw s i f hT ht))
    (faults.set_fault.schedAct s i f hT ht q0.curT (q0.nodes _ q0.cur) hs))) ?_
  rintro s1 ⟨-, ⟨⟨⟨b1, hU1, hc1⟩, rv1⟩, w1⟩, hs1, ea1, ec1, ei1⟩
  have h0 := R.sys.ly.h0
  have d0 := DMD.ofFld 0#u64 R.blk h0 R.sym R.sys.vr w1
  obtain ⟨R1, k1⟩ := R.dmdK (p := 0#u64) Pz.heap Pz.os hSA Pz.core0 I.del.vr hks
    (fun k hk => by rw [h0] at hk; cases hk) d0 b1
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot :=
    SysPlace.ofXfer Pz R1.sys.sys.stz.1.1.mdbS R1.xs R1.ksb
  have hp : ∀ k, H p = some k → ∃ z ∈ OS, NamesA (capA st s1 z) p k := fun k hk => by
    rw [hpH] at hk; cases hk
    exact ⟨_, hx, by rw [k1.capA hx, hcx]; exact names_ep⟩
  have hRV1 : RunVcpuInv st H.tcbs s1 := hRV.rvSt rv1
  refine WP.spec_bind (hsend s1 b p g gr P1 R1.sys R1.sym hp b1 hU1 hc1 hRV1 hpH (rv1 i ht).1 hs1 ea1 ec1 ei1) ?_
  rintro ⟨s2, a1⟩ h2
  simp only [WP.uncurry'_pair] at h2
  exact (WP.spec_ok _).2 h2

/-- **`handle_timeout` keeps `SchedAct`, `RunVcpuInv` and the current thread** (module docstring). -/
theorem faults.handle_timeout.schedRvXWC (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = i) :
    faults.handle_timeout st ar s a i f ⦃ s' _ =>
      SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ⦄ := by
  refine faults.handle_timeout.viaSend a i f Pz RV I hks hc hRV hs ⟨hs, hRV, rfl⟩
    fun s1 b p g gr P1 B1 Y1 hp b1 hU1 hc1 hRV1 hpH est hs1 ea ec _ => ?_
  have hcur1 : L.actionW s1 = 0#u64 → L.curW s1 = i := fun h0 => by rw [ec]; exact hcur (by rw [← ea]; exact h0)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (endpoint.send_ipc.schedActX hA s1 a true false b g gr false i p P1 I.del.sca
    I.ts B1 Y1 hp b1 hU1 hc1 (fun e => by cases e) hpH hRV1 hs1 hcur1)
    (endpoint.send_ipc.rvX hA s1 a true false b g gr false i p P1 I.del.sca I.ts B1 Y1 hp b1 hU1 hc1
      (fun e => by cases e) hpH hRV1 (by rw [est]; exact hvm)))
    (endpoint.send_ipc.curX hA s1 a true false b g gr i p P1 I.del.sca I.ts B1 Y1 hp b1 hU1 hc1 hpH hRV1 hs1 hcur1))
    fun r h => ?_
  obtain ⟨s2, a2⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2.trans ec⟩

/-- `schedRvXWC` without the current thread. -/
theorem faults.handle_timeout.schedRvXW (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = i) :
    faults.handle_timeout st ar s a i f ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  WP.spec_mono (faults.handle_timeout.schedRvXWC hA a i f Pz RV I hks hc hRV hvm hs hcur) fun _ h => ⟨h.1, h.2.1⟩

/-- **`handle_timeout` for a current or a non-current `i`, with the walk post** (module docstring). `hrun` is
`handle_timeout.rpwv`'s. -/
theorem faults.handle_timeout.schedRvXWG (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpWI st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : (L.actionW s = 0#u64 → L.curW s = i) ∨ CurNeW st i s) :
    faults.handle_timeout st ar s a i f ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ∧
      RpPI st H Cs OS Vc ia ie Ac s0 s' ∧ (CurNeW st i s → CurNeW st i s') ⦄ := by
  have V : faults.handle_timeout st ar s a i f ⦃ s' _ =>
      SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ∧ (CurNeW st i s → CurNeW st i s') ⦄ := by
    refine faults.handle_timeout.viaSend a i f Pz RV.1.1 I hks hc hRV hs ⟨hs, hRV, id⟩
      fun s1 b p g gr P1 B1 Y1 hp b1 hU1 hc1 hRV1 hpH est hs1 ea ec ei => ?_
    have rv := endpoint.send_ipc.rvX hA s1 a true false b g gr false i p P1 I.del.sca I.ts B1 Y1 hp b1 hU1 hc1
      (fun e => by cases e) hpH hRV1 (by rw [est]; exact hvm)
    have e1 : CurNeW st i s1 ↔ CurNeW st i s := by unfold CurNeW; rw [ea, ec, ei]
    by_cases hN : CurNeW st i s
    · refine WP.spec_mono (WP.spec_and (endpoint.send_ipc.curNeX hA s1 a false b g gr i p P1 I.del.sca I.ts B1 Y1 hp b1
        hU1 hc1 hpH hRV1 hs1) rv) fun r h => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      have n2 := h.1.2 (e1.2 hN)
      exact ⟨h.1.1, h.2, fun _ => n2⟩
    · have hcur1 : L.actionW s1 = 0#u64 → L.curW s1 = i := fun h0 => by
        rw [ec]; exact hcur.resolve_right hN (by rw [← ea]; exact h0)
      refine WP.spec_mono (WP.spec_and (endpoint.send_ipc.schedActX hA s1 a true false b g gr false i p P1 I.del.sca
        I.ts B1 Y1 hp b1 hU1 hc1 (fun e => by cases e) hpH hRV1 hs1 hcur1) rv) fun r h => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2, fun n => absurd n hN⟩
  refine WP.spec_mono (WP.spec_and V (faults.handle_timeout.rpwv hA a i f Pz RV.1 I hks RV.2 hc hrun hRV)) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩

end Fl4ProofsA64.P1.W7.R.ST
