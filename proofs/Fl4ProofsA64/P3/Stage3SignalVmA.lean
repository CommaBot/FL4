/-
P3 (aarch64, A64-P3 Stage 3, S4 VCPU): **`send_signal` on an idle notification whose bound TCB is in
`TS_RUNNING_VM` (`.ext .runningVM`), at the record**, completing the non-receiving arms of `notification.send_signal`.

On AArch64 (`crates/fl4-core/src/arch/aarch64/vcpu.rs`), `vcpu.signal_completes` always returns `ok false`
(pending notifications are checked by `vcpu.check` on VM-entry/return rather than completing the VCPU run
directly from `send_signal`). Therefore `notification.send_signal` sets the notification active with `badge`
and calls `notification.kick_guest` = `smp.remote_tcb_stall`, which under single-core (`[S] numNodes = 1`,
`[P] hCs`) stalls nothing and leaves memory/arch unchanged after `set_active`.

* **`send_signal_vmA`**: `notification.send_signal` on an idle notification bound to a `.ext .runningVM` TCB,
  given the `smp.remote_tcb_stall` no-op hypothesis.
* **`JStage3A.stall_after_ntfnWrA`**: under `[S] numNodes = 1` + `[P] hCs`, `smp.remote_tcb_stall` on any
  `t ∈ Z.T` stalls nothing after a write inside `NObjW p` (`p ∈ N`).
* **`JSyscallA.signalRunningVmA`**: `decode_invocation` on a Notification send cap at a syscall entry for the
  `TS_RUNNING_VM` bound-TCB arm (`JSyscallA → JStage3A`).
* **`JSyscallA.signalNonRecvA`**: unified wrapper combining `JSyscallA.signalQuietA` and
  `JSyscallA.signalRunningVmA` for all non-receiving idle and active notifications.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hc`, `hmb`, `hmax`, `htu`, `hCs`;
[S] `h1 : fl4A64Platform.numNodes = 1`.
New module.
-/
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.DelScStallA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {N T : Set U64}

/-- **`send_signal` on an idle notification bound to a `TS_RUNNING_VM` TCB** (module docstring). -/
theorem send_signal_vmA (hP : NPlaced T N) (s : S) (a : A) (σ : State Unit)
    (hR : NtfnStateRel N T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn)
    {t : ObjRef} (hbt0 : x.ntfnBoundTcb = some t)
    {tcb : Tcb} (hkt : σ.kheap t = some (.tcb tcb))
    (hvm : tcb.tcbState = .ext .runningVM)
    (badge : U64)
    (hstall : ∀ s1, WritesIn st s s1 (NObjW n) →
      smp.remote_tcb_stall st ar s1 a (L.mem s (nBoundA n)) = ok (s1, a)) :
    notification.send_signal st ar s a n badge ⦃ r =>
      r.2 = a ∧
        sendSignal (Z := Unit) (specPtr n) badge.bv σ =
          ({((), updK σ (specPtr n) (.notification (quietNtfnA x badge.bv)))}, False) ∧
        NtfnStateRel N T (L.mem r.1) (updK σ (specPtr n) (.notification (quietNtfnA x badge.bv))) ∧
        WritesIn st s r.1 (NObjW n) ⦄ := by
  have hx := hR.at_ntfn hn hk
  have hna := hP.ntfn n hn
  have eAl : Aligned (epTSA n) ∧ NObjW n (epTSA n) := by
    rw [epTSA_eq]
    refine ⟨nfield_aligned hna (by simp) (by simp), ?_⟩
    unfold NObjW
    rw [nfield_val hna (by simp)]; simp
  have bAl : Aligned (nBadgeA n) ∧ NObjW n (nBadgeA n) := by
    rw [nBadgeA_eq]
    refine ⟨nfield_aligned hna (by simp) (by simp), ?_⟩
    unfold NObjW
    rw [nfield_val hna (by simp)]; simp
  have w1 : ∀ (s : S) (v : U64), WritesIn st s (L.wr s (nBadgeA n) v) (NObjW n) := fun s v =>
    (writesIn_wr bAl.1).mono fun _ h => h ▸ bAl.2
  have w2 : ∀ (s : S) (v : U64), WritesIn st s (L.wr s (epTSA n) v) (NObjW n) := fun s v =>
    (writesIn_wr eAl.1).mono fun _ h => h ▸ eAl.2
  have w12 : ∀ (v v' : U64), WritesIn st s (L.wr (L.wr s (epTSA n) v) (nBadgeA n) v') (NObjW n) := fun v v' =>
    ((w2 s v).trans (w1 _ v')).mono fun _ h => by rcases h with h | h <;> exact h
  obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hbt0)
  have hbT := hx.bound_mem hb0
  have hy := hR.at_tcb hbT (hbt ▸ hkt)
  have hst_vm : L.mem s (stA (L.mem s (nBoundA n))) = sched.TS_RUNNING_VM := by
    have h3 := hy.st
    rw [hvm] at h3
    apply UScalar.eq_of_val_eq
    simpa [tsCode, sched.TS_RUNNING_VM] using h3
  have hns : sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_RECV := by
    simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_RECV]
  have hrb : receiveBlocked tcb.tcbState = false := by rw [hvm]; rfl
  unfold notification.send_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  have : v = obj.NTFN_IDLE := by rw [hv]; exact stOf_idle hx.obj hidle
  simp only [this, ↓reduceIte]
  step with obj.Ntfn.bound_tcb.val as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  simp only [eb, ei, show ntfnBtA n = nBoundA n from rfl, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.state.spec as ⟨i1, ei1⟩
  simp only [ei1, hst_vm, hns, eq_self, ↓reduceIte]
  simp only [vcpu.signal_completes, bind_ok, Bool.false_eq_true, ↓reduceIte]
  step
  subst s1_post
  set s1 := L.wr (L.wr s (epTSA n)
    ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) (nBadgeA n) badge with hs1
  have hw12 : WritesIn st s s1 (NObjW n) := w12 _ _
  obtain ⟨hR', -⟩ := set_active_rel hP hR hn hk hidle badge
  have hst' : L.mem s1 (stA (L.mem s (nBoundA n))) = sched.TS_RUNNING_VM := by
    have h1 := nwr_wr (L := L) hP (K := 8#u64) hn (by simp) (by simp) s
      ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))
    rw [← epTSA_eq] at h1
    have h2 := nwr_wr (L := L) hP (K := 16#u64) hn (by simp) (by simp)
      (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) badge
    rw [← nBadgeA_eq] at h2
    exact (((h1.trans h2).tcb _ hbT).1.st).trans hst_vm
  step with obj.Tcb.state.spec as ⟨vm_state, hvs⟩
  simp only [hvs, hst', eq_self, ↓reduceIte, notification.kick_guest, hstall s1 hw12, WP.spec_ok]
  exact ⟨trivial, sendSignal_activate hk hidle (Or.inr ⟨t, tcb, hbt0, hkt, hrb⟩) badge.bv, hR', hw12⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s s1 : S} {a : A} {σ : State Unit} {m : McState}

/-- **Single-core `remote_tcb_stall` after a write inside a notification object** (module docstring). -/
theorem JStage3A.stall_after_ntfnWrA
    {J5 : JSlotA S} {R7 : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R7) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    {p : U64} (hp : p ∈ N) {t : U64} (ht : t ∈ Z.T)
    (w : WritesIn st s s1 (NObjW p)) :
    smp.remote_tcb_stall st ar s1 a t = ok (s1, a) := by
  have hcpu : L.cpu s1 = L.cpu s := w.2.1
  have hon : ∀ u ∈ Z.T, L.mem s (affA u) = L.cpu s := fun u hu => by
    have x := hCs _ (J.sr.core.aff u hu)
    have y := hCs _ J.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have htcb : ∀ u ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 →
      L.mem s1 (wa u O) = L.mem s (wa u O) := fun u hu O hO h8 => by
    have hua := J.sr.core.tcbs u hu
    have hfit := hua.fits
    have hv : (wa u O).val = u.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hd := J.iplaced.n.disj p hp u hu
    exact w.mem_eq (field_aligned hua hO h8) fun h => by unfold NObjW at h; omega
  have haff : ∀ u ∈ Z.T, L.mem s1 (affA u) = L.cpu s1 := fun u hu => by
    rw [hcpu, show affA u = wa u 3520#u64 from rfl,
      htcb u hu 3520#u64 (by decide) (by decide)]
    exact hon u hu
  obtain ⟨_, _, _, _, hcol, -⟩ := J.j7
  have hvcpu : ∀ v ∈ Z.V, L.mem s1 (wa v 24#u64) = L.mem s (wa v 24#u64) := fun v hv => by
    have hvH : H v = some (.other 12) := hcol.vh v hv
    have hpH : H p = some .ntfn := J.utIpc.ntfn p hp
    have hne : v ≠ p := fun e => by rw [e, hpH] at hvH; cases hvH
    have hd := J.sys.ent.heap.disj v (.other 12) p .ntfn hvH hpH hne
    have hvf := J.sys.ent.heap.fits v (.other 12) hvH
    have hva := J.sys.ent.heap.align v (.other 12) hvH
    simp only [show (HKind.other 12).bits = 12 from rfl, show HKind.ntfn.bits = 6 from rfl,
      Nat.reducePow] at hd hvf hva
    have h24 : (24#u64 : U64).val = 24 := rfl
    have hval : (wa v 24#u64).val = v.val + 24 := by
      rw [wa_valm, h24]; exact Nat.mod_eq_of_lt (by omega)
    have hal : Aligned (wa v 24#u64) := by
      unfold Aligned; rw [hval]; omega
    exact w.mem_eq hal fun h => by
      unfold NObjW at h
      omega
  refine stall_localA a (J.sr.core.tcbs t ht) (haff t ht) fun v ev hv => ?_
  rw [htcb t ht 3664#u64 (by decide) (by decide)] at ev
  have hvV : v ∈ Z.V := by
    rw [← ev]
    exact (J.vcRun.tcb t ht).resolve_left (ev.symm ▸ hv)
  rw [hvcpu v hvV]
  rcases J.vcRun.vcpu v hvV with h0 | hcT
  · exact Or.inl h0
  · exact Or.inr (haff _ hcT)

set_option maxHeartbeats 2000000 in
/-- **Notification send, bound TCB in `TS_RUNNING_VM`, at a syscall entry** (module docstring). -/
theorem JSyscallA.signalRunningVmA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn)
    {t : ObjRef} (hbt0 : x.ntfnBoundTcb = some t)
    {tcb : Tcb} (hkt : σ.kheap t = some (.tcb tcb))
    (hvm : tcb.tcbState = .ext .runningVM) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendSignal (Z := Unit) (specPtr p) badge.bv σ1 = ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      (Sched.BodyOKA σ2 m ∧ σ2.curThread = σ.curThread) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  have hx0 := J.toJStage3A.ntfn.at_ntfn hp hk
  obtain ⟨hb0, hbt⟩ := optRef_some (hx0.bound ▸ hbt0)
  have hbT : L.mem s (nBoundA p) ∈ Z.T := hx0.bound_mem hb0
  have hnet : t ≠ σ.curThread := by
    intro e
    have hy0 := J.toJStage3A.ntfn.at_tcb hbT (hbt ▸ hkt)
    have hst_t : L.mem s (stA (L.mem s (nBoundA p))) = sched.TS_RUNNING_VM := by
      have h3 := hy0.st
      rw [hvm] at h3
      apply UScalar.eq_of_val_eq
      simpa [tsCode, sched.TS_RUNNING_VM] using h3
    have hcur_eq : σ.curThread = specPtr (L.curW s) := J.toJStage3A.j.1.sch.curThread
    have hptr_eq : L.mem s (nBoundA p) = L.curW s :=
      specPtr_inj (by rw [hbt, e, hcur_eq])
    rw [hptr_eq] at hst_t
    exact hnvm hst_t
  have hkt1 : σ1.kheap t = some (.tcb tcb) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne hnet]; exact hkt
  have hx1 := J1.ntfn.at_ntfn hp hk1
  obtain ⟨hb0', -⟩ := optRef_some (hx1.bound ▸ hbt0)
  have hbT1 : L.mem s1 (nBoundA p) ∈ Z.T := hx1.bound_mem hb0'
  have hnw : ∀ q, x.ntfnObj ≠ .waitingNtfn q := fun q e => by rw [hidle] at e; cases e
  have body := send_signal_vmA (st := st) (ar := ar) J1.iplaced.n s1 a σ1 J1.ntfn hp hk1 hidle hbt0 hkt1 hvm badge
    (fun s' hw => J1.stall_after_ntfnWrA hCs h1 hp hbT1 hw)
  obtain ⟨⟨s2, a2⟩, eb, ha2, hspec, R2, w⟩ := exists_of_specA body
  simp only at ha2 eb R2 w
  subst ha2
  have hdec : syscall.decode_invocation st ar s a2 lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (.Ok (), s2, a2) := by
    rw [hcap, decodeNotification_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, hst]
    rw [show notification.send_signal st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a2 p badge = ok (s2, a2)
      from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updK σ1 (specPtr p) (.notification (quietNtfnA x badge.bv))) m
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := F
  have pH : H p = some .ntfn := J1.utIpc.ntfn p hp
  have pNt : p ∈ H.ntfns := pH
  have rv1 : RunVcpuInv st H.tcbs s1 := J1.tcbs ▸ J1.runVcpu
  have blk := Fl4ProofsA64.P1.notification.send_signal.tinv0 (ar := ar) hA s1 a2 p badge (BXI.blk J1.sys.ent.bxi) pNt
    pH rv1
  have rvi := Fl4ProofsA64.P1.notification.send_signal.rvi (ar := ar) hA s1 a2 p badge (BXI.blk J1.sys.ent.bxi) pNt
    pH rv1
  rw [eb] at blk rvi
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
    simpa using (WP.spec_ok _).1 blk
  have rvi' : RunVcpuInv st H.tcbs s2 := by simpa using (WP.spec_ok _).1 rvi
  have bx := BlkOK.bxi blk'
  have rv2 : RunVcpuInv st Z.T s2 := J1.tcbs ▸ rvi'
  obtain ⟨Q, Rl, J2⟩ := J1.of_ntfnQuietA hc hmb hmax htu hp hk1 hnw badge.bv w R2 bx rv2 sysl symL userOK j7
  refine ⟨xc, σ1, _, s2, hkc, rfl, hsp, hspec, hdec, ?_, Q, Rl, J2⟩
  exact ⟨Sched.BodyOKA.ofKeep J hkc (Sched.BodyKeepA.ofOther _ (specPtr p) (fun _ _ e => by cases e) (fun _ e => by cases e)), rfl⟩

/-- **Notification send, all non-receiving arms (idle + active, including `TS_RUNNING_VM`), at a syscall entry.** -/
theorem JSyscallA.signalNonRecvA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hnonrecv : (x.ntfnObj = .idleNtfn ∧ ∀ t, x.ntfnBoundTcb = some t →
        ∃ y, σ.kheap t = some (.tcb y) ∧ receiveBlocked y.tcbState = false) ∨
      ∃ b0, x.ntfnObj = .activeNtfn b0) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendSignal (Z := Unit) (specPtr p) badge.bv σ1 = ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  rcases hnonrecv with ⟨hidle, hb⟩ | hact
  · cases hbt0 : x.ntfnBoundTcb with
    | none =>
      obtain ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', -, h6'⟩ :=
        J.signalQuietA hA hM hPl hfm hc hmb hmax htu (lbl := lbl) (len := len) (buf := buf) (blk := blk)
          (call := call) (don := don) (fp := fp) hslot hcov hcap hext hSC hp hk
          (Or.inl ⟨hidle, fun t ht => by rw [hbt0] at ht; cases ht⟩)
      exact ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', h6'⟩
    | some t =>
      obtain ⟨y, hy, hrb⟩ := hb t hbt0
      by_cases hvm : y.tcbState = .ext .runningVM
      · obtain ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', -, h6'⟩ :=
          J.signalRunningVmA hA hM hPl hfm hc hmb hmax htu hCs h1 hslot hcov hcap hext hSC hp hk
            hidle hbt0 hy hvm
        exact ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', h6'⟩
      · obtain ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', -, h6'⟩ :=
          J.signalQuietA hA hM hPl hfm hc hmb hmax htu (lbl := lbl) (len := len) (buf := buf) (blk := blk)
            (call := call) (don := don) (fp := fp) hslot hcov hcap hext hSC hp hk
            (Or.inl ⟨hidle, fun t' ht' => by
              rw [hbt0] at ht'; cases ht'; exact ⟨y, hy, hrb, hvm⟩⟩)
        exact ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', h6'⟩
  · obtain ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', -, h6'⟩ :=
      J.signalQuietA hA hM hPl hfm hc hmb hmax htu (lbl := lbl) (len := len) (buf := buf) (blk := blk)
        (call := call) (don := don) (fp := fp) hslot hcov hcap hext hSC hp hk (Or.inr hact)
    exact ⟨xc, σ1, σ2, s2, h1', h2', h3', h4', h5', h6'⟩

end

end

end Fl4ProofsA64.P3
