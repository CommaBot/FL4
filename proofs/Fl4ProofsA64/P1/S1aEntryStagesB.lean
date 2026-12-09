/-
P1 (aarch64, A64-P1 entry composition, E3): **the time stages and the interrupt over the chain with the deletion inputs**.

* **`DelIn.ofKeepV`**: `DelIn.ofSW`'s construction from a keep post `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep` and a `VKeep` (the stages whose
  lemmas end in the keep tuple, not in a walk bundle).
* **`sched.update_timestamp.chainD`** (`VKeep` by `VKeep.ofDfW` over the `{40}` footprint of `keepS`), **`sched.commit_time.chainD`** (a `DMD 0` step:
  `SW.dmd0`), **`interrupt.handle_interrupt.chainD`** (`handle_interrupt.sw` already ends in `SW`).
Named premises: [P] `P0.ArchTotal`; per-state facts as the stage theorems (`SysPlace`, `RunVcpuInv` for the interrupt). No new [J]/[W]/`Ty`.
`handle_recv`, `handle_fault`, `complete_run`, `handle_vgic_maintenance` and `handle_vppi_event` are proved below as terminal `.chain` theorems (a chain
without `DelIn`).
**Not here** (see the report): their `.chainD` (a chain with `DelIn` / `VKeep`) and `end_timeslice`'s timeout path: they end in `RpPost`/`S1aStepR2K`
closers, which export no `VKeep`; a chain with `DelIn` across them needs their proofs re-stated with the chain closer.
-/
import Fl4ProofsA64.P1.S1aEntryStagesA
import Fl4ProofsA64.P1.S1aCIrq

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

/-- **`DelIn` after a keep step with `VKeep`** (module docstring). -/
theorem DelIn.ofKeepV {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (d : ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s ∧ ArmVsK st H OS Vc s0 s ∧ OSKeep st OS s0 s)
    (vk : VKeep st H.tcbs Vc s0 s) : DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := d.2.2.1.1
  have vs : VsKeep st (L.ksb s0) Pt s0 s := d.2.2.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keep vk
      ty := I.tyk s0 s I.ty vs
      irq := ?_
      vcc := d.1.2.2.2.1 I.vcc
      fu := I.fu.keepO d.2.2.2 }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk
  · rw [hk]; exact I.irq.oka I.del.irq (OKA.of_osk d.2.2.2)

set_option maxHeartbeats 8000000 in
/-- **`update_timestamp` maps a chain state with `DelIn` to one.** -/
theorem sched.update_timestamp.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    sched.update_timestamp st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have C := D.ch
  obtain ⟨Q, R, q⟩ := id C.blk.1
  have e40 : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
  refine WP.spec_mono (WP.spec_and
    (sched.update_timestamp.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.hc0 C.del.vr C.del.wu)
    (sched.update_timestamp.w hA s a (q.nodes _ q.cur))) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨d, blk'⟩, w⟩ := hh
  have Dw : ∀ b, PPW st s b → DfW st H.tcbs Cs H.frame H.scBits {40} s b := by
    rintro b (rfl | rfl | rfl)
    · exact Or.inr ⟨layout.ks.WORK_UNITS, by rw [e40]; rfl, by rw [e40]; omega, by rw [e40], rfl⟩
    · unfold LawfulStore.nodeA
      exact Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME],
        by simp [layout.node.CUR_TIME], rfl⟩))
    · unfold LawfulStore.nodeA
      exact Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED],
        by simp [layout.node.CONSUMED], rfl⟩))
  have vk : VKeep st H.tcbs Vc s s' :=
    VKeep.ofDfW C.blk C.del.os C.del.vc C.del.sca D.I.vty C.sys.ly.kslo (w.mono Dw)
  obtain ⟨Ub', hs, c⟩ := C.ofKeep d blk'
  exact ⟨Ub', hs, ⟨c, D.I.ofKeepV d vk⟩⟩

set_option maxHeartbeats 8000000 in
/-- **`commit_time` maps a chain state with `DelIn` to one** (a `DMD 0` step, as `commit_time.keepS`). -/
theorem sched.commit_time.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    sched.commit_time st ar s a ⦃ s' => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have C := D.ch
  have h := C.blk
  have h0 := C.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hO' := hX.1
  have hc : L.cscW s ∈ H.scs := hX.2.2.cur
  have hN' := q.nodes _ q.cur
  obtain ⟨hP, hz⟩ := hO'.sc _ hc
  have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have aC : Aligned (L.nodeA s layout.node.CONSUMED) := nodeAt_aligned hN' (by rw [cnv]; omega) (by rw [cnv])
  have oC : Outside (L.nodeA s layout.node.CONSUMED) (L.cscW s) (H.scBits (L.cscW s)) :=
    node_out_place (fun b hb hin => hO'.scW _ hc b hb hin) q.omega q.cur hN' (by rw [cnv]; omega) (by rw [cnv])
  refine WP.spec_mono (WP.spec_and (sched.commit_time.fr hA a (hS.all _ hc).1 rfl aC oC)
    (sched.commit_time.blk hA a h)) fun s' ⟨hw, hb⟩ => ?_
  have d : DMD st H Cs 0#u64 s s' := DMD.ofNSc h h0 C.sym C.sys.vr (hw.1.mono fun b hb => by
    rcases hb with (hr | e) | e
    · have hv80 := hr.1
      exact NScW.ofSC hc hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
    · rw [e]
      exact NScW.ofSCo hc hP hz (by simp [layout.sc.CONSUMED])
        ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
          by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
    · exact Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by rw [cnv]; omega, by rw [cnv], by rw [cnv]; omega,
        fun _ => by rw [cnv]; omega, e⟩)
  exact D.ofSW (SW.dmd0 D.I C.hc0 C.hks (SW.start C.sys C.sym C.blk) d hb.1)

/-- **`handle_interrupt` maps a chain state with `DelIn` to one** (`handle_interrupt.sw` ends in `SW`). -/
theorem interrupt.handle_interrupt.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hRV : RunVcpuInv st H.tcbs s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (interrupt.handle_interrupt.sw hA a irq D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hks Pz hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSW W

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

/-! ## Terminal chains for the event handlers (no `VKeep`, hence no `DelIn` at the end) -/

/-- **`handle_fault` maps a chain state with `DelIn` to a chain state** (`handle_fault.rpw`, `S1aChain.ofRpPost`). -/
theorem faults.handle_fault.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (i : U64) (f : error.Fault)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s) :
    faults.handle_fault st ar s a i f ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
  WP.spec_mono (faults.handle_fault.rpw hA a i f Pz (RpW.start D.ch.sys D.ch.sym D.ch.blk) D.I.del.sca D.I.ts D.ch.hks
    D.I.del.vr hc hrun hRV) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact ⟨Ac, D.ch.ofRpPost P⟩

set_option maxHeartbeats 16000000 in
/-- **`handle_recv` maps a chain state with `DelIn` to a chain state** (`handle_recv.s1a`'s proof, closed by `S1aChain.ofRpPost`). -/
theorem syscall.handle_recv.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (blk rep : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (h3 : ∀ n ∈ H.ntfns, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have hc0 := Pz.core0
  have W : SW st H Cs OS Vc ia ie Ac s s := SW.start B Y h
  have ht := hc.mem
  have hcO : L.curW s ∈ OS := by have := I.ts _ ht 0#u64 (by simp); rwa [slotIdx0] at this
  have fin : ∀ {r : S × A}, RpW st H Cs OS Vc ia ie Ac s r.1 → ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' r.1 :=
    fun P => ⟨Ac, Dc.ofRpPost P.post⟩
  have CF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ =>
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := fun cptr lf => by
    unfold syscall.cap_fault_recv
    step with sched.cur_thread.spec as ⟨t1, e1⟩
    have e1' : t1 = L.curW s := e1
    subst e1'
    exact faults.handle_fault.chain hA a _ _ ⟨Dc, I⟩ Pz hc hrun hRV
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    (WP.spec_ok _).2 (fin (r := (s, a)) W.1)
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∃ x ∈ OS, NamesA (capA st s x) e .ep) →
      (∀ p g, rc = .Reply p g → p ∈ H.replies ∧ ∃ x ∈ OS, ∃ g', capA st s x = .Reply p g') →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    fun c rc e hp hH hn hr => WP.spec_mono (receive_ipc.rpw hA a _ c blk rc e I hc0 hks Pz W hc hrun hp hH
      (fun k hk => by rw [hH] at hk; cases hk; exact hn) hr hRV hvm) fun r hh => fin hh
  have RS : ∀ p, p ∈ H.ntfns → H p = some .ntfn → (∃ x ∈ OS, NamesA (capA st s x) p .ntfn) →
      notification.receive_signal st ar s a (L.curW s) p blk ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    fun p hn hH hx => WP.spec_mono (receive_signal.sw hA a _ p blk I hc0 hks W hc hrun hn hH (h3 p hn)
      (hRV.zero ht hvm) (fun k hk _ => by rw [hH] at hk; cases hk; exact hx)) fun r hh => fin hh.1
  have hlk := cspace.lookup_cap.os (s := s) Pz.ty hcO
  unfold syscall.handle_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  refine WP.spec_bind (hlk cptr) fun r hr => ?_
  split
  · rename_i c
    obtain ⟨xc, hxc, exc, hct⟩ := hr c rfl
    split
    all_goals first | exact CF _ _ | skip
    · -- an endpoint cap
      rename_i p b x rcv z w
      have hpH := hct.1 p b x rcv z w rfl
      have hn : ∃ y ∈ OS, NamesA (capA st s y) p .ep := ⟨xc, hxc, by rw [exc]; exact names_ep⟩
      split
      · split
        · step with obj.Tcb.reg.spec as ⟨rptr⟩
          refine WP.spec_bind (hlk rptr) fun r1 hr1 => ?_
          split
          · rename_i c1
            obtain ⟨x1, hx1, ex1, hct1⟩ := hr1 c1 rfl
            split
            all_goals first | exact CF _ _ | skip
            exact RI _ _ p rfl hpH hn (fun q g e => ⟨hct1.2.2 q g e, x1, hx1, g, by rw [ex1, e]⟩)
          · split
            all_goals first | exact ok0 | exact CF _ _
        · exact RI _ _ p rfl hpH hn (fun q g e => by cases e)
      · exact CF _ _
    · -- a notification cap
      rename_i p b x rcv
      obtain ⟨hpN, hpH⟩ := hct.2.1 p b x rcv rfl
      have hn : ∃ y ∈ OS, NamesA (capA st s y) p .ntfn := ⟨xc, hxc, by rw [exc]; exact names_ntfn⟩
      refine WP.spec_bind (obj.Ntfn.bound_tcb.val s p) fun bd _ => ?_
      split
      · split
        · split
          · exact CF _ _
          · exact RS p hpN hpH hn
        · exact RS p hpN hpH hn
      · exact CF _ _
  · split
    all_goals first | exact ok0 | exact CF _ _


set_option maxHeartbeats 16000000 in
/-- **`complete_run` of the current thread maps a chain state with `DelIn` to a chain state** (`complete_run.s1a`'s proof). -/
theorem vcpu.complete_run.chain (hA : P0.ArchTotal ar) {s : S} (a : A) (stop m1 m2 m3 : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.complete_run st ar s a (L.curW s) stop m1 m2 m3 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have h0 := B.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I h (w.mono fun b hb => rnn_runW hUF hct hb)).capA (I.del.vc.bcov _ hct))
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM → ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' x := fun {x} c d hvm => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc h h0 Y B.vr f d.lv d.ep (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY])
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := ⟨dm.w, fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
      · exact dm.lv z hz hp hl, dm.idle, dm.isc, dm.vr, dm.sym⟩
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [h0] at hk; cases hk
    have hS' := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) h I.del.sca hp0 hp0 B d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have A' := ArmQIAt.ofRunW0 I B hks hc0 h f hS' hb'.blk
    exact ⟨Ac', Dc.ofKeepA ⟨A'.1, A'.2.1.toDel, A'.2.2, RunW.osk I h f⟩ hb'.blk⟩
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact ⟨(hW' v hv o ho h8).2.1, (hW' v hv o ho h8).2.2⟩
  by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
  · unfold vcpu.complete_run
    rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
    simp only [lift, bind_ok, L.read_eq]
    have hv0' : L.mem s (core.num.U64.wrapping_add (L.curW s) 3672#u64) = 0#u64 := hv0
    rw [if_pos hv0']
    refine (WP.spec_ok _).2 ?_
    exact ⟨Ac, Dc.ofKeep (S1aKeep.ofDMD (Vc' := Vc) (Ub := Uq) (Pt := Pt) (p := 0#u64) B Y h I.del.heap
      I.del.os I.del.sca hc0 I.del.vr hks (fun k hk => by rw [h0] at hk; cases hk) (DMD.refl 0#u64 h h0 Y B.vr) h) h⟩
  · have hvm := hRV _ hct hv0
    have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (I.vty.run _ hct).resolve_left hv0
    have hbuf := hBuf s (WritesIn.refl _ _)
    refine WP.spec_mono (WP.spec_and (vcpu.complete_run.ub hA c0 a _ stop m1 m2 m3 hct hvm (fun _ => hW' _ hvc) hUs
      hbuf) (vcpu.complete_run.rnv hA c0 hW' hUs a _ stop m1 m2 m3 hct (fun _ => hvc) (fun _ => hbuf))) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    try simp only [WP.uncurry'_pair] at hr ⊢
    exact fin hr.1.1.cur (RQ.ofV h hct hUs hWv hr.2 hr.1.1.idle) hvm


set_option maxHeartbeats 8000000 in
/-- **`handle_vgic_maintenance` maps a chain state with `DelIn` to a chain state.** -/
theorem vcpu.handle_vgic_maintenance.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.handle_vgic_maintenance st ar s a eisr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have hST : P0.StoreTotal st := L.total
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    (WP.spec_ok _).2 (⟨Ac, Dc.ofRpPost (RpW.start B Y h).post⟩)
  have HF : ∀ f, faults.handle_fault st ar s a (L.curW s) f ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    fun f => faults.handle_fault.chain hA a _ f ⟨Dc, I⟩ Pz hc hrun hRV
  unfold vcpu.handle_vgic_maintenance
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with P0.vcpu.bound.p0 st s _ hST as ⟨v⟩
  split
  · exact ok0
  step with P0.sched.is_schedulable.p0 st s _ hST as ⟨b⟩
  split
  · step with P0.obj.Tcb.in_queues.p0 st _ s hST as ⟨i1⟩
    split
    · exact ok0
    · refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun r _ => ?_
      · split
        · step with P0.core.num.U64.trailing_zeros.spec as ⟨i2, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
        · exact (WP.spec_ok _).2 trivial
      · obtain ⟨idx, iv⟩ := r
        exact HF _
  · exact ok0


set_option maxHeartbeats 16000000 in
/-- **`handle_vppi_event` maps a chain state with `DelIn` to a chain state.** -/
theorem vcpu.handle_vppi_event.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrn : Runnable (L.mem s (stA (L.curW s))))
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.handle_vppi_event st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have hST : P0.StoreTotal st := L.total
  have q := h.1.choose_spec.choose_spec
  have hct := hc.mem
  have hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE := fun e => by
    rw [e] at hrn; exact not_runnable_inactive hrn
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    (WP.spec_ok _).2 (⟨Ac, Dc.ofRpPost (RpW.start B Y h).post⟩)
  have HF1 : ∀ (s1 : S) (a1 : A), RpW st H Cs OS Vc ia ie Ac s s1 → CanBlock st H.tcbs Ac s1 (L.curW s) →
      L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE → RunVcpuInv st H.tcbs s1 →
      faults.handle_fault st ar s1 a1 (L.curW s) (.VppiEvent irq_id) ⦃ s' _ =>
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := fun s1 a1 R1 hc1 hr1 hRV1 =>
    WP.spec_mono (faults.handle_fault.rpw hA a1 _ _ Pz R1 I.del.sca I.ts hks I.del.vr hc1 hr1 hRV1) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact ⟨Ac, Dc.ofRpPost P⟩
  unfold vcpu.handle_vppi_event
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with vcpu.bound.spec as ⟨v, ev⟩
  split
  · exact ok0
  rename_i hv0
  step with P0.sched.is_schedulable.p0 st s _ hST as ⟨b⟩
  split
  · step with P0.obj.Tcb.in_queues.p0 st _ s hST as ⟨i1⟩
    split
    · exact ok0
    have hvc : v ∈ Vc := by
      rcases I.vty.bnd _ hct with e0 | e0
      · exact absurd (ev.trans e0) hv0
      · rw [ev]; exact e0
    have hw : VcWords H.omega H.frame v := (I.vty.obj v hvc).1
    have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => ⟨(I.vty.w hb).2.1, (I.vty.w hb).2.2⟩
    have VW : ∀ val : U64, RpW st H Cs OS Vc ia ie Ac s (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
        CanBlock st H.tcbs Ac (L.wr s (wa v vcpu.VPPI_MASKED) val) (L.curW s) ∧
        L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
        RunVcpuInv st H.tcbs (L.wr s (wa v vcpu.VPPI_MASKED) val) := fun val => by
      have hx := hw vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
      have w := writesIn_wr (st := st) (s := s) (v := val) hx.1
      obtain ⟨b1, -, -, -, ea1, fl1, nd1, -⟩ :=
        Fl4ProofsA64.P1.blk_of_capw h w fun b e => by subst e; exact Or.inr ⟨hx.2.1, hx.2.2⟩
      have d : DFB st H Cs (L.curW s) ∅ (VcW Vc) s (L.wr s (wa v vcpu.VPPI_MASKED) val) :=
        DFB.ofBw (LvC.of_blk h) (w.mono fun b e => by
          rw [e]; exact vcw_of hvc (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])) hWv
      have hS := SysL.dfB Pz (BlkOK.bxi h) hrn (fun _ h => absurd h (Set.notMem_empty _))
        (fun b hb => (I.vty.w hb).2) (fun x hx b h1 h2 hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) B Y d
      have f : WritesIn st s (L.wr s (wa v vcpu.VPPI_MASKED) val) (RunW st H Cs Vc OS s s) :=
        d.w.mono fun b hb => dfbv_runW hb
      obtain ⟨-, tk, ak⟩ := ArmQIAt.ofRunW0 I B hks Pz.core0 h f hS b1
      have k := RunW.osk I h f
      have st1 : ∀ y ∈ H.tcbs, L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA y) = L.mem s (stA y) :=
        fun y hy => by rw [stA_eq]; exact fl1 y hy _ (by simp) (by simp) (by simp)
      have ii1 : L.idleW (L.wr s (wa v vcpu.VPPI_MASKED) val) = L.idleW s := by
        unfold LawfulStore.idleW; rw [LawfulStore.cpu_wr, nodeAt_wr]
        exact nd1 _ q.cur _ (by rw [idle8]; omega) (by rw [idle8])
      refine ⟨⟨hS.1, hS.2, b1, XC.keep k tk, XV.keep ak k,
        (RpW.start (Vc := Vc) (Ac := Ac) B Y h).xs.keep fun z hz => k.capA hz⟩, ?_, ?_, ?_⟩
      · exact hc.mrsc (by rw [inqA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)) (st1 _ hct)
          (by rw [ea1]; exact hc.na) ii1 (Or.inl (by rw [scA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)))
      · rw [st1 _ hct]; exact hrun
      · exact hRV.keep st1 fun y hy => fl1 y hy 3672#u64 (by simp) (by simp) (by simp)
    refine WP.spec_bind (Pₘ := fun s1 => RpW st H Cs OS Vc ia ie Ac s s1 ∧
      CanBlock st H.tcbs Ac s1 (L.curW s) ∧ L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
      RunVcpuInv st H.tcbs s1) ?_ fun s1 hh => ?_
    · split
      · simp only [lift, bind_ok, L.read_eq, L.write_eq]
        exact (WP.spec_ok _).2 (VW _)
      · exact (WP.spec_ok _).2 ⟨RpW.start B Y h, hc, hrun, hRV⟩
    · step with LawfulStore.cur_cpu_spec as ⟨c1, _⟩
      step with P0.layout.irq.of.p0 as ⟨i2⟩
      refine WP.spec_bind (hA.mask_irq a i2 true) fun a1 _ => ?_
      exact HF1 s1 a1 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  · exact ok0


end Fl4ProofsA64.P1.W7.R.ST
