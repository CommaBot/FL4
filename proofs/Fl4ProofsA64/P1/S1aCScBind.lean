/-
P1 (aarch64, A64-P1 completion, stage 1 (a11)): **SchedContext Bind keeps every capability** (schedcontext.rs
`decode`, `bind_tcb`, `bind_ntfn`).

* **`schedcontext.bind_ntfn.footL`** / **`.dmE`**: the two writes (the notification's `SC` word, the SC's `NTFN`
  word) let only the SC and the notification become live (S1aCDm2's `DME`, as S1aCNtfnBind's
  `bind_notification.dmE`).
* **`schedcontext.extra_cap.slot`**: the extra cap is the cap of a non-null extra slot, `CapOK` (QueueDecSc's
  `extra_cap.ok` with the slot exported).
* **`schedcontext.decode.bindSAt`**: the stall of the SC's thread if any (MdbDelIn's `remote_tcb_stall.delS`), then
  - Notification: the caller's restart (`RsR`), `bind_ntfn.dmE`, `SysL.dfE` with both objects named by `OS` slots,
    the `DmW` frame, MdbArmDm's `ArmQIAt.ofDMK`;
  - Thread: the target's stall (MdbVcRdL's `Stalled.stallD`, `remote_tcb_stall.ds`, `vsk_node`), the caller's
    restart as MdbHiVsArm's `restart_caller.delRP` / `armVsK` (the decode's `set_thread_state (cur_thread)` is
    `restart_caller`: VcpuHooks' `cur_thread_ok`), then MdbSspBind's `bind_tcb.dmv`. **`migrate_tcb` writes the
    debug lists and the run VCPU's `OWNER_CPU` word**: the step is a `DMV t sc`, so a MdbSspBind `DMR` step over
    MdbSspTail's `SusW` footprint (which has the debug-list words `DbgW` and the VCPU words `VcW`); `SysL.dfMDR`,
    MdbSspTail's `ArmQIAt.ofSusW` / `ArmVsK.ofSusW` (the footprint lemma) and `ArmQIAt.transZ`, as MdbSusQ's
    Suspend. No `DmPost` and no new premise.
  The bind's case facts are read off the checks: the SC and the thread unbound, a blocked thread's SC released (so
  active: `SCsOK`), the thread not current (the current thread has an SC: `BoundInv.resume`) nor idle
  (`BoundInv.idle`), its run VCPU a `Vc` VCPU (`DelR`'s `VcTy.run`).
* **`syscall.decode_invocation.scBind_armS`** (the `*_armS` shape).

Named premises: [P] `P0.ArchTotal`. Case facts: none new (`DelIn`, `HeapKsOff`, `ScApart`, the invoked slot's cap).
-/
import Fl4ProofsA64.P1.S1aCCopyRegs
import Fl4ProofsA64.P1.S1aCNtfnBind
import Fl4ProofsA64.P1.MdbSspBind
import Fl4ProofsA64.P1.QueueDecSc
import Fl4ProofsA64.P1.VcpuHooks

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`bind_ntfn`**, with its footprint and exact liveness frame. -/
theorem schedcontext.bind_ntfn.footL {s : S} (c n : U64) (h : BK s) (hc : c ∈ H.scs) (hn : n ∈ H.ntfns) :
    schedcontext.bind_ntfn st s c n ⦃ s' =>
      K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' ∧
        LvF st H.tcbs Cs H.replies H.scs H.ntfns ((LvX.nt n 32).u (LvX.sc c 40)) s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hO := hX.1
  have hmA : ntfnScA n ∈ H.frame := hO.ntW n hn
  have hmB : scNtfnA c ∈ H.frame := hO.snW c hc
  unfold schedcontext.bind_ntfn
  refine WP.spec_bind (obj.Ntfn.set_sc.wr s n c) fun s1 e1 => ?_
  subst e1
  have f1 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s (L.wr s (ntfnScA n) c) :=
    K8.foot_wr (q.omega _ (hSg.sub _ hmA)).1 (K8.kw_sg hmA)
  have g1 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.nt n 32) s (L.wr s (ntfnScA n) c) :=
    LvF.wrN C hn (o0 := layout.ntfn.SC) (v := c) (by simp [layout.ntfn.SC]) (hSg.sub _ hmA)
      (by simp [layout.ntfn.SC])
  refine WP.spec_mono (obj.Sc.set_ntfn.wr _ c n) fun s2 e2 => ?_
  subst e2
  exact ⟨f1.trans (K8.foot_wr (q.omega _ (hSg.sub _ hmB)).1 (K8.kw_sg hmB)),
    g1.trans (LvF.wrC (C.wr _ _) (v := n) hc (o0 := layout.sc.NTFN) (by simp [layout.sc.NTFN])
      (by simp [layout.sc.NTFN]) (j := 40) (by simp [layout.sc.NTFN]))⟩

set_option maxHeartbeats 1000000 in
/-- **`bind_ntfn c n`** lets only `c` and `n` become live. -/
theorem schedcontext.bind_ntfn.dmE {s : S} (c n : U64) (h : BK s) (hc : c ∈ H.scs) (hc0 : c ≠ 0#u64)
    (hn : n ∈ H.ntfns) (z1 : L.mem s (ntfnScA n) = 0#u64) (z2 : L.mem s (scNtfnA c) = 0#u64)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    schedcontext.bind_ntfn st s c n ⦃ s' => (BK s') ∧
        K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' ∧ DME st H Cs (fun q => q = c ∨ q = n) s s' ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (schedcontext.bind_ntfn.blk s c n h hc hc0 hn z1 z2)
    (schedcontext.bind_ntfn.footL c n h hc hn)) ?_
  rintro s' ⟨h', f, g⟩
  have V' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g
    (fun c' k hk => by
      rcases hk with hk | hk
      · exact (hk : False).elim
      · have := hk.2; omega)
    (fun r k hk => by rcases hk with hk | hk <;> exact (hk : False).elim)
    (BorK.of_lv g fun y k hk => by rcases hk with hk | hk <;> exact (hk : False).elim)
  have Y' : YieldS st H.tcbs H.scs s' := Y.yld.lv hX.2.2.yt g
    (fun y k hk => by rcases hk with hk | hk <;> exact (hk : False).elim)
    (fun c' k hk => by
      rcases hk with hk | hk
      · exact (hk : False).elim
      · have := hk.2; omega)
  have D' := Y.dbg.lv hz g fun y k hk => by rcases hk with hk | hk <;> exact (hk : False).elim
  have Ys : SymL st H Cs s' := ⟨D', Y'⟩
  have Kk : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = c ∨ q = n) s s' :=
    LvK.ofLv g (fun y k e => by rcases e with e | e <;> exact (e : False).elim)
      (fun c' k e => by
        rcases e with e | e
        · exact (e : False).elim
        · exact Or.inl e.1)
      (fun m k e => by
        rcases e with e | e
        · exact Or.inr e.1
        · exact (e : False).elim)
      (fun r e => by rcases e with e | e <;> exact (e : False).elim)
  have M := EpM.ofK (ep_kept_kw h f)
  refine ⟨h', f, K8.Foot.d (WritesIn.mono f fun _ hb => kw8_es hb),
    LvM.ofNzX (NzX.ofLvK Kk (fun e he _ => M.1 e he) (fun m hm _ => M.2 m hm)) Y Ys hz h0, g.idle, ?_, V', Ys⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by rcases e with e | e <;> exact (e : False).elim

/-- **The SC decode's extra cap** is the cap of a non-null extra slot, and `CapOK`. -/
theorem schedcontext.extra_cap.slot {s s1 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hw : WritesIn st s s1 (NodeW st s)) :
    schedcontext.extra_cap st s1 extra 0#usize ⦃ o => ∀ c, o = some c → ∃ x ∈ extra.val, x ≠ 0#u64 ∧
      capA st s1 x = c ∧ CapOK st H.tcbs H.replies H.scs H.ntfns H s1 c ⦄ := by
  unfold schedcontext.extra_cap
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  split
  · simp_all
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_
  simp only [obj.Slot.is_null, bind_ok]
  split
  · simp
  rename_i hz
  have hm : sl ∈ extra.val := hsl ▸ List.getElem_mem hl0
  have hz' : sl ≠ 0#u64 := by simpa using hz
  refine WP.spec_bind (WP.spec_and (D.extra s1 hw sl hm hz')
    (show obj.Slot.cap st sl s1 ⦃ c => c = capA st s1 sl ⦄ by rw [capA_eq]; exact (WP.spec_ok _).2 rfl))
    fun c ⟨hc, ec⟩ => ?_
  exact (WP.spec_ok _).2 fun c' e => by cases e; exact ⟨sl, hm, hz', ec.symm, hc⟩

set_option maxHeartbeats 8000000 in
/-- **SchedContext Bind keeps every capability** (module docstring), at `schedcontext.decode`. -/
theorem schedcontext.decode.bindSAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl p b : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b)) (hl : lbl = fl4_abi.label.SchedContextBind) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨hp, hp0, hpi⟩ := D.cap.2.2 p b rfl
  have h0 := B.ly.h0
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q := D.bxi.1.choose_spec.choose_spec
  have oT : LvSO layout.sc.TCB.val := by unfold LvSO; simp [layout.sc.TCB]
  have Dm : ∀ {s' : S}, DmPost st H Cs OS ia ie Ac s s' →
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' :=
    fun d => (fun x => ⟨x.1, x.2.1.toDel, x.2.2.2, x.2.2.1⟩)
      (ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA d.w d.sys d.blk)
  unfold schedcontext.decode
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      (Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1) ∧ DS st H.tcbs OS Vc s r.1 ∧ VsKeep st (L.ksb s) Pt s r.1) ?_ ?_
  · split
    · refine WP.spec_mono (smp.remote_tcb_stall.delS hA D I a i) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      exact hh
    · exact (WP.spec_ok _).2 ⟨⟨Stalled.refl0 D, DF.refl _⟩, DS.refl _, VsKeep.refl _⟩
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
    DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
      h1.bxi.blk (DmW.ofDF d1)
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
  subst ect'
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) (lbl_ne_of_val (by
    simp [fl4_abi.label.SchedContextConsumed, fl4_abi.label.SchedContextBind]))) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (schedcontext.extra_cap.slot D h1.node) ?_
  rintro o ho
  rcases o with _ | c
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
  obtain ⟨x, hxm, hx0, hcx, hcO⟩ := ho c rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  cases c
  all_goals first
    | (simp only [error.invalid_cap, bind_ok]; exact (WP.spec_ok _).2 (Dm E1))
    | skip
  case Notification n nb nsd nrv =>
    dsimp only
    obtain ⟨hn, -⟩ := hcO.1.2.1 n nb nsd nrv rfl
    refine WP.spec_bind (obj.Sc.ntfn.val s1 p) fun j ej => ?_
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
    rename_i hj
    refine WP.spec_bind (obj.Ntfn.sc.val s1 n) fun j2 ej2 => ?_
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
    rename_i hj2
    refine WP.spec_bind (sched.set_thread_state.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
    have oN : LvNO layout.ntfn.SC.val := by unfold LvNO; simp [layout.ntfn.SC]
    have oS : LvSO layout.sc.NTFN.val := by unfold LvSO; simp [layout.sc.NTFN]
    have z1 : L.mem s2 (ntfnScA n) = 0#u64 := by
      have e1 : L.mem s2 (ntfnScA n) = L.mem s (ntfnScA n) := R.lv.n n hn _ oN fun e => False.elim e
      have e2 : L.mem s1 (ntfnScA n) = L.mem s (ntfnScA n) := d1.lv.n n hn _ oN fun e => False.elim e
      rw [e1, ← e2, ← ej2]; exact UScalar.eq_of_val_eq (by simpa using hj2)
    have z2 : L.mem s2 (scNtfnA p) = 0#u64 := by
      have e1 : L.mem s2 (scNtfnA p) = L.mem s (scNtfnA p) := R.lv.c p hp _ oS fun e => False.elim e
      have e2 : L.mem s1 (scNtfnA p) = L.mem s (scNtfnA p) := d1.lv.c p hp _ oS fun e => False.elim e
      rw [e1, ← e2, ← ej]; exact UScalar.eq_of_val_eq (by simpa using hj)
    refine WP.spec_bind (schedcontext.bind_ntfn.dmE p n R.blk hp hp0 hn z1 z2 h0 R.sys.vr R.sym)
      fun s3 ⟨h3, f3, d3⟩ => ?_
    have kO1 : OSKeep st OS s s1 := (DF.osTab P.heap P.os D.bxi B I.del.vr P.core0 d1).1
    have kO2 : OSKeep st OS s s2 := (DF.osTab P.heap P.os D.bxi B I.del.vr P.core0 d2).1
    have named : ∀ q' k', (q' = p ∨ q' = n) → H q' = some k' → ∃ y ∈ OS, NamesA (capA st s2 y) q' k' := by
      rintro q' k' (e | e) hq <;> subst e
      · exact R.namedS hcap hp k' hq
      · have e : H q' = some .ntfn := hn
        rw [e] at hq; cases hq
        refine ⟨x, hxO, ?_⟩
        rw [kO2.capA hxO, ← kO1.capA hxO, hcx]
        exact names_ntfn
    exact (WP.spec_ok _).2 (Dm (DmPost.mk' (SysL.dfE R.pl.heap R.pl.os R.blk.bxi.blk hSA named R.sys d3) h3
      (DmW.trans (DmW.ofDF d2) (WritesIn.mono f3 fun _ hb => Or.inr (kw8_es hb)))))
  case Thread t =>
    dsimp only
    have ht : t ∈ H.tcbs := hcO.2.1 t rfl
    refine WP.spec_bind (obj.Sc.tcb.spec s1 p) fun j1 ej1 => ?_
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
    rename_i hj1
    refine WP.spec_bind (obj.Tcb.sc.spec s1 t) fun j2 ej2 => ?_
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
    rename_i hj2
    have z1 : L.mem s1 (scTcbA p) = 0#u64 := by rw [← ej1]; exact UScalar.eq_of_val_eq (by simpa using hj1)
    have z2 : L.mem s1 (scA t) = 0#u64 := by rw [← ej2]; exact UScalar.eq_of_val_eq (by simpa using hj2)
    have z2s : L.mem s (scA t) = 0#u64 := by
      rw [scA_eq, ← h1.fld t ht _ (by simp) (by simp), ← scA_eq]; exact z2
    have hne : t ≠ L.curW s := fun e => D.bxi.blk.2.1.resume D.act (by rw [← e]; exact z2s)
    refine WP.spec_bind (sched.is_blocked.br s1 t) fun bb hbb => ?_
    have fin : (BlockedR (L.mem s1 (stA t)) → p ∈ Ac) →
        (do
          let (s2, a2) ← smp.remote_tcb_stall st ar s1 a1 t
          let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
          let (s4, a3) ← schedcontext.bind_tcb st ar s3 a2 p t
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s4, a3)) ⦃ r =>
            ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
              OSKeep st OS s r.2.1 ⦄ := by
      intro hbA
      refine WP.spec_bind (WP.spec_and (Stalled.stallD hA (y := t) h1 d1)
        (smp.remote_tcb_stall.ds hA I.del.os I.del.vc hW (Stalled.cur0 D h1) a1 t)) ?_
      rintro ⟨s1', a1'⟩ hh
      simp only [WP.uncurry'_pair] at hh
      obtain ⟨⟨h1', d1'⟩, ds2⟩ := hh
      try simp only [uncurry_apply_pair]
      have ds1' : DS st H.tcbs OS Vc s s1' := ds1.trans ds2
      have vk1' : VsKeep st (L.ksb s) Pt s s1' := vsk_node I.del.vr q h1'.node
      have hrc : ∀ {Q : S → Prop}, tcb.restart_caller st s1' ⦃ Q ⦄ →
          sched.set_thread_state st s1' (L.curW s) sched.TS_RESTART ⦃ Q ⦄ := fun hq => by
        unfold tcb.restart_caller at hq
        rw [cur_thread_ok, bind_ok, h1'.cur] at hq
        exact hq
      refine WP.spec_bind (hrc (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1' d1' ds1' vk1')
        (tcb.restart_caller.armVsK I D P B h1' d1' ds1'))) ?_
      rintro s2 ⟨⟨⟨RS2, R2⟩, Q2, Z2⟩, K2⟩
      have k2 : ∀ K : U64, LvO K.val → L.mem s2 (wa t K) = L.mem s (wa t K) :=
        fun K hK => RS2.lv.t t ht K hK fun e => hne e.1
      have ht0 : L.mem s2 (scA t) = 0#u64 := by
        rw [scA_eq, k2 3464#u64 (by unfold LvO; simp), ← scA_eq]; exact z2s
      have hc0 : L.mem s2 (scTcbA p) = 0#u64 := by
        have e1 : L.mem s2 (scTcbA p) = L.mem s (scTcbA p) := RS2.lv.c p hp _ oT fun e => False.elim e
        have e2 : L.mem s1 (scTcbA p) = L.mem s (scTcbA p) := d1.lv.c p hp _ oT fun e => False.elim e
        rw [e1, ← e2]; exact z1
      have hbA2 : BlockedR (L.mem s2 (stA t)) → p ∈ Ac := fun hb => hbA (by
        rw [stA_eq, h1.fld t ht _ (by simp) (by simp), ← k2 3328#u64 (by unfold LvO; simp), ← stA_eq]; exact hb)
      have hti : L.idleW s2 ≠ t := fun e => RS2.blk.2.1.idle (by rw [e]; exact ht0)
      refine WP.spec_bind (schedcontext.bind_tcb.dmv hA a1' p t RS2.blk h0 RS2.sym RS2.sys.vr ht hp hp0 ht0 hc0
        hbA2 hti (fun hnz => (R2.jv.2.run t ht).resolve_left hnz) hW) ?_
      rintro ⟨s3, a3⟩ ⟨b3, d3⟩
      try simp only [uncurry_apply_pair]
      have hnT := namedT_keep hxO (show obj.Slot.cap st x s = ok (.Thread t) by
        rw [capA_eq, ← ds1.1.capA hxO, hcx]) ht K2.2
      have d3' : DMR st H Cs Vc t p s2 s3 := DMV.toR d3
      have hS3 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R2.jv.2.w hb).2.1) RS2.blk I.del.sca
        hnT (RS2.namedS hcap hp) R2.sys d3'
      have A3 := ArmQIAt.ofSusW I R2 hks P.core0 RS2.blk d3'.w hS3 b3
      have vk := (ArmVsK.ofSusW I R2 hks P.core0 RS2.blk d3'.w).2
      exact (WP.spec_ok _).2 ((fun h => ⟨h.1, h.2, ArmVsK.trans K2.1 K2.2 vk.1, OSKeep.trans' K2.2 vk.2⟩)
        (ArmQIAt.transZ (ArmQIAt.ofDelR R2 Q2 Z2.1.toVs) Z2 A3 vk))
    split
    · refine WP.spec_bind (sporadic.sc_released.act s1 p) fun b1 hb1 => ?_
      split
      · rename_i hb1t
        exact fin fun _ => (h1.bxi.2.2.2.2.act p hp).2 (hb1 hb1t)
      · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
    · rename_i hbf
      exact fin fun hb => absurd hb (hbb (by simpa using hbf))

/-- **SchedContext Bind keeps every capability** (the SchedContext arm of `decode_invocation`, `*_armS` shape). -/
theorem syscall.decode_invocation.scBind_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p b : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextBind) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
        OSKeep st OS s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩)
  · exact WP.spec_mono (schedcontext.decode.bindSAt hA I D P B Y hks hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end Fl4ProofsA64.P1.W7.R.ST
