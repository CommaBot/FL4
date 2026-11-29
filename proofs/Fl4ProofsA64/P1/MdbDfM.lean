/-
P1 (aarch64, gen 105): **the decode arms that drop liveness keep `SysL ∧ SymL`** (Architect ruling of
2026-11-29 05:38Z, item 3, first bullet): `SysL.dfM`, an `LvM` form of MdbLiveX's `SysL.df`, over MdbLiveF's `LvF`,
MdbLiveR's `LvK`, MdbLiveT's `EpM` and MdbLiveM's `LvM`.

* **`DM H Cs p s s'`** (record): a step writing inside the `K8` footprint with the heap's SCs and endpoints
  (`K8.KW … H.scs H.scBits (EH H)`), liveness-monotone off `p` (`LvM`), the idle thread and its `SC` word kept, with
  `ValidReplies` and `SymL` at the end.
* **`SysL.dfM`**: a `DM p` step from a `BXI` state keeps `SysL ∧ SymL`, `p` named by an `OS` slot — every `OS` word
  kept (QueueSlotTyEp's `OSKeep.of_kw7`, under `ScApart`), so the cap-local fields by their `keepO` lemmas, `UtZeroA`
  by `UtZeroA.writes` (every `K8.KW` word an `HW` word, **`kw8_hw`**), `LiveNamed` by `LiveNamed.transfer` (`p` by its
  naming slot, every other object live after was live before).
* **`DF.osk`** (a `DF` step keeps every `OS` word, `SysL.df`'s first step), **`SysPlace.keepO`**, **`names_thread`**.
* **`canE_live`**: the objects whose liveness words `suspend t` writes (MdbLiveT's `CanE`, the yielded-to SC) are
  `t`, null or live (the reply of a receiving / reply-blocked thread names it, the head SC names the reply, the
  yielded-to SC's `YIELD_FROM` names `t`); the text of MdbLiveT's `finThrRest.lv` at one state.
* Steps: **`tcb.restart_caller.df`** (MdbLiveX's `set_thread_state.dfR` behind `cur_thread`),
  **`sched.suspend.dm`** (QueueFoot8T's `K8.sched.suspend.blk` for the footprint, MdbLiveT's `sched.suspend.lv`;
  `LvM t` by `NzX.ofLvK` / `LvM.ofNzXL`; `YieldS` by `YieldS.cut`, `DbgS` by `DbgS.lv`),
  **`notification.unbind_notification.dm`** (`K8.notification.unbind_notification.blkF`, MdbLiveT's
  `unbind_notification.lv`; the bound notification names `t` back, so it was live).
* Tops: **`tcb.decode.suspendL`** / **`syscall.decode_invocation.suspend_sysL`** (TCB Suspend: the stall, the
  restart, `suspend`), **`tcb.decode.unbindNL`** / **`syscall.decode_invocation.unbindN_sysL`** (TCB
  UnbindNotification: the stall, then the error or the restart and `unbind_notification`).

Named premises: none. **Case fact (reported, ruling item 3):** **`hrv`** — the Suspend target runs no VCPU
(`L.mem s (runVcpuA t) = 0`, QueueFinal's / MdbLiveT's `sched.suspend` precondition; `vcpu::cancel_run`'s arm is
not covered). `hna` is not needed (the restart leaves no TCB as the switch candidate, QueueDecTcb's
`Stalled.restart`). **State-free placement (as MdbSysZ's / MdbLiveK's tops):** `ScApart H.scs H.scBits OS`
(QueueSlotTyEp; delivered with `SlotTy` by the [J] `SlotTyEnt*` entry facts) — `suspend` writes SC words.
-/
import Fl4ProofsA64.P1.MdbLiveX
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The frame -/

/-- **A liveness-dropping decode step** (module docstring). -/
structure DM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (p : U64) (s s' : S) : Prop where
  w : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s'
  lv : LvM st H Cs p s s'
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'

/-- Every `K8.KW` word with the heap's SCs and endpoints is an `HW` word (MdbNH). -/
theorem kw8_hw {Hh : Heap} {Vc Ub : Set U64} {s : S} {b : U64}
    (h : K8.KW st T Cs Sg Scs Z (EH Hh) s b) : HW st T Cs Ω Sg Scs Z Hh Vc Ub (L.ksb s) b := by
  rcases h with ⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | hb | ⟨c, hc, h'⟩ | ⟨e, he, h'⟩
  · exact Or.inl ⟨y, hy, K, hK, rfl⟩
  · exact Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, h'⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, h'⟩))))))

/-- A `Thread t` cap names the TCB `t`. -/
theorem names_thread {t : U64} : NamesA (.Thread t) t .tcb := by
  refine ⟨⟨physA_thread t, rfl, rfl⟩, by rw [ptrA_thread], ?_, by simp [kindA], by simp [KMatchA, kindA]⟩
  rw [ptrA_thread]; have := Nat.one_le_two_pow (n := HKind.tcb.bits); omega

set_option maxHeartbeats 1000000 in
/-- **A `DM p` step keeps `SysL ∧ SymL`** (module docstring). -/
theorem SysL.dfM {Ac : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64}
    {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS) (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (B : SysL st H Cs OS ia ie s) (d : DM st H Cs p s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB.blk
  obtain ⟨Q, R, q⟩ := h.1
  have hSg := h.2.2.2.2
  have k : OSKeep st OS s s' :=
    OSKeep.of_kw7 P.os q hSg.sub hSA (fun _ he => he) (WritesIn.mono d.w fun _ hb => K8.KW.to7 hb)
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) P.heap hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO P.os hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (kw8_hw hw) y0 hy0 p b i hc) u, CoverA.keepO hC k⟩,
      ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k, UtRV.keepO hur k⟩
  refine ⟨⟨sys', LiveNamed.transfer B.ln (fun q k' hq hl _ => ?_) (NamesKept.keepO k), d.vr,
    B.ly.of_ub d.w.1 d.idle d.isc u, B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv d.idle d.isc,
    B.sc.keepO k, CtOff.ks d.w.1 (CapInv.keepO B.ct k)⟩, d.sym⟩
  by_cases e : q = p
  · subst e
    obtain ⟨x, hx, hn⟩ := hp k' hq
    exact Or.inr ⟨x, hx, by rw [k.capA hx]; exact hn⟩
  · exact Or.inl ⟨hq, d.lv q e hl⟩

/-- **A `DF` step keeps every `OS` word** (`SysL.df`'s first step). -/
theorem DF.osk {Ac : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Ko : Set Nat} {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hKo : ∀ o : U64, o.val ∈ Ko → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (d : DF st H Cs c Ko s s') : OSKeep st OS s s' := by
  have h := hB.blk
  obtain ⟨Q, R, q⟩ := h.1
  exact OSKeep.of_in P.os d.w fun x hx b hb h1 h2 hF => by
    rcases hF with hk | ⟨o, ho, hl, -, e⟩
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q h.2.2.2.2.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact hKo o ho hl x hx (by rw [← e]; exact ⟨h1, h2⟩)

/-- The invoked slot's placement across a step keeping every `OS` word and the state block's base. -/
theorem SysPlace.keepO {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s s' : S}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (k : OSKeep st OS s s') (hk : L.ksb s' = L.ksb s) :
    SysPlace st H Cs H.frame Rp Nt OS s' extra slot :=
  ⟨P.heap, P.os, P.win, P.ty.keep k, P.core0, P.ext, P.src, P.slotw, by rw [hk]; exact P.wu⟩

/-! ## What `suspend` writes liveness words of -/

/-- **The objects `suspend t` writes liveness words of are `t`, null or live** (module docstring). -/
theorem canE_live {s : S} {t q : U64} (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (Y : YieldS st H.tcbs H.scs s) (hq : CanE st s t q ∨ q = L.mem s (yieldA t)) :
    q = t ∨ q = 0#u64 ∨ LiveQ st H Cs s q := by
  have hRI := h.2.2.1.2.1
  have ht0 := ne0_of_heap h0 ht
  by_cases q0 : q = 0#u64
  · exact Or.inr (Or.inl q0)
  rcases hq with (e | ⟨hs, e⟩ | ⟨hs, hb, e⟩) | e
  · exact Or.inl e
  all_goals refine Or.inr (Or.inr ?_)
  · have hr : L.mem s (replyA t) ∈ H.replies ∧ L.mem s (rTcbA (L.mem s (replyA t))) = t := by
      rcases hs with hs | hs
      · exact hRI.recv t ht hs (by rw [← e]; exact q0)
      · exact hRI.reply t ht hs
    rw [← e] at hr
    exact LiveW.q (Or.inr (Or.inr ⟨hr.1, fun e0 => ht0 (hr.2.symm.trans e0)⟩))
  · obtain ⟨hrR, -⟩ := hRI.reply t ht hs
    have hn0 : L.mem s (rNextA (L.mem s (replyA t))) &&& ~~~1#u64 ≠ 0#u64 := by rw [← e]; exact q0
    have hqS := (hRI.next _ hrR hn0).1 hb
    have hhd := hRI.head _ hrR hb hn0
    rw [← e] at hqS hhd
    exact LiveW.q (Or.inr (Or.inl ⟨hqS, Or.inr (Or.inl fun e0 => ne0_of_heap h0 hrR (hhd.symm.trans e0))⟩))
  · have hqS : q ∈ H.scs := by rw [e]; exact h.2.2.1.2.2.yt.2.1 t ht (by rw [← e]; exact q0)
    have hf : L.mem s (scYieldFromA q) = t := by rw [e]; exact Y.yf t ht (by rw [← e]; exact q0)
    exact LiveW.q (Or.inr (Or.inl ⟨hqS, Or.inr (Or.inr fun e0 => ht0 (hf.symm.trans e0))⟩))

/-- The `K8` footprint with no endpoint inside the one with the heap's endpoints. -/
theorem kw8_es {Hh : Heap} {s : S} {b : U64} (h : K8.KW st T Cs Sg Scs Z ∅ s b) :
    K8.KW st T Cs Sg Scs Z (EH Hh) s b := by
  rcases h with h | h | h | h | ⟨e, he, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact absurd he (Set.notMem_empty e)

/-! ## The steps -/

section steps
variable {A : Type _} {ar : machine.Arch A}

/-- **The caller's restart** (`cur_thread`, MdbLiveX's `set_thread_state.dfR`). -/
theorem tcb.restart_caller.df {s : S} {c : U64} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (e : L.curW s = c)
    (hc : c ∈ T) (hr : Runnable (L.mem s (stA c))) :
    tcb.restart_caller st s ⦃ s' => K8.Foot st T Cs Sg ∅ Z ∅ s s' ∧ LvF st T Cs Rp Scs Nt (LvX.tc c 3328) s s' ⦄ := by
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = c := (show ct = L.curW s from ect).trans e
  subst e'
  exact WP.spec_mono (sched.set_thread_state.dfR s ct h hc hr) fun _ ⟨_, f, l⟩ => ⟨f, l⟩

set_option maxHeartbeats 2000000 in
/-- **`suspend t` is a `DM t` step** (module docstring), `t` running no VCPU and not the switch candidate. -/
theorem sched.suspend.dm (a : A) {s : S} (t : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) (hna : L.actionW s ≠ t)
    (hrv : L.mem s (runVcpuA t) = 0#u64) :
    sched.suspend st ar s a t ⦃ s' _ => DM st H Cs t s s' ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have nzS : ∀ c ∈ H.scs, c ≠ 0#u64 := fun c ⟨z, hz⟩ => ne0_of_heap h0 hz
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (K8.sched.suspend.blk s a t h ht hna hrv) (sched.suspend.lv a t h ht h0 VR hrv)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨-, f⟩, g, V', -, y', fy, K, M⟩ := hh
  have Y' : YieldS st H.tcbs H.scs s' := YieldS.cut Y.yld hX.2.2.yt nzS ht
    (fun z hz hzt => g.t z hz 3472#u64 (by unfold LvO; simp) fun e => by simp [SusX] at e; exact hzt e)
    (fun c hc hcy => g.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => by
      simp [SusX, layout.sc.YIELD_FROM] at e; exact hcy e) y' fy
  have D' := Y.dbg.lv hz g fun y k hk => by refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [SusX] at hk
  have Ys : SymL st H Cs s' := ⟨D', Y'⟩
  refine ⟨f, LvM.ofNzXL (NzX.ofLvK (K.mono fun q hq => canE_live h ht h0 Y.yld hq) (fun e he _ => M.1 e he)
    (fun n hn _ => M.2 n hn)) Y Ys hz h0, g.idle, ?_, V', Ys⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by simp [SusX] at e

set_option maxHeartbeats 2000000 in
/-- **`unbind_notification t` is a `DM t` step** (module docstring). -/
theorem notification.unbind_notification.dm {s : S} (t : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    notification.unbind_notification st s t ⦃ s' => DM st H Cs t s s' ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (K8.notification.unbind_notification.blkF s t h ht)
    (notification.unbind_notification.lv C t ht (hX.2.2.bnd t ht))) ?_
  rintro s' ⟨⟨-, f, -⟩, g, -⟩
  have V' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g
    (fun c k hk => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
    (fun r k hk => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
    (BorK.of_lv g fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
  have Y' : YieldS st H.tcbs H.scs s' := Y.yld.lv hX.2.2.yt g
    (fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
    (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
  have D' := Y.dbg.lv hz g fun y k hk => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk
  have Ys : SymL st H Cs s' := ⟨D', Y'⟩
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = t ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s' :=
    LvK.ofLv g (fun y k e => by rcases e with e | e; exact (e : False).elim; exact Or.inl e.1)
      (fun c k e => by rcases e with e | e <;> exact (e : False).elim)
      (fun n k e => by
        rcases e with e | e
        · by_cases q0 : n = 0#u64
          · exact Or.inr (Or.inl q0)
          have e1 : n = L.mem s (boundA t) := e.1
          have hb0 : L.mem s (boundA t) ≠ 0#u64 := by rw [← e1]; exact q0
          have hn : n ∈ H.ntfns := by rw [e1]; exact hX.2.2.bnd t ht hb0
          have bt : L.mem s (ntfnBtA n) = t := by rw [e1]; exact hX.2.2.bs.tb t ht hb0
          exact Or.inr (Or.inr (LiveQ.ntfn hn (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 ht)))))
        · exact (e : False).elim)
      (fun r e => by rcases e with e | e <;> exact (e : False).elim)
  have M := EpM.ofK (ep_kept_kw h f)
  refine ⟨WritesIn.mono f fun _ hb => kw8_es hb, LvM.ofNzXL (NzX.ofLvK K (fun e he _ => M.1 e he) (fun n hn _ => M.2 n hn))
    Y Ys hz h0, g.idle, ?_, V', Ys⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at e

end steps

/-! ## The decode arms -/

section dec
variable {A : Type _} {ar : machine.Arch A}

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    core.num.U64.MAX, U64.rMax]))

/-- **The shared start of the TCB arms here** (the stall and the caller's restart on `SysL ∧ SymL`): after the stall
`s1` and the restart `s2`, `SysL ∧ SymL`, the slot placement, `BlkOK`, no TCB as the switch candidate, the target's
`RUN_VCPU` word kept. -/
structure TcbR (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Rp Nt : Set U64)
    (Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot t : U64) (s s2 : S) : Prop where
  sys : SysL st H Cs OS ia ie s2
  sym : SymL st H Cs s2
  pl : SysPlace st H Cs H.frame Rp Nt OS s2 extra slot
  blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2
  na : ∀ y ∈ H.tcbs, L.actionW s2 ≠ y
  rv : L.mem s2 (runVcpuA t) = L.mem s (runVcpuA t)
  cap : obj.Slot.cap st slot s2 = obj.Slot.cap st slot s

set_option maxHeartbeats 1000000 in
/-- The stall and the caller's restart keep `SysL ∧ SymL` (`TcbR`). -/
theorem tcb.restart_after_stall.sysL {s s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64}
    {Rp Nt : Set U64} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (ht : t ∈ H.tcbs) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    tcb.restart_caller st s1 ⦃ s2 => TcbR st H Cs OS ia ie Rp Nt Ac extra slot t s s2 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_mono (WP.spec_and (Stalled.restart D h1) (tcb.restart_caller.df h1.bxi.blk h1.cur hct run1)) ?_
  rintro s2 ⟨⟨h2, hna2, -, k2⟩, fw2, l2⟩
  have d2 : DF st H Cs (L.curW s) ∅ s s2 := d1.trans (DF.ofKL fw2 l2 (tc_le _ _))
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  obtain ⟨B2, Y2⟩ := SysL.df P D.bxi D.run hKo B Y d2
  have k := DF.osk P D.bxi hKo d2
  refine ⟨B2, Y2, P.keepO k d2.w.1, h2, hna2, ?_, by rw [capA_eq, capA_eq, k.capA P.src]⟩
  unfold runVcpuA
  rw [k2.fld t ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)]
  exact h1.fld t ht 3672#u64 (by simp) (by simp)

/-- The invoked `Thread t` slot names `t` at a `TcbR` state. -/
theorem TcbR.named {s s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} {Rp Nt : Set U64}
    (R : TcbR st H Cs OS ia ie Rp Nt Ac extra slot t s s2) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (ht : t ∈ H.tcbs) : ∀ k, H t = some k → ∃ x ∈ OS, NamesA (capA st s2 x) t k := fun k hk => by
  have e : k = .tcb := by rw [show H t = some .tcb from ht] at hk; exact (Option.some.inj hk).symm
  subst e
  refine ⟨slot, R.pl.src, ?_⟩
  rw [okinj ((capA_eq s2 slot).symm.trans (R.cap.trans hcap))]
  exact names_thread

/-- The stall on `SysL ∧ SymL`: `Stalled` and a `DF` step. -/
theorem smp.remote_tcb_stall.stS (hA : P0.ArchTotal ar) {s : S} (a : A) (t : U64)
    (h : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) :
    smp.remote_tcb_stall st ar s a t ⦃ s1 _ =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 ∧
        DF st H Cs (L.curW s) ∅ s s1 ⦄ := by
  refine WP.spec_mono (WP.spec_and (smp.remote_tcb_stall.dfS hA s a t h) (smp.remote_tcb_stall.bxi hA s a t h)) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨-, -, -, fw1, l1⟩, ⟨hb1, ea, ec, -, ecs, fld, -, wn⟩⟩ := hh
  exact ⟨⟨hb1, ea, ec, ecs, fld, wn⟩, DF.ofKL fw1 l1 (LvF.none_le _)⟩

set_option maxHeartbeats 2000000 in
/-- **TCB Suspend keeps `SysL ∧ SymL`** (module docstring; case fact `hrv`). -/
theorem tcb.decode.suspendL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hl : lbl = fl4_abi.label.TCBSuspend) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 6
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (tcb.restart_after_stall.sysL D P B Y ht h1 d1) fun s2 R => ?_
  refine WP.spec_bind (sched.suspend.dm a1 t R.blk ht B.ly.h0 R.sys.vr R.sym (R.na t ht) (R.rv.trans hrv)) ?_
  rintro ⟨s3, a3⟩ d3
  exact (WP.spec_ok _).2 (SysL.dfM R.pl R.blk.bxi hSA (R.named hcap ht) R.sys d3)

set_option maxHeartbeats 2000000 in
/-- **TCB UnbindNotification keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.decode.unbindNL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBUnbindNotification) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 16
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val s1 t) fun i _ => ?_
  split
  · simp only [error.illegal, bind_ok]
    exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
  refine WP.spec_bind (tcb.restart_after_stall.sysL D P B Y ht h1 d1) fun s2 R => ?_
  refine WP.spec_bind (notification.unbind_notification.dm t R.blk ht B.ly.h0 R.sys.vr R.sym) fun s3 d3 => ?_
  exact (WP.spec_ok _).2 (SysL.dfM R.pl R.blk.bxi hSA (R.named hcap ht) R.sys d3)

/-- **The Thread arm of `decode_invocation` at Suspend keeps `SysL ∧ SymL`** (case fact `hrv`). -/
theorem syscall.decode_invocation.suspend_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hrv : L.mem s (runVcpuA t) = 0#u64)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSuspend) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.suspendL hA D P B Y hSA hcap hrv hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-- **The Thread arm of `decode_invocation` at UnbindNotification keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.unbindN_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBUnbindNotification) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.unbindNL hA D P B Y hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-! ## Every covered arm (moved from MdbLiveX, gen 105) -/

/-- **The `decode_invocation` arms on `SysL ∧ SymL` so far** (MdbLiveX's module docstring; gen 105: TCB Suspend and
UnbindNotification): CNode Copy / Mint / Move / Mutate / Rotate, Untyped, Domain, IRQ Ack, TCB SetTLSBase / Suspend /
UnbindNotification, and the rejected caps. -/
def DecArmL (cap : capability.Cap) (lbl : U64) : Prop :=
  (capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
    lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)) ∨
  (∃ p sb fi dev, cap = .Untyped p sb fi dev) ∨ cap = .Domain ∨
  (∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQAckIRQ) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetTLSBase) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSuspend) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBUnbindNotification) ∨
  cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
  ∃ p b r, cap = .Notification p b false r

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every covered arm** (`DecArmL`): MdbLiveD's `cnode_symL`, MdbLiveS's
`untyped_symL` (the heap and slot set may grow), MdbLiveX's `domain_sysL`, `irqAck_sysL`, `tls_sysL`, `rej_sysL`,
(gen 105) `suspend_sysL` / `unbindN_sysL` (under `ScApart`; case fact `hrv` at Suspend); [P] `A64FrameMasks` (the
untyped arm) at the decode's state. -/
theorem syscall.decode_invocation.armL (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s) (hSA : ScApart H.scs H.scBits OS)
    (a : A) {lbl : U64} (hc : DecArmL cap lbl)
    (hrv : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBSuspend → L.mem s (runVcpuA t) = 0#u64)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  have toEx : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ → syscall.decode_invocation st ar s a lbl len slot cap blk call
        don fp buf extra ⦃ r s' _ => ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ :=
    fun h => WP.spec_mono h fun r hr => by
      obtain ⟨_, s', _⟩ := r
      exact ⟨H, OS, hr⟩
  rcases hc with ⟨hf, hl⟩ | ⟨p, sb, fi, dev, rfl⟩ | rfl | ⟨irq, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | hr
  · exact toEx (syscall.decode_invocation.cnode_symL D P B Y a len blk call don fp buf hl hf hcap)
  · exact syscall.decode_invocation.untyped_symL hA D P B Y hcap hfm a lbl len blk call don fp buf
  · exact toEx (syscall.decode_invocation.domain_sysL hA D P B Y a lbl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.irqAck_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.tls_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.suspend_sysL hA D P B Y hSA hcap (hrv t rfl hl) a hl len blk call don fp
      buf)
  · exact toEx (syscall.decode_invocation.unbindN_sysL hA D P B Y hSA hcap a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.rej_sysL hr B Y a lbl len blk call don fp buf)

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
