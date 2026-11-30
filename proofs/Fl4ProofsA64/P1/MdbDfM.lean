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
* **`DM.trans`**, **`DM.ofLv`** (a `DM p` step from an exact `LvF` frame inside a `K8` footprint with no endpoint:
  written TCB fields only `SC` fields off the idle thread, no `YIELD_FROM`, no reply `TCB` word, every object with a
  written liveness word `p`, null or live), **`names_sc`**.
* The shared start: **`RsR`** (record) and **`sched.set_thread_state.restartR`** / **`tcb.restart_caller.restartR`**
  (the restart of the current thread after the stall, on `SysL ∧ SymL` through MdbLiveX's `SysL.df`; no TCB as the
  switch candidate, QueueDecTcb's `Stalled.restart` argument), `RsR.namedT` / `RsR.namedS`,
  **`smp.remote_tcb_stall.stS`**.
* Steps: **`sched.suspend.dm`** (QueueFoot8T's `K8.sched.suspend.blk` for the footprint, MdbLiveT's
  `sched.suspend.lv`; `LvM t` by `NzX.ofLvK` / `LvM.ofNzXL`; `YieldS` by `YieldS.cut`, `DbgS` by `DbgS.lv`),
  **`notification.unbind_notification.dm`** (`K8.notification.unbind_notification.blkF`, MdbLiveT's
  `unbind_notification.lv`; the bound notification names `t` back, so it was live); the SC unbinding steps
  **`schedcontext.unbind_tcb.dm`** / **`.unbind_all_tcbs.dm`** (**`DM.ofTcbX`**: the bound thread names `p` back,
  `TSc`), **`.unbind_ntfn.dm`** (the bound notification names `p` back), **`.unbind_reply.dm`** (the reply stacks by
  MdbLiveF's new **`ScRV.vr`**, `ScFinV.vr`'s proof moved).
* Tops: **`tcb.decode.suspendL`** / **`syscall.decode_invocation.suspend_sysL`** (TCB Suspend: the stall, the
  restart, `suspend`), **`tcb.decode.unbindNL`** / **`syscall.decode_invocation.unbindN_sysL`** (TCB
  UnbindNotification), **`schedcontext.decode.unbindL`** / **`syscall.decode_invocation.scUnbind_sysL`**
  (SchedContext UnbindObject — `unbind_ntfn` or `unbind_tcb` — and Unbind — `unbind_all_tcbs`, `unbind_ntfn`,
  `unbind_reply`); **`DecArmL`** / **`syscall.decode_invocation.armL`** moved here from MdbLiveX with these arms.
  (gen 109) Both moved on to MdbRegRL (downstream: its ReadRegisters arm uses this module's `RsR` and
  `sched.suspend.dm`).
  (gen 106) MdbPacL's TCB SetPACKeys arm (`pac_sysL`) added to both.
  (gen 107) MdbRegL's TCB SetFlags arm (`flags_sysL`) added to both.
  (gen 108) **`schedcontext.decode.consumedL`** / **`syscall.decode_invocation.scConsumed_sysL`** (SC Consumed: the
  stall, `RsR`, `set_consumed` as a `DM p` step by `DM.ofLv` with no liveness word, the `RUNNING` write by `SysL.df`)
  and MdbVcRdL's VCPU ReadReg arm (`vcRead_sysL`) added to both; MdbFpuL's TCB ReadFPU arm (`readFpu_sysL`) too.

(gen 116) **`DMD`** (`DM` with the debug-list words in the footprint, `K8.FootD`: an SC donation's `migrate_tcb`),
**`DM.toDMD`**, **`DMD.trans`**, **`dbgw_hw`**, **`SysL.dfMD`** (a `DMD p` step keeps `SysL ∧ SymL`; `SysL.dfM`'s proof
moved there, `SysL.dfM` its corollary, statement unchanged) — for MdbSigL's Notification send.

(gen 141) **`DmW`** (a `DM`-family arm's exact footprint: `DfW` ∪ `K8.KW … H.scs H.scBits (EH H)` at the decode's
start), `DmW.ofDF` / `ofDM` / `trans`, **`DmPost`** (`SysL ∧ SymL`, `BlkOK` at the end, the `DmW` frame);
`sched.set_thread_state.restartRK` / `tcb.restart_caller.restartRK` (`restartR` with its `DF` step),
`notification.unbind_notification.dmK` (with the end's `BlkOK`), and **`tcb.decode.unbindNLK`**,
**`schedcontext.decode.unbindLK`**, **`schedcontext.decode.consumedLK`** (posting `DmPost`; Consumed's final
`RUNNING` write by QueueInvAll's `running_bxi`): the bodies of `restartR`, `restart_caller.restartR`,
`unbind_notification.dm`, `unbindNL`, `unbindL`, `consumedL`, moved; the old lemmas their projections, statements
unchanged (MdbArmDm's `ArmQI` tops).

Named premises: none. **Case fact (reported, ruling item 3):** **`hrv`** — the Suspend target runs no VCPU
(`L.mem s (runVcpuA t) = 0`, QueueFinal's / MdbLiveT's `sched.suspend` precondition; `vcpu::cancel_run`'s arm is
not covered). `hna` is not needed (the restart leaves no TCB as the switch candidate, QueueDecTcb's
`Stalled.restart`). **State-free placement (as MdbSysZ's / MdbLiveK's tops):** `ScApart H.scs H.scBits OS`
(QueueSlotTyEp; delivered with `SlotTy` by the [J] `SlotTyEnt*` entry facts) — `suspend` writes SC words.
-/
import Fl4ProofsA64.P1.MdbLiveX
import Fl4ProofsA64.P1.MdbPacL
import Fl4ProofsA64.P1.MdbRegL
import Fl4ProofsA64.P1.MdbVcRdL
import Fl4ProofsA64.P1.MdbFpuL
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

/-! ## The frame with the debug lists -/

/-- **A liveness-dropping step with debug-list words** (gen 116; `DM` over `K8.FootD`). -/
structure DMD (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (p : U64) (s s' : S) : Prop where
  w : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s'
  lv : LvM st H Cs p s s'
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'

theorem DM.toDMD {p : U64} {s s' : S} (d : DM st H Cs p s s') : DMD st H Cs p s s' :=
  ⟨K8.Foot.d d.w, d.lv, d.idle, d.isc, d.vr, d.sym⟩

theorem DMD.trans {p : U64} {s1 s2 s3 : S} (d1 : DMD st H Cs p s1 s2) (d2 : DMD st H Cs p s2 s3) :
    DMD st H Cs p s1 s3 :=
  ⟨K8.FootD.trans d1.w d2.w,
    d1.lv.trans d2.lv, d2.idle.trans d1.idle, d2.isc.trans d1.isc, d2.vr, d2.sym⟩

/-- A debug-list word is an `HW` word (a TCB field or a node word). -/
theorem dbgw_hw {T Ω Sg Scs Vc Ub : Set U64} {Z : U64 → Nat} {Hh : Heap} {s : S} {b : U64}
    (h : DbgW st T Cs s b) : HW st T Cs Ω Sg Scs Z Hh Vc Ub (L.ksb s) b := by
  rcases h with ⟨y, hy, rfl | rfl⟩ | ⟨c, hc, rfl⟩
  · exact Or.inl ⟨y, hy, 3576#u64, by simp, rfl⟩
  · exact Or.inl ⟨y, hy, 3584#u64, by simp, rfl⟩
  · exact Or.inr (Or.inl ⟨c, hc, layout.node.DEBUG_TCBS, by rw [debug_val]; omega, s, rfl, rfl⟩)

set_option maxHeartbeats 1000000 in
/-- (gen 121) `SysL.dfMDX` from the placement alone (`HeapOK`, `OSOK`; its proof, moved): the start state need not
carry `SysPlace`'s `SlotTy` (`send_ipc`'s tail starts after the transfer's cap insert). -/
theorem SysL.dfMDO {Xq : Set U64} {p : U64} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hB : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hSA : ScApart H.scs H.scBits OS) (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (B : SysL st H Cs OS ia ie s) (d : DMD st H Cs p s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB
  obtain ⟨Q, R, q⟩ := h.1
  have hSg := h.2.2.2.2
  have k : OSKeep st OS s s' :=
    OSKeep.of_kwd7 hO q hSg.sub hSA (fun _ he => he) (K8.FootD.to7 d.w)
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) hH hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (hw.elim kw8_hw dbgw_hw) y0 hy0 p b i hc) u,
      CoverA.keepO hC k d.w.1⟩, ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  refine ⟨⟨sys', LiveNamed.transfer B.ln (fun q k' hq hl _ => ?_) (NamesKept.keepO k), d.vr,
    B.ly.of_ub d.w.1 d.idle d.isc u, B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv d.idle d.isc,
    B.sc.keepO k, CtOff.ks d.w.1 (CapInv.keepO B.ct k), FrOff.ks d.w.1 (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, B.ipc.keep (IbK.of_footDX h d.w)⟩, d.sym⟩
  by_cases e : q = p
  · subst e
    obtain ⟨x, hx, hn⟩ := hp k' hq
    exact Or.inr ⟨x, hx, by rw [k.capA hx]; exact hn⟩
  · exact Or.inl ⟨hq, d.lv q e hl⟩

set_option maxHeartbeats 1000000 in
/-- (gen 120) `SysL.dfMD` from a `BlkOKX` state (its proof, moved). -/
theorem SysL.dfMDX {Xq : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64}
    {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hSA : ScApart H.scs H.scBits OS) (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (B : SysL st H Cs OS ia ie s) (d : DMD st H Cs p s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfMDO P.heap P.os hB hSA hp B d

set_option maxHeartbeats 1000000 in
/-- **A `DMD p` step keeps `SysL ∧ SymL`** (gen 116; `SysL.dfM` over `K8.FootD`, `SysL.dfM` its corollary). -/
theorem SysL.dfMD {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64}
    {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS) (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (B : SysL st H Cs OS ia ie s) (d : DMD st H Cs p s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfMDX P hB.blk hSA hp B d

set_option maxHeartbeats 1000000 in
/-- **A `DM p` step keeps `SysL ∧ SymL`** (module docstring). -/
theorem SysL.dfM {Ac : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64}
    {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS) (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (B : SysL st H Cs OS ia ie s) (d : DM st H Cs p s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfMD P hB hSA hp B d.toDMD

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

/-! ## (gen 141) The `DM`-family arms' exact footprint -/

/-- **The words a `DM`-family arm writes** (gen 141): `DfW` words (the stall, the restart, the final `RUNNING`
write) or `K8.KW` words with the heap's SCs and endpoints (the `DM` steps), at the decode's start `s0` (both depend on
the state only through the block's base). -/
def DmW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s0 : S) (b : U64) : Prop :=
  DfW st H.tcbs Cs H.frame H.scBits ∅ s0 b ∨ K8.KW st H.tcbs Cs H.frame H.scs H.scBits (EH H) s0 b

theorem DmW.ofDF {c : U64} {s s' : S} (d : DF st H Cs c ∅ s s') : WritesIn st s s' (DmW st H Cs s) :=
  d.w.mono fun _ h => Or.inl h

theorem DmW.ofDM {p : U64} {s s' : S} (d : DM st H Cs p s s') : WritesIn st s s' (DmW st H Cs s) :=
  WritesIn.mono d.w fun _ h => Or.inr h

theorem DmW.trans {s1 s2 s3 : S} (w1 : WritesIn st s1 s2 (DmW st H Cs s1)) (w2 : WritesIn st s2 s3 (DmW st H Cs s2)) :
    WritesIn st s1 s3 (DmW st H Cs s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id fun h => h.imp (DfW.ksb w1.1) (K8.KW.ksb w1.1)

/-- **A `DM`-family arm's post** (gen 141): `SysL ∧ SymL`, `BlkOK` at the end, the `DmW` frame from the decode's
start `s` (a definition, so the arms' tactic steps leave it as stated). -/
def DmPost (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s s' : S) : Prop :=
  (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ WritesIn st s s' (DmW st H Cs s)

theorem DmPost.mk' {s s' : S} (x : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (b : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (w : WritesIn st s s' (DmW st H Cs s)) : DmPost st H Cs OS ia ie Ac s s' := ⟨x, b, w⟩

theorem DmPost.sys {s s' : S} (h : DmPost st H Cs OS ia ie Ac s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := h.1

theorem DmPost.blk {s s' : S} (h : DmPost st H Cs OS ia ie Ac s s') :
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := h.2.1

theorem DmPost.w {s s' : S} (h : DmPost st H Cs OS ia ie Ac s s') : WritesIn st s s' (DmW st H Cs s) := h.2.2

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

/-- An SC cap names its SC. -/
theorem names_sc {p b : U64} {z : Nat} : NamesA (.SchedContext p b) p (.sc z) := by
  refine ⟨⟨physA_sc p b, rfl, rfl⟩, by rw [ptrA_sc], ?_, by simp [kindA], by simp [KMatchA, kindA]⟩
  rw [ptrA_sc]; have := Nat.one_le_two_pow (n := (HKind.sc z).bits); omega

/-- Two `DM p` steps. -/
theorem DM.trans {p : U64} {s1 s2 s3 : S} (d1 : DM st H Cs p s1 s2) (d2 : DM st H Cs p s2 s3) :
    DM st H Cs p s1 s3 :=
  ⟨K8.Foot.trans d1.w d2.w, d1.lv.trans d2.lv,
    d2.idle.trans d1.idle, d2.isc.trans d1.isc, d2.vr, d2.sym⟩

set_option maxHeartbeats 1000000 in
/-- (gen 120) `DM.ofLv` from a `BlkOKX` state (its proof, moved). -/
theorem DM.ofLvX {Xq : Set U64} {X : LvX} {p : U64} {s s' : S}
    (h : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR' : ValidReplies st H s')
    (f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s') (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns X s s')
    (hT : ∀ y k, X.t y k → k = 3464 ∧ y ≠ L.idleW s ∧ (y = p ∨ y = 0#u64 ∨ LiveQ st H Cs s y))
    (hC : ∀ c k, X.c c k → k ≠ 56 ∧ (c = p ∨ c = 0#u64 ∨ LiveQ st H Cs s c))
    (hN : ∀ n k, X.n n k → n = p ∨ n = 0#u64 ∨ LiveQ st H Cs s n) (hR : ∀ r k, X.r r k → k ≠ 0) :
    DM st H Cs p s s' := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have Y' : YieldS st H.tcbs H.scs s' := Y.yld.lv hX.2.2.yt g (fun y k hk => by rw [(hT y k hk).1]; decide)
    (fun c k hk => (hC c k hk).1)
  have D' := Y.dbg.lv hz g fun y k hk => by rw [(hT y k hk).1]; decide
  have Ys : SymL st H Cs s' := ⟨D', Y'⟩
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s' :=
    LvK.ofLv g (fun y k e => (hT y k e).2.2) (fun c k e => (hC c k e).2) hN (fun r e => absurd rfl (hR r 0 e))
  have M := EpM.ofK (ep_kept_kwdX h (K8.Foot.d f))
  refine ⟨WritesIn.mono f fun _ hb => kw8_es hb, LvM.ofNzXL (NzX.ofLvK K (fun e he _ => M.1 e he)
    (fun n hn _ => M.2 n hn)) Y Ys hz h0, g.idle, ?_, VR', Ys⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => (hT _ _ e).2.1 rfl

set_option maxHeartbeats 1000000 in
/-- **A `DM p` step from an exact liveness frame**: a `K8` footprint with no endpoint, the written TCB fields only `SC`
fields (off the idle thread), no SC `YIELD_FROM`, no reply `TCB` word, and every object with a written liveness word
`p`, null or live. -/
theorem DM.ofLv {X : LvX} {p : U64} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR' : ValidReplies st H s')
    (f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s') (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns X s s')
    (hT : ∀ y k, X.t y k → k = 3464 ∧ y ≠ L.idleW s ∧ (y = p ∨ y = 0#u64 ∨ LiveQ st H Cs s y))
    (hC : ∀ c k, X.c c k → k ≠ 56 ∧ (c = p ∨ c = 0#u64 ∨ LiveQ st H Cs s c))
    (hN : ∀ n k, X.n n k → n = p ∨ n = 0#u64 ∨ LiveQ st H Cs s n) (hR : ∀ r k, X.r r k → k ≠ 0) :
    DM st H Cs p s s' :=
  DM.ofLvX h h0 Y VR' f g hT hC hN hR

/-! ## The steps -/

section steps
variable {A : Type _} {ar : machine.Arch A}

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
/-- (gen 141) **`unbind_notification t` is a `DM t` step, with `BlkOK` at its end** (the body of `.dm`, moved). -/
theorem notification.unbind_notification.dmK {s : S} (t : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    notification.unbind_notification st s t ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ DM st H Cs t s s' ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (K8.notification.unbind_notification.blkF s t h ht)
    (notification.unbind_notification.lv C t ht (hX.2.2.bnd t ht))) ?_
  rintro s' ⟨⟨h', f, -⟩, g, -⟩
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
  refine ⟨h', WritesIn.mono f fun _ hb => kw8_es hb,
    LvM.ofNzXL (NzX.ofLvK K (fun e he _ => M.1 e he) (fun n hn _ => M.2 n hn)) Y Ys hz h0, g.idle, ?_, V', Ys⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at e

/-- **`unbind_notification t` is a `DM t` step** (module docstring; gen 141: `dmK`'s projection). -/
theorem notification.unbind_notification.dm {s : S} (t : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    notification.unbind_notification st s t ⦃ s' => DM st H Cs t s s' ⦄ :=
  WP.spec_mono (notification.unbind_notification.dmK t h ht h0 VR Y) fun _ h => h.2

end steps

/-! ## The SC unbinding steps -/

section scsteps
variable {A : Type _} {ar : machine.Arch A}

/-- The liveness words `unbind_tcb p` / `unbind_all_tcbs p` write: the bound thread (it names `p` back, `TSc`) and `p`. -/
theorem DM.ofTcbX {p : U64} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (hp : p ∈ H.scs) (hp0 : p ≠ 0#u64) (hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p))
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) (f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s')
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns ((LvX.tc (L.mem s (scTcbA p)) 3464).u (LvX.sc p 24)) s s') :
    DM st H Cs p s s' := by
  have hX := h.2.2.1
  have hI0 : L.idleW s ≠ 0#u64 := ne0_of_heap h0 (h.1.choose_spec.choose_spec.idleT)
  refine DM.ofLv h h0 Y (ValidReplies.lv VR hX.2.1 g ?_ ?_ (BorK.of_lv g ?_)) f g ?_ ?_ ?_ ?_
  · intro c k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
    rcases hk with hk | ⟨-, rfl⟩
    · exact hk.elim
    · decide
  · intro r k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro y k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
    rcases hk with ⟨-, rfl⟩ | hk
    · decide
    · exact hk.elim
  · intro y k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
    rcases hk with ⟨rfl, rfl⟩ | hk
    · refine ⟨rfl, ?_, ?_⟩
      · intro e
        by_cases t0 : L.mem s (scTcbA p) = 0#u64
        · exact hI0 (e.symm.trans t0)
        · exact hidle t0 e.symm
      by_cases t0 : L.mem s (scTcbA p) = 0#u64
      · exact Or.inr (Or.inl t0)
      have ht : L.mem s (scTcbA p) ∈ H.tcbs := hX.2.2.yt.1 p hp t0
      have b := hX.2.2.tsc p hp hp0 t0
      exact Or.inr (Or.inr (LiveQ.tcb ht (Or.inr (Or.inl (by rw [b]; exact hp0)))))
    · exact hk.elim
  · intro c k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
    rcases hk with hk | ⟨rfl, rfl⟩
    · exact hk.elim
    · exact ⟨by decide, Or.inl rfl⟩
  · intro n k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro r k hk; simp only [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim

/-- **`unbind_tcb p` is a `DM p` step** (QueueFoot8's `K8.schedcontext.unbind_tcb.blkR`, MdbLiveF's `.lvv`). -/
theorem schedcontext.unbind_tcb.dm {s : S} (p : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (hp : p ∈ H.scs) (hp0 : p ≠ 0#u64) (hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p))
    (hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p))
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    schedcontext.unbind_tcb st s p ⦃ s' => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      DM st H Cs p s s' ⦄ :=
  WP.spec_mono (WP.spec_and (K8.schedcontext.unbind_tcb.blkR s p h hp hp0 hna hidle)
    (schedcontext.unbind_tcb.lvv s p h hp)) fun _ ⟨⟨h', f, _⟩, g, _⟩ =>
    ⟨h', DM.ofTcbX h h0 hp hp0 hidle VR Y f g⟩

/-- **`unbind_all_tcbs p` is a `DM p` step** (`K8.schedcontext.unbind_all_tcbs.blk`, MdbLiveF's `.lv`). -/
theorem schedcontext.unbind_all_tcbs.dm (hA : P0.ArchTotal ar) {s : S} (a : A) (p : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (hp : p ∈ H.scs) (hp0 : p ≠ 0#u64) (hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p))
    (hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p))
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    schedcontext.unbind_all_tcbs st ar s a p ⦃ s' _ =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ DM st H Cs p s s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (K8.schedcontext.unbind_all_tcbs.blk hA s a p h hp hp0 hna hidle)
    (schedcontext.unbind_all_tcbs.lv hA s a p h hp)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨h', f, -⟩, g⟩ := hh
  exact ⟨h', DM.ofTcbX h h0 hp hp0 hidle VR Y f g⟩

/-- **`unbind_ntfn p` is a `DM p` step** (`K8.schedcontext.unbind_ntfn.blk`, MdbLiveF's `.lv`; the bound notification
names `p` back). -/
theorem schedcontext.unbind_ntfn.dm {s : S} (p : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (hp : p ∈ H.scs) (hp0 : p ≠ 0#u64) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    schedcontext.unbind_ntfn st s p ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ DM st H Cs p s s' ⦄ := by
  have hX := h.2.2.1
  refine WP.spec_mono (WP.spec_and (K8.schedcontext.unbind_ntfn.blk s p h fun _ => hp)
    (schedcontext.unbind_ntfn.lv s p h fun _ => hp)) ?_
  rintro s' ⟨⟨h', f, -⟩, g, -⟩
  refine ⟨h', DM.ofLv h h0 Y (ValidReplies.lv VR hX.2.1 g ?_ ?_ (BorK.of_lv g ?_)) f g ?_ ?_ ?_ ?_⟩
  · intro c k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk
    rcases hk with hk | ⟨-, rfl⟩
    · exact hk.elim
    · decide
  · intro r k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro y k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro y k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro c k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk
    rcases hk with hk | ⟨rfl, rfl⟩
    · exact hk.elim
    · exact ⟨by decide, Or.inl rfl⟩
  · intro n k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk
    rcases hk with ⟨rfl, -⟩ | hk
    · by_cases n0 : L.mem s (scNtfnA p) = 0#u64
      · exact Or.inr (Or.inl n0)
      have hn : L.mem s (scNtfnA p) ∈ H.ntfns := hX.2.2.scn p hp n0
      have b := hX.2.2.bs.sn p hp hp0 n0
      exact Or.inr (Or.inr (LiveQ.ntfn hn (Or.inr (Or.inr (by rw [b]; exact hp0)))))
    · exact hk.elim
  · intro r k hk; simp only [LvX.u, LvX.nt, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim

/-- **`unbind_reply p` is a `DM p` step** (`K8.schedcontext.unbind_reply.blk`, MdbLiveF's `.lv`; the reply stacks by
MdbLiveF's `ScRV.vr`). -/
theorem schedcontext.unbind_reply.dm {s : S} (p : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (hp : p ∈ H.scs) (hp0 : p ≠ 0#u64) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    schedcontext.unbind_reply st s p ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ DM st H Cs p s s' ⦄ := by
  have hX := h.2.2.1
  refine WP.spec_mono (WP.spec_and (K8.schedcontext.unbind_reply.blk s p p h (fun _ => hp) hp)
    (schedcontext.unbind_reply.lv s p h fun _ => hp)) ?_
  rintro s' ⟨⟨h', f, -, r'⟩, g, w'⟩
  have le : ((LvX.rp (L.mem s (scReplyA p)) 16).u (LvX.sc p 32)).le (FinScX st p s) :=
    ⟨fun _ _ e => Or.inl (Or.inl (Or.inl (Or.inr e))), fun _ _ e => Or.inl (Or.inl (Or.inl (Or.inr e))),
      fun _ _ e => Or.inl (Or.inl (Or.inl (Or.inr e))), fun _ _ e => Or.inl (Or.inl (Or.inl (Or.inr e)))⟩
  refine ⟨h', DM.ofLv h h0 Y (ScRV.vr ⟨g.mono le, r' hp0, w' hp0⟩ VR hX.2.1 h0 hp) f g ?_ ?_ ?_ ?_⟩
  · intro y k hk; simp only [LvX.u, LvX.rp, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro c k hk; simp only [LvX.u, LvX.rp, LvX.sc, LvX.none] at hk
    rcases hk with hk | ⟨rfl, rfl⟩
    · exact hk.elim
    · exact ⟨by decide, Or.inl rfl⟩
  · intro n k hk; simp only [LvX.u, LvX.rp, LvX.sc, LvX.none] at hk; exact (hk.elim id id).elim
  · intro r k hk; simp only [LvX.u, LvX.rp, LvX.sc, LvX.none] at hk
    rcases hk with ⟨-, rfl⟩ | hk
    · decide
    · exact hk.elim

end scsteps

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

/-- **After the stall and the caller's restart** (the shared start of the arms here, on `SysL ∧ SymL`): `SysL ∧ SymL`,
the slot placement, `BlkOK`, no TCB as the switch candidate, every `RUN_VCPU` word and the invoked slot kept, the
liveness frame `tc (curW s) 3328`. -/
structure RsR (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Rp Nt : Set U64)
    (Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s s2 : S) : Prop where
  sys : SysL st H Cs OS ia ie s2
  sym : SymL st H Cs s2
  pl : SysPlace st H Cs H.frame Rp Nt OS s2 extra slot
  blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2
  na : ∀ y ∈ H.tcbs, L.actionW s2 ≠ y
  rv : ∀ y ∈ H.tcbs, L.mem s2 (runVcpuA y) = L.mem s (runVcpuA y)
  cap : obj.Slot.cap st slot s2 = obj.Slot.cap st slot s
  lv : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc (L.curW s) 3328) s s2

set_option maxHeartbeats 1000000 in
/-- (gen 141) `restartR` with its `DF` step from the decode's start (the body of `restartR`, moved). -/
theorem sched.set_thread_state.restartRK {s s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {Rp Nt : Set U64} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART ⦃ s2 => RsR st H Cs OS ia ie Rp Nt Ac extra slot s s2 ∧
      DF st H Cs (L.curW s) ∅ s s2 ⦄ := by
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct
    (runnable_ok run1).1 (runnable_ok run1).2) (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)) ?_
  rintro s2 ⟨⟨h2, -, -, k2⟩, -, fw2, l2⟩
  have d2 : DF st H Cs (L.curW s) ∅ s s2 := d1.trans (DF.ofKL fw2 l2 (tc_le _ _))
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  obtain ⟨B2, Y2⟩ := SysL.df P D.bxi D.run hKo B Y d2
  have k := DF.osk P D.bxi hKo d2
  refine ⟨⟨B2, Y2, P.keepO k d2.w.1, h2, fun y hy e => ?_, fun y hy => ?_, by rw [capA_eq, capA_eq, k.capA P.src],
    d2.lv⟩, d2⟩
  · rcases k2.act with e' | e'
    · rw [e', h1.act, D.act] at e; exact notT_small hT (by simp) (e ▸ hy)
    · rw [e'] at e; exact notT_small hT (by simp) (e ▸ hy)
  · unfold runVcpuA
    rw [k2.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)]
    exact h1.fld y hy 3672#u64 (by simp) (by simp)

/-- The restart of the current thread after the stall keeps `SysL ∧ SymL` (`RsR`; gen 141: `restartRK`'s
projection). -/
theorem sched.set_thread_state.restartR {s s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {Rp Nt : Set U64} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART ⦃ s2 => RsR st H Cs OS ia ie Rp Nt Ac extra slot s s2 ⦄ :=
  WP.spec_mono (sched.set_thread_state.restartRK D P B Y h1 d1) fun _ h => h.1

/-- (gen 141) The caller's restart after the stall with its `DF` step (`restartRK`). -/
theorem tcb.restart_caller.restartRK {s s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {Rp Nt : Set U64} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    tcb.restart_caller st s1 ⦃ s2 => RsR st H Cs OS ia ie Rp Nt Ac extra slot s s2 ∧
      DF st H Cs (L.curW s) ∅ s s2 ⦄ := by
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
  subst e
  exact sched.set_thread_state.restartRK D P B Y h1 d1

/-- The caller's restart after the stall (`restart_caller` = `cur_thread` and `restartR`; gen 141: `restartRK`'s
projection). -/
theorem tcb.restart_caller.restartR {s s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {Rp Nt : Set U64} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    tcb.restart_caller st s1 ⦃ s2 => RsR st H Cs OS ia ie Rp Nt Ac extra slot s s2 ⦄ :=
  WP.spec_mono (tcb.restart_caller.restartRK D P B Y h1 d1) fun _ h => h.1

/-- The invoked `Thread t` slot names `t` at an `RsR` state. -/
theorem RsR.namedT {s s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} {Rp Nt : Set U64}
    (R : RsR st H Cs OS ia ie Rp Nt Ac extra slot s s2) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (ht : t ∈ H.tcbs) : ∀ k, H t = some k → ∃ x ∈ OS, NamesA (capA st s2 x) t k := fun k hk => by
  have e : k = .tcb := by rw [show H t = some .tcb from ht] at hk; exact (Option.some.inj hk).symm
  subst e
  refine ⟨slot, R.pl.src, ?_⟩
  rw [okinj ((capA_eq s2 slot).symm.trans (R.cap.trans hcap))]
  exact names_thread

/-- The invoked `SchedContext p` slot names `p` at an `RsR` state. -/
theorem RsR.namedS {s s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p b : U64} {Rp Nt : Set U64}
    (R : RsR st H Cs OS ia ie Rp Nt Ac extra slot s s2) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (hp : p ∈ H.scs) : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s2 x) p k := fun k hk => by
  obtain ⟨z, hz⟩ := hp
  rw [hz] at hk
  cases hk
  refine ⟨slot, R.pl.src, ?_⟩
  rw [okinj ((capA_eq s2 slot).symm.trans (R.cap.trans hcap))]
  exact names_sc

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
  refine WP.spec_bind (tcb.restart_caller.restartR D P B Y h1 d1) fun s2 R => ?_
  refine WP.spec_bind (sched.suspend.dm a1 t R.blk ht B.ly.h0 R.sys.vr R.sym (R.na t ht) ((R.rv t ht).trans hrv)) ?_
  rintro ⟨s3, a3⟩ d3
  exact (WP.spec_ok _).2 (SysL.dfM R.pl R.blk.bxi hSA (R.namedT hcap ht) R.sys d3)

set_option maxHeartbeats 2000000 in
/-- (gen 141) **TCB UnbindNotification with the end's `BlkOK` and the exact frame** (`DmW`; the body of
`unbindNL`, moved). -/
theorem tcb.decode.unbindNLK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBUnbindNotification) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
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
    exact (WP.spec_ok _).2 (DmPost.mk'
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
      h1.bxi.blk (DmW.ofDF d1))
  refine WP.spec_bind (tcb.restart_caller.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
  refine WP.spec_bind (notification.unbind_notification.dmK t R.blk ht B.ly.h0 R.sys.vr R.sym) fun s3 ⟨h3, d3⟩ => ?_
  exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfM R.pl R.blk.bxi hSA (R.namedT hcap ht) R.sys d3)
    h3 (DmW.trans (DmW.ofDF d2) (DmW.ofDM d3)))

/-- **TCB UnbindNotification keeps `SysL ∧ SymL`** (module docstring; gen 141: `unbindNLK`'s projection). -/
theorem tcb.decode.unbindNL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBUnbindNotification) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.unbindNLK hA D P B Y hSA hcap hl) fun _ h => h.sys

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

set_option maxHeartbeats 4000000 in
/-- **SchedContext UnbindObject / Unbind keep `SysL ∧ SymL`** (module docstring): the stall of the SC's thread if
any, the restart, then `unbind_ntfn` or `unbind_tcb` (UnbindObject), or `unbind_all_tcbs`, `unbind_ntfn`,
`unbind_reply` (Unbind); the errors at the stalled state. -/
theorem schedcontext.decode.unbindLK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl p b : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨hp, hp0, hpi⟩ := D.cap.2.2 p b rfl
  have h0 := B.ly.h0
  have oT : LvSO layout.sc.TCB.val := by unfold LvSO; simp [layout.sc.TCB]
  unfold schedcontext.decode
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1) ?_ ?_
  · split
    · refine WP.spec_mono (smp.remote_tcb_stall.stS hA a i D.bxi) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      exact hh
    · exact (WP.spec_ok _).2 ⟨⟨D.bxi, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, WritesIn.refl _ _⟩, DF.refl _⟩
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
    DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
      h1.bxi.blk (DmW.ofDF d1)
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
  subst ect'
  iterate 2
    refine spec_ite (fun hc => ?_) fun _ => ?_
    · exfalso
      rcases hl with rfl | rfl <;> exact absurd hc (lbl_ne_of_val (by
        simp [fl4_abi.label.SchedContextUnbindObject, fl4_abi.label.SchedContextUnbind,
          fl4_abi.label.SchedContextConsumed, fl4_abi.label.SchedContextBind]))
  refine spec_ite (fun hU => ?_) fun hU => ?_
  · -- UnbindObject
    refine WP.spec_bind (P0.schedcontext.extra_cap.p0 st s1 extra 0#usize hS) fun o _ => ?_
    rcases o with _ | c
    · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 E1
    cases c
    all_goals first
      | (simp only [error.invalid_cap, bind_ok]; exact (WP.spec_ok _).2 E1)
      | skip
    case Notification n _ _ _ =>
      dsimp only
      refine WP.spec_bind (obj.Sc.ntfn.val s1 p) fun j _ => ?_
      split
      · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 E1
      refine WP.spec_bind (sched.set_thread_state.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
      refine WP.spec_bind (schedcontext.unbind_ntfn.dm p R.blk h0 hp hp0 R.sys.vr R.sym) fun s3 ⟨h3, d3⟩ => ?_
      exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfM R.pl R.blk.bxi hSA (R.namedS hcap hp) R.sys d3)
        h3 (DmW.trans (DmW.ofDF d2) (DmW.ofDM d3)))
    case Thread q =>
      dsimp only
      refine WP.spec_bind (obj.Sc.tcb.spec s1 p) fun j _ => ?_
      split
      · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 E1
      split
      · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 E1
      refine WP.spec_bind (sched.set_thread_state.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
      have et2 : L.mem s2 (scTcbA p) = L.mem s (scTcbA p) := R.lv.c p hp _ oT fun e => False.elim e
      have ei2 : L.idleW s2 = L.idleW s := R.lv.idle
      refine WP.spec_bind (schedcontext.unbind_tcb.dm p R.blk h0 hp hp0
        (fun t0 => R.na _ (R.blk.2.2.1.2.2.yt.1 p hp t0)) (fun _ e => hpi ((et2.symm.trans e.symm).trans ei2))
        R.sys.vr R.sym) fun s3 ⟨h3, d3⟩ => ?_
      exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfM R.pl R.blk.bxi hSA (R.namedS hcap hp) R.sys d3)
        h3 (DmW.trans (DmW.ofDF d2) (DmW.ofDM d3)))
  · -- Unbind
    refine spec_ite (fun _ => ?_) fun hc => absurd (hl.resolve_left hU) hc
    refine WP.spec_bind (obj.Sc.tcb.spec s1 p) fun j _ => ?_
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (sched.set_thread_state.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
    have et2 : L.mem s2 (scTcbA p) = L.mem s (scTcbA p) := R.lv.c p hp _ oT fun e => False.elim e
    have ei2 : L.idleW s2 = L.idleW s := R.lv.idle
    refine WP.spec_bind (schedcontext.unbind_all_tcbs.dm hA a1 p R.blk h0 hp hp0
      (fun t0 => R.na _ (R.blk.2.2.1.2.2.yt.1 p hp t0)) (fun _ e => hpi ((et2.symm.trans e.symm).trans ei2))
      R.sys.vr R.sym) ?_
    rintro ⟨s3, a3⟩ hh
    simp only [WP.uncurry'_pair] at hh
    try simp only [uncurry_apply_pair]
    obtain ⟨h3, d3⟩ := hh
    refine WP.spec_bind (schedcontext.unbind_ntfn.dm p h3 h0 hp hp0 d3.vr d3.sym) fun s4 ⟨h4, d4⟩ => ?_
    refine WP.spec_bind (schedcontext.unbind_reply.dm p h4 h0 hp hp0 d4.vr d4.sym) fun s5 ⟨h5, d5⟩ => ?_
    exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfM R.pl R.blk.bxi hSA (R.namedS hcap hp) R.sys ((d3.trans d4).trans d5))
      h5 (DmW.trans (DmW.ofDF d2) (DmW.ofDM ((d3.trans d4).trans d5))))

/-- **SchedContext UnbindObject / Unbind keep `SysL ∧ SymL`** (module docstring; gen 141: `unbindLK`'s
projection). -/
theorem schedcontext.decode.unbindL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl p b : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ :=
  WP.spec_mono (schedcontext.decode.unbindLK hA D P B Y hSA hcap hl) fun _ h => h.sys

/-- **The SchedContext arm of `decode_invocation` at UnbindObject / Unbind keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.scUnbind_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (schedcontext.decode.unbindL hA D P B Y hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

set_option maxHeartbeats 4000000 in
/-- (gen 108) **SchedContext Consumed keeps `SysL ∧ SymL`** (module docstring): the stall of the SC's thread if any,
the restart (`RsR`), `set_consumed` (the SC's `CONSUMED` word and message registers — a `DM p` step by `DM.ofLv`, no
liveness word; `SysL.dfM`), then the final `RUNNING` write (a `DF` step at the post state, `SysL.df`). -/
theorem schedcontext.decode.consumedLK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl p b : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (hl : lbl = fl4_abi.label.SchedContextConsumed) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
  obtain ⟨hp, -, -⟩ := D.cap.2.2 p b rfl
  have h0 := B.ly.h0
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold schedcontext.decode
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1) ?_ ?_
  · split
    · refine WP.spec_mono (smp.remote_tcb_stall.stS hA a i D.bxi) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      exact hh
    · exact (WP.spec_ok _).2 ⟨⟨D.bxi, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, WritesIn.refl _ _⟩, DF.refl _⟩
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
  subst ect'
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartRK D P B Y h1 d1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) ?_
  rintro s2 ⟨⟨R, d2⟩, -, -, e2, k2⟩
  have ec2 : L.curW s2 = L.curW s := (KeepT.curW k2).trans h1.cur
  have hX := R.blk.2.2.1
  refine WP.spec_bind (WP.spec_and
    (K8.schedcontext.set_consumed.blkS hA s2 a1 p (L.curW s) p call R.blk hp hct hp)
    (schedcontext.set_consumed.lv hA s2 a1 p (L.curW s) call (LvC.of_blk R.blk) hp hct)) ?_
  rintro s3 ⟨⟨h3, f3, n3, -⟩, g3⟩
  have d3 : DM st H Cs p s2 s3 :=
    DM.ofLv R.blk h0 R.sym (ValidReplies.lv R.sys.vr hX.2.1 g3 (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
      (BorK.of_lv g3 fun _ _ hk => hk.elim)) f3 g3 (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
      (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
  obtain ⟨B3, Y3⟩ := SysL.dfM R.pl R.blk.bxi hSA (R.namedS hcap hp) R.sys d3
  have k3 : OSKeep st OS s2 s3 := by
    obtain ⟨Q, Rq, q⟩ := R.blk.1
    exact OSKeep.of_kw7 R.pl.os q R.blk.2.2.2.2.sub hSA (fun _ he => he)
      (WritesIn.mono d3.w fun _ hb => K8.KW.to7 hb)
  have P3 := R.pl.keepO k3 g3.ksb
  have ec3 : L.curW s3 = L.curW s := n3.2.2.trans ec2
  have e3 : L.mem s3 (stA (L.curW s)) = sched.TS_RESTART := by
    rw [stA_eq, g3.t _ hct 3328#u64 (by unfold LvO; simp) (fun e => False.elim e), ← stA_eq, e2]
  have run3 : Runnable (L.mem s3 (stA (L.curW s3))) := by
    rw [ec3, e3]
    exact Or.inr (Or.inl rfl)
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfA s3 (L.curW s) _ h3 hct)
    (sched.set_thread_state.running_bxi h3.bxi hct e3)) fun s4 ⟨⟨f4, l4⟩, h4⟩ => ?_
  have d4 : DF st H Cs (L.curW s3) ∅ s3 s4 := by rw [ec3]; exact DF.ofKL f4 l4 (tc_le _ _)
  exact (WP.spec_ok _).2 (DmPost.mk'
    (SysL.df (Ko := ∅) P3 h3.bxi run3 (fun _ h => absurd h (Set.notMem_empty _)) B3 Y3 d4)
    h4.blk (DmW.trans (DmW.trans (DmW.ofDF d2) (DmW.ofDM d3)) (DmW.ofDF d4)))

/-- (gen 108) **SchedContext Consumed keeps `SysL ∧ SymL`** (gen 141: `consumedLK`'s projection). -/
theorem schedcontext.decode.consumedL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl p b : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (hl : lbl = fl4_abi.label.SchedContextConsumed) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ :=
  WP.spec_mono (schedcontext.decode.consumedLK hA D P B Y hSA hcap hl) fun _ h => h.sys

/-- (gen 108) **The SchedContext arm of `decode_invocation` at Consumed keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.scConsumed_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextConsumed)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (schedcontext.decode.consumedL hA D P B Y hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d


end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
