/-
P1 (aarch64, gen 92): **the decode arms that write no cap slot keep `SysL ∧ SymL`** (Architect ruling of
2026-11-28 23:30Z, item 1): one frame record for the whole bundle, the Domain arm of `decode_invocation` and the
rejected caps.

* **`DfW … Ko s0`**: the words a cap-free decode arm writes — QueueFoot8's `K8.KW` with no SC object and no endpoint
  word (TCB fields from offset 224 except the debug and VCPU links, node words other than `DEBUG_TCBS`, `Sg` words),
  and the state-block words `ks + o` for the offsets `o ∈ Ko` (`o < 224`, aligned).
* **`DF H Cs c Ko s s'`** (record): writes in `DfW` and the exact liveness frame `LvF (tc c 3328)` (MdbLiveF: no
  liveness word written but the `STATE` word of `c`). `refl` / `trans`; from a `K8.Foot` step (`DF.ofKL`) or a
  state-block write (`DF.ofKs`).
* **`SysL.df`**: a `DF (curW s)` step from a `BXI` state whose current thread is runnable keeps `SysL ∧ SymL` —
  every `OS` word kept (`kw7_not_os`, and the state-block offsets off the `OS` slots, `hKo`), so MdbST / UtRev /
  ValidUntypedA / CoverA / ZombiesFinal / FrameOK / CoverZ / UtRV / A64Layout by their `keepO` / `of_ub` lemmas;
  `UtZeroA` by `UtZeroA.writes` (every `DfW` word is an `HW` word, MdbNHO's `HW.off`); `KsOffA.of_ub`; the liveness
  words by **`LiveAg.ofLvC`** (the current thread's `STATE` written, it was not `INACTIVE`), `LiveNamed.ag`,
  `ValidReplies.ag` (`BorK.of_eq`: the current thread is not blocked on reply), `SymL.ag` (affinity kept).
* Steps: **`smp.remote_tcb_stall.dfS`** (QueueDecSc's `bxi` frame: node words only), **`sched.set_thread_state.dfR`**
  (the restart: `K8` footprint with no SC, `LvF (tc t 3328)`), **`obj.Tcb.set_domain.kl`**,
  **`sched.set_domain.df`** (QueueKeeps' `set_domain.blkF` with the `K8` footprint and the queue code's `Fr`),
  **`sched.reschedule_required.dfK`**, **`obj.ks_set.dfK`** (one state-block word, in `Ω \ Sg`),
  **`sched.set_dom_sched.df`**.
* Tops: **`domain.decode.df`** (every arm of `domain::decode`: SetSet, ScheduleConfigure, ScheduleSetStart, the
  errors), **`syscall.decode_invocation.domain_sysL`**, **`syscall.decode_invocation.rej_sysL`** (Null, Zombie, an
  Endpoint / Notification cap without send right: no write); **`interrupt.decode_irq_handler.ackDF`** /
  **`syscall.decode_invocation.irqAck_sysL`** (IRQ Ack: the restart, the mask is arch state);
  **`tcb.decode.tlsDF`** / **`syscall.decode_invocation.tls_sysL`** (TCB SetTLSBase: the stall, the restart, the
  `TLS_BASE` register word (`regW_lv`), the reschedule; the label chain by `lbl_ne_of_val`).
* (gen 113) **`SysL.dfT`**: gen 109's `SysL.dfB` (now its corollary, statement unchanged) with `Bw` words that may
  also be TCB `IPC_BUFFER` words (offset 3512), the new `IpcAl` given, the current thread runnable or no liveness word
  written (`LiveAg.ofLv`, `BorK.of_lv`); MdbIpcBuf's `set_ipc_buffer` write and `reschedule_required` step.
* **`DecArmL cap lbl`** and **`syscall.decode_invocation.armL`**: every covered arm in one top (with MdbLiveD's
  `cnode_symL` and MdbLiveS's `untyped_symL`), post `∃ H' OS', SysL ∧ SymL`.

Not covered (gen 92 stop, handoff §96): the arms that make objects live or bind (Endpoint / Notification send, Reply,
TCB Resume / WriteRegisters / CopyRegisters (restart of the target) / SetSchedParams / SetPriority / SetMCPriority /
SetTimeoutEndpoint (`thread_control_sched`) / BindNotification, SchedContext Bind / YieldTo, SchedControl Configure,
VCPU SetTCB); the arms that write cap slots (TCB Configure / SetSpace / SetIPCBuffer / SetEPTRoot / SetHighVSpace,
IRQ Issue / SetIRQHandler / ClearIRQHandler, VSpace ASID control); the arms that kill liveness (TCB Suspend /
UnbindNotification, SchedContext Unbind / UnbindObject: an `LvM` form of `SysL.df`); the arms that write the caller's
IPC buffer (TCB ReadRegisters / SetFlags / GetBreakpoint / ReadFPU, SchedContext Consumed, VCPU ReadReg: a frame-word
class off the RAM free parts); the page-table / VCPU-object writers (VSpace / Ept map and unmap, VCPU WriteReg /
InjectIRQ / AckVPPI); TCB SetPACKeys (a `K8` footprint of `write_pac_keys`' loop).

(gen 140) `sched.set_dom_sched.dfK`, `domain.decode.dfK`, `interrupt.decode_irq_handler.ackDFK`, `tcb.decode.tlsDFK`:
the `DF` lemmas' bodies, moved, with `BlkOK` at the end (for MdbArmDf's `ArmQI` tops); the `DF` lemmas their
projections, statements unchanged.

Named premises: none new. **New case fact (reported): `KsLoApart OS kb`** — no `OS` slot covers a state-block word
`kb + o` with `o < 224` (the low kernel-global words: domain schedule, `DOM_SCHED_START` / `_IDX`, `DOMAIN_TIME`,
`WORK_UNITS`); the companion of QueueZombieV's `WuApart` (offset 40, which it implies) and QueueSlotTyIrq's
`IrqStApart` (offsets 224 … 43232): FL4's state block is a kernel static, never a CNode or TCB (l4v
`valid_global_refs`). (gen 93) Now the field `A64Layout.kslo` of `SysL` (MdbLive); `domain_sysL` / `armL` no longer
take it.
-/
import Fl4ProofsA64.P1.MdbLiveW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The frame -/

/-- **The words a cap-free decode arm writes** (module docstring). -/
def DfW (st : machine.Store S) [L : LawfulStore st] (T Cs Sg : Set U64) (Z : U64 → Nat) (Ko : Set Nat) (s0 : S)
    (b : U64) : Prop :=
  K8.KW st T Cs Sg ∅ Z ∅ s0 b ∨ ∃ o : U64, o.val ∈ Ko ∧ o.val < 224 ∧ o.val % 8 = 0 ∧ b = wa (L.ksb s0) o

theorem DfW.ksb {Ko : Set Nat} {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0) (h : DfW st T Cs Sg Z Ko s1 b) :
    DfW st T Cs Sg Z Ko s0 b := by
  rcases h with h | ⟨o, h1, h2, h3, e⟩
  · exact Or.inl (K8.KW.ksb hk h)
  · exact Or.inr ⟨o, h1, h2, h3, by rw [e, hk]⟩

/-- Every `DfW` word is an `HW` word (MdbNH). -/
theorem DfW.hw {Hh : Heap} {Vc Ub : Set U64} {Ko : Set Nat} {s : S} {b : U64}
    (h : DfW st T Cs Sg Z Ko s b) : HW st T Cs Ω Sg Scs Z Hh Vc Ub (L.ksb s) b := by
  rcases h with (⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | hb | ⟨c, hc, -⟩ | ⟨e, he, -⟩) |
    ⟨o, -, hl, -, rfl⟩
  · exact Or.inl ⟨y, hy, K, hK, rfl⟩
  · exact Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
  · exact absurd hc (Set.notMem_empty c)
  · exact absurd he (Set.notMem_empty e)
  · exact Or.inr (Or.inr (Or.inl ⟨o, by omega, rfl⟩))

/-- **The cap-free decode frame** (module docstring). -/
structure DF (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (c : U64) (Ko : Set Nat)
    (s s' : S) : Prop where
  w : WritesIn st s s' (DfW st H.tcbs Cs H.frame H.scBits Ko s)
  lv : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc c 3328) s s'

theorem tc_le (c : U64) (j : Nat) : (LvX.tc c j).le (LvX.tc c j) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

section df
variable {c : U64} {Ko : Set Nat}

theorem DF.refl (s : S) : DF st H Cs c Ko s s := ⟨WritesIn.refl _ _, LvF.refl _ _⟩

theorem DF.trans {s1 s2 s3 : S} (d1 : DF st H Cs c Ko s1 s2) (d2 : DF st H Cs c Ko s2 s3) :
    DF st H Cs c Ko s1 s3 :=
  ⟨(d1.w.trans d2.w).mono fun b hb => Or.elim hb id fun hb => DfW.ksb d1.w.1 hb,
    (d1.lv.trans d2.lv).mono ⟨fun _ _ h => Or.elim h id id, fun _ _ h => Or.elim h id id,
      fun _ _ h => Or.elim h id id, fun _ _ h => Or.elim h id id⟩⟩

/-- A `K8` footprint step (no SC object, no endpoint) with a liveness frame inside `tc c 3328`. -/
theorem DF.ofKL {X : LvX} {s s' : S} (f : K8.Foot st H.tcbs Cs H.frame ∅ H.scBits ∅ s s')
    (l : LvF st H.tcbs Cs H.replies H.scs H.ntfns X s s') (hX : X.le (LvX.tc c 3328)) : DF st H Cs c Ko s s' :=
  ⟨WritesIn.mono f fun _ hb => Or.inl hb, l.mono hX⟩

/-- One state-block word written, no liveness word. -/
theorem DF.ofKs {s s' : S} {o : U64} (w : WritesIn st s s' (· = wa (L.ksb s) o)) (hK : o.val ∈ Ko)
    (hl : o.val < 224) (h8 : o.val % 8 = 0) (l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') :
    DF st H Cs c Ko s s' :=
  ⟨w.mono fun _ e => Or.inr ⟨o, hK, hl, h8, e⟩, l.mono (LvF.none_le _)⟩

end df

/-! ## The bundle across the frame -/

/-- **`LiveAg` across an `LvF (tc c 3328)` step** whose thread `c` was not `INACTIVE`. -/
theorem LiveAg.ofLvC {c : U64} {s s' : S} (f : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc c 3328) s s')
    (he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e))
    (hc : L.mem s (stA c) ≠ sched.TS_INACTIVE) : LiveAg st H Cs s s' := by
  have nt : ∀ t ∈ H.tcbs, ∀ K : U64, LvO K.val → K.val ≠ 3328 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K hK h3 => f.t t ht K hK fun hx => h3 (show t = c ∧ K.val = 3328 from hx).2
  refine ⟨f.ksb, f.idle, fun t ht h => ?_, fun t ht => ?_, fun d hd => ?_, he, fun n hn => ?_, fun r hr => ?_,
    f.hd⟩
  · by_cases e : t = c
    · subst e; exact hc
    · rw [stA_eq] at h ⊢
      rwa [f.t t ht 3328#u64 (by unfold LvO; simp) fun hx => e (show t = c ∧ _ from hx).1] at h
  · exact ⟨nt t ht 3464#u64 (by unfold LvO; simp) (by simp), nt t ht 3368#u64 (by unfold LvO; simp) (by simp),
      nt t ht 3472#u64 (by unfold LvO; simp) (by simp), nt t ht 3528#u64 (by unfold LvO; simp) (by simp),
      nt t ht 3576#u64 (by unfold LvO; simp) (by simp), nt t ht 3584#u64 (by unfold LvO; simp) (by simp)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact f.c d hd _ (by
      unfold LvSO; simp [layout.sc.TCB, layout.sc.REPLY, layout.sc.NTFN, layout.sc.YIELD_FROM,
        layout.sc.REFILL_MAX]) fun e => False.elim e
  · refine ⟨?_, ?_⟩ <;> exact f.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB, layout.ntfn.SC])
      fun e => False.elim e
  · refine ⟨?_, ?_, ?_⟩ <;> exact f.r r hr _ (by
      unfold LvRO; simp [layout.reply.TCB, layout.reply.NEXT, layout.reply.PREV]) fun e => False.elim e

/-- (gen 109) **The cap-free decode frame with extra frame-object words `Bw`**: writes in `DfW` or `Bw`, the
liveness frame `tc c 3328` (`DF` with the words of a frame object, e.g. the caller's IPC buffer). -/
structure DFB (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (c : U64) (Ko : Set Nat)
    (Bw : U64 → Prop) (s s' : S) : Prop where
  w : WritesIn st s s' (fun b => DfW st H.tcbs Cs H.frame H.scBits Ko s b ∨ Bw b)
  lv : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc c 3328) s s'

section dfb
variable {c : U64} {Ko : Set Nat} {Bw : U64 → Prop}

theorem DFB.ofDF {s s' : S} (d : DF st H Cs c Ko s s') : DFB st H Cs c Ko Bw s s' :=
  ⟨d.w.mono fun _ h => Or.inl h, d.lv⟩

theorem DFB.trans {s1 s2 s3 : S} (d1 : DFB st H Cs c Ko Bw s1 s2) (d2 : DFB st H Cs c Ko Bw s2 s3) :
    DFB st H Cs c Ko Bw s1 s3 :=
  ⟨(d1.w.trans d2.w).mono fun b hb => Or.elim hb id fun hb => Or.elim hb (fun h => Or.inl (DfW.ksb d1.w.1 h)) Or.inr,
    (d1.lv.trans d2.lv).mono ⟨fun _ _ h => Or.elim h id id, fun _ _ h => Or.elim h id id,
      fun _ _ h => Or.elim h id id, fun _ _ h => Or.elim h id id⟩⟩

/-- A step writing only `Bw` words of `Ω \ Sg` (no liveness word, MdbLiveK's `LvF.ofCwN`). -/
theorem DFB.ofBw {s s' : S} (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s)
    (w : WritesIn st s s' Bw) (hBw : ∀ b, Bw b → b ∈ H.omega ∧ b ∉ H.frame) : DFB st H Cs c Ko Bw s s' :=
  ⟨w.mono fun _ h => Or.inr h, (LvF.ofCwN C w fun b _ hb => Or.inl (Or.inr (hBw b hb))).mono (LvF.none_le _)⟩

end dfb

set_option maxHeartbeats 1000000 in
/-- (gen 120) `SysL.dfT` from a `BlkOKX` state (its proof, moved; the queue exclusion is not read). -/
theorem SysL.dfTX {Xq : Set U64} {Ac : Set U64} {Ko : Set Nat} {Bw : U64 → Prop} {s s' : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS)
    (hB : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hrun : Runnable (L.mem s (stA (L.curW s))) ∨ LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (hKo : ∀ o : U64, o.val ∈ Ko → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (hBw : ∀ b, Bw b → (b ∈ H.omega ∧ b ∉ H.frame) ∨ ∃ y ∈ H.tcbs, b = wa y 3512#u64)
    (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (d : DFB st H Cs (L.curW s) Ko Bw s s')
    (hI : IpcAl st H s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB
  obtain ⟨Q, R, q⟩ := h.1
  have hSg := h.2.2.2.2
  have hX := h.2.2.1
  -- every `OS` word kept
  have k : OSKeep st OS s s' := OSKeep.of_in hO d.w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | ⟨o, ho, hl, -, e⟩) | hw
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact hKo o ho hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
    · exact hBo x hx b h1 h2 hw
  -- `SysZ`
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) hH hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (hw.elim DfW.hw fun hw =>
        (hBw w hw).elim (fun h => hw_omega h.1) fun ⟨y, hy, e⟩ => Or.inl ⟨y, hy, 3512#u64, by simp, e⟩)
        y0 hy0 p b i hc) u, CoverA.keepO hC k d.w.1⟩,
      ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  -- the liveness words
  have he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) :=
    ep_keptX h d.w fun b _ hb => by
      rcases hb with ((⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | hb | ⟨c, hc, -⟩ | ⟨e, he, -⟩) |
        ⟨o, -, hl, h8, rfl⟩) | hw
      · exact Or.inr (Or.inl ⟨y, hy, K, hK, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, rfl⟩))
      · exact Or.inl (hSg.sub b hb)
      · exact absurd hc (Set.notMem_empty c)
      · exact absurd he (Set.notMem_empty e)
      · exact Or.inl (hSg.ksΩ o (by omega) h8)
      · exact (hBw b hw).elim (fun h => Or.inl h.1) fun ⟨y, hy, e⟩ =>
          Or.inr (Or.inl ⟨y, hy, 3512#u64, by simp, e⟩)
  have g : LiveAg st H Cs s s' :=
    hrun.elim (fun hr => LiveAg.ofLvC d.lv he (runnable_ne_inactive hr)) fun l => LiveAg.ofLv l he
  have bk : BorK st H.tcbs s s' := hrun.elim (fun hr => BorK.of_eq _ (runnable_ne_reply hr) fun t ht htc => by
    rw [stA_eq]
    exact d.lv.t t ht 3328#u64 (by unfold LvO; simp) fun hx => htc (show t = L.curW s ∧ _ from hx).1)
    fun l => BorK.of_lv l fun _ _ h => h.elim
  have hz' : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  refine ⟨⟨sys', B.ln.ag g (NamesKept.keepO k), B.vr.ag g hX.2.1 bk, B.ly.of_ub g.ksb g.idle (g.idleSc q.idleT) u,
    B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv g.idle (g.idleSc q.idleT),
    B.sc.keepO k, CtOff.ks g.ksb (CapInv.keepO B.ct k), FrOff.ks g.ksb (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, hI⟩,
    Y.ag hz' hX.2.2.yt g fun t ht => ?_⟩
  rw [affA_eq]
  exact d.lv.t t ht 3520#u64 (by unfold LvO; simp) fun hx => by
    have := (show t = L.curW s ∧ (3520#u64).val = 3328 from hx).2
    simp at this

set_option maxHeartbeats 1000000 in
/-- (gen 113) **`SysL.dfB` with `Bw` words that may also be `IPC_BUFFER` words** (offset 3512 of a TCB, the
`set_ipc_buffer` write), the new state's `IpcAl` given: gen 109's proof of `SysL.dfB` (moved here), a TCB word being
an `HW` word and a TCB word for `ep_kept`; the current thread runnable, or no liveness word written. -/
theorem SysL.dfT {Ac : Set U64} {Ko : Set Nat} {Bw : U64 → Prop} {s s' : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hrun : Runnable (L.mem s (stA (L.curW s))) ∨ LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (hKo : ∀ o : U64, o.val ∈ Ko → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (hBw : ∀ b, Bw b → (b ∈ H.omega ∧ b ∉ H.frame) ∨ ∃ y ∈ H.tcbs, b = wa y 3512#u64)
    (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (d : DFB st H Cs (L.curW s) Ko Bw s s')
    (hI : IpcAl st H s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfTX hH hO hB.blk hrun hKo hBw hBo B Y d hI

set_option maxHeartbeats 1000000 in
/-- (gen 109) **A `DFB (curW s)` step keeps `SysL ∧ SymL`** (`SysL.df`'s text with the `Bw` words: `Ω \ Sg` words
off the `OS` slots, so `HW` words, `Ω` words for `ep_kept`). -/
theorem SysL.dfB {Ac : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {Ko : Set Nat} {Bw : U64 → Prop} {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hKo : ∀ o : U64, o.val ∈ Ko → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (hBw : ∀ b, Bw b → b ∈ H.omega ∧ b ∉ H.frame)
    (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (d : DFB st H Cs (L.curW s) Ko Bw s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  obtain ⟨Q, R, q⟩ := hB.blk.1
  have hSg := hB.blk.2.2.2.2
  exact SysL.dfT P.heap P.os hB (Or.inl hrun) hKo (fun b h => Or.inl (hBw b h)) hBo B Y d
    (B.ipc.keep (IbK.of_w q.tcbs d.w fun y hy hb => by
        rcases hb with (hk | ⟨o, -, hl, h8, e⟩) | hw
        · exact ib_not_kw8 q (fun c hc => absurd hc (Set.notMem_empty c)) hSg.sub
            (fun e he => absurd he (Set.notMem_empty e)) hy (Or.inl hk)
        · exact ib_not_ks q hSg hy (by omega) h8 e
        · exact ib_out q hy (q.omega _ (hBw _ hw).1) rfl))

/-- **A `DF (curW s)` step keeps `SysL ∧ SymL`** (module docstring). -/
theorem SysL.df {Ac : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {Ko : Set Nat} {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hKo : ∀ o : U64, o.val ∈ Ko → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (d : DF st H Cs (L.curW s) Ko s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfB (Bw := fun _ => False) P hB hrun hKo (fun _ h => h.elim) (fun _ _ _ _ _ h => h) B Y (DFB.ofDF d)

/-! ## The steps -/

section steps
variable {A : Type _} {ar : machine.Arch A}

/-- **The stall**: node words only, no liveness word (QueueDecSc's `bxi`, MdbLiveF's `lv`). -/
theorem smp.remote_tcb_stall.dfS (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    smp.remote_tcb_stall st ar s a t ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ L.curW s' = L.curW s ∧
      (∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa y K) = L.mem s (wa y K)) ∧
      K8.Foot st T Cs Sg ∅ Z ∅ s s' ∧ LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  have q := h.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (smp.remote_tcb_stall.bxi hA s a t h) (smp.remote_tcb_stall.lv hA s a t h.blk))
    ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨⟨h1, -, ec, -, -, f, -, w⟩, -, l⟩ := hr
  exact ⟨h1, ec, f, w.mono fun b ⟨o, ho, h88, _, e⟩ => Or.inr (Or.inl ⟨_, q.cur, o, ho, h88, e⟩), l⟩

/-- **The restart** `set_thread_state t TS_RESTART` of a runnable thread: `BlkOK`, a `K8` footprint with no SC, and
the frame `tc t 3328`. -/
theorem sched.set_thread_state.dfR (s : S) (t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T)
    (hr : Runnable (L.mem s (stA t))) :
    sched.set_thread_state st s t sched.TS_RESTART ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      K8.Foot st T Cs Sg ∅ Z ∅ s s' ∧ LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨Q, R, q⟩ := h.1
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (sched.set_thread_state.restart_blk (Es := ∅) s t h ht (runnable_ok hr).1 (runnable_ok hr).2)
    (K8.sched.set_thread_state.kw8 (Sg := Sg) (Scs := ∅) (Z := Z) (Es := ∅) s t _ q ht))
    (sched.set_thread_state.lv C t _ ht)) ?_
  rintro s' ⟨⟨⟨h', -⟩, f⟩, l⟩
  exact ⟨h', f, l⟩

/-- `set_domain`'s field write (offset 3432): a `K8` footprint, no liveness word. -/
theorem obj.Tcb.set_domain.kl {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (t v : U64) (ht : t ∈ T) :
    obj.Tcb.set_domain st t s v ⦃ s' => K8.Foot st T Cs Sg ∅ Z ∅ s s' ∧ LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  unfold obj.Tcb.set_domain layout.tcb.DOMAIN
  unfold layout.tcb.F
  step as ⟨K, hK⟩
  step*
  subst_vars
  have hK' : K.val = 3432 := by simp_all
  exact ⟨K8.foot_field C.tcb ht (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩,
    (LvF.wrT C ht (by omega) (by omega) hK').junk (fun _ _ e => by obtain ⟨-, rfl⟩ := e; unfold LvO; omega)
      (fun _ _ e => False.elim e) (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)⟩

/-- **`reschedule_required`**: `BlkOK`, a `K8` footprint with no SC, no liveness word. -/
theorem sched.reschedule_required.dfK (s : S) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    sched.reschedule_required st s ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      K8.Foot st T Cs Sg ∅ Z ∅ s s' ∧ LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, -, -, -, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.reschedule_required.blk s h)
    (K8.sched.reschedule_required.kw8 (Sg := Sg) (Scs := ∅) (Z := Z) (Es := ∅) s q))
    (sched.reschedule_required.lvq C q hSg)) ?_
  rintro s' ⟨⟨⟨h', -⟩, f⟩, l, -⟩
  exact ⟨h', f, l⟩

set_option maxHeartbeats 1000000 in
/-- **`set_domain`** (QueueKeeps' `set_domain.blkF`): `BlkOK`, a `K8` footprint with no SC, no liveness word (the
queue code's `Fr`, the field write, `reschedule_required`). -/
theorem sched.set_domain.df (s : S) (t d : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) :
    sched.set_domain st s t d ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      K8.Foot st T Cs Sg ∅ Z ∅ s s' ∧ LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  unfold sched.set_domain
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch s t Q R h0 hB hSg ht)
    (K8.sched.dequeue.kw8 (Sg := Sg) (Scs := ∅) (Z := Z) (Es := ∅) s t h0 ht)) ?_
  rintro s1 ⟨⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, -, -⟩, fw1⟩
  have b1 : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 := ⟨⟨Q1, R1, h1⟩, hB1, hX.fr f1, hS.fr f1, hSg.fr f1⟩
  have l1 := LvF.of_fr C f1
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_domain.blk s1 t d b1 ht) (obj.Tcb.set_domain.kl (LvC.of_blk b1) t d ht))
    ?_
  rintro s2 ⟨⟨b2, -⟩, fw2, l2⟩
  have C2 := LvC.of_blk b2
  obtain ⟨⟨Q2, R2, h2⟩, hB2, hX2, hS2, hSg2⟩ := b2
  step with sched.is_schedulable.spec' as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun s3 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s3 ∧ K8.Foot st T Cs Sg ∅ Z ∅ s s3 ∧
    LvF st T Cs Rp Scs Nt LvX.none s s3) ?_ ?_
  · split
    · rename_i hb
      obtain ⟨hrun, hbd, hrl, hrm⟩ := eb hb
      have hA2 : L.mem s2 (scA t) ∈ Ac := (hS2.act _ (hX2.2.2.bound t ht hbd).1).2 hrm
      refine WP.spec_mono (WP.spec_and (sched.enqueue.sch s2 t Q2 R2 h2 hB2 hSg2 ht (fun _ => hrl) (fun _ => hrun)
        (fun _ => hbd) (fun _ => hA2)) (K8.sched.enqueue.kwB8 (Sg := Sg) (Scs := ∅) (Z := Z) (Es := ∅) s2 t h2 ht))
        ?_
      rintro s3 ⟨⟨⟨⟨Q3, R3, h3⟩, hB3, f3⟩, -, -, -⟩, fw3⟩
      exact ⟨⟨⟨Q3, R3, h3⟩, hB3, hX2.fr f3, hS2.fr f3, hSg2.fr f3⟩, fw1.trans (fw2.trans fw3.foot),
        l1.trans0 (l2.trans0 (LvF.of_fr C2 f3))⟩
    · exact (WP.spec_ok _).2 ⟨⟨⟨Q2, R2, h2⟩, hB2, hX2, hS2, hSg2⟩, fw1.trans fw2, l1.trans0 l2⟩
  rintro s3 ⟨b3, fw3, l3⟩
  step with sched.cur_thread.spec as ⟨ct, _⟩
  step with tcb_eq.blk as ⟨b1', _⟩
  split
  · exact WP.spec_mono (sched.reschedule_required.dfK s3 b3) fun s4 ⟨h4, f4, l4⟩ =>
      ⟨h4, fw3.trans f4, l3.trans0 l4⟩
  · exact (WP.spec_ok _).2 ⟨b3, fw3, l3⟩

/-- **One state-block word** (offset `o < 223488`, in `Ω \ Sg`): `BlkOK`, that word only, no liveness word. -/
theorem obj.ks_set.dfK (s : S) (o v : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ho : o.val < 223488)
    (h8 : o.val % 8 = 0) :
    obj.ks_set st s o v ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      WritesIn st s s' (· = wa (L.ksb s) o) ∧ LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  have C := LvC.of_blk h
  have q := h.1.choose_spec.choose_spec
  have hSg := h.2.2.2.2
  refine WP.spec_mono (WP.spec_and (obj.ks_set.blk s o v h ho h8) (obj.ks_set.spec s o v)) ?_
  rintro s' ⟨⟨h', -⟩, e⟩
  subst e
  have far : ∀ b ∈ Sg, b.val ≠ (wa (L.ksb s) o).val := fun b hb e => by
    have := hSg.ks b hb
    rw [e, ks_val q ho] at this
    omega
  exact ⟨h', writesIn_wr (ks_aligned q ho h8), LvF.wrO C (hSg.ksΩ o ho h8) (fun _ _ e => e)
    (fun c hc o' hO _ => far _ (C.sgC c hc o' hO)) (fun n hn o' hO _ => far _ (C.sgN n hn o' hO))
    (fun r hr o' hO _ => far _ (C.obj.rword hr hO.lt.1 hO.lt.2))⟩

/-- (gen 140) **`set_dom_sched` at index 0** with `BlkOK` carried (`set_dom_sched.df`'s body, moved). -/
theorem sched.set_dom_sched.dfK {c : U64} {Ko : Set Nat} (s : S) (i d du : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hi : i.val < 1)
    (k1 : 192 ∈ Ko) (k2 : 200 ∈ Ko) :
    sched.set_dom_sched st s i d du ⦃ s' => DF st H Cs c Ko s s' ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simp; omega)
  subst hi0
  unfold sched.set_dom_sched layout.ks.DOM_SCHEDULE
  simp only [lift, bind_ok, layout.WORD]
  step as ⟨w, hw⟩
  have o1 : (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul 0#u64 16#u64)).val = 192 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hw]
  have o2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul 0#u64 16#u64))
      8#u64).val = 200 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hw]
  refine WP.spec_bind (obj.ks_set.dfK s _ d h (by rw [o1]; omega) (by rw [o1])) fun s1 ⟨b1, w1, l1⟩ => ?_
  exact WP.spec_mono (obj.ks_set.dfK s1 _ du b1 (by rw [o2]; omega) (by rw [o2])) fun s2 ⟨b2, w2, l2⟩ =>
    ⟨(DF.ofKs w1 (by rw [o1]; exact k1) (by rw [o1]; omega) (by rw [o1]) l1).trans
      (DF.ofKs w2 (by rw [o2]; exact k2) (by rw [o2]; omega) (by rw [o2]) l2), b2⟩

/-- **`set_dom_sched` at index 0**: the two state-block words 192 / 200. -/
theorem sched.set_dom_sched.df {c : U64} {Ko : Set Nat} (s : S) (i d du : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hi : i.val < 1)
    (k1 : 192 ∈ Ko) (k2 : 200 ∈ Ko) :
    sched.set_dom_sched st s i d du ⦃ s' => DF st H Cs c Ko s s' ⦄ :=
  WP.spec_mono (sched.set_dom_sched.dfK (c := c) s i d du h hi k1 k2) fun _ h => h.1

end steps

/-! ## The Domain arm -/

/-- The state-block offsets `domain::decode` writes: `DOMAIN_TIME`, `DOM_SCHED_IDX`, `DOM_SCHED_START` and the
schedule's entry 0. -/
def DomKo : Set Nat := {16, 24, 32, 192, 200}

/-- **Case fact (reported gen 92)**: no `OS` slot covers a low state-block word (module docstring); (gen 93) the
statement of `A64Layout.kslo`. -/
def KsLoApart (OS : Set U64) (kb : U64) : Prop :=
  ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa kb o).val ∧ (wa kb o).val < y.val + 32)

section dom
variable {A : Type _} {ar : machine.Arch A} {U : Set U64}

set_option maxHeartbeats 2000000 in
/-- (gen 140) **`domain::decode` is a `DF` step that keeps `BlkOK`** (`domain.decode.df`'s body, moved; every leaf
carries the step lemmas' `BlkOK`). -/
theorem domain.decode.dfK (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra) :
    domain.decode st ar s a lbl len buf extra ⦃ r => DF st H Cs (L.curW s) DomKo s r.2.1 ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h := D.bxi
  have hct : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  have R0 : DF st H Cs (L.curW s) DomKo s s ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := ⟨DF.refl s, h.blk⟩
  have Er : ∀ e : error.SysError, (ok ((core.result.Result.Err (error.Exc.Sys e) : core.result.Result Unit error.Exc),
      s, a) : Result _) ⦃ r => DF st H Cs (L.curW s) DomKo s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := fun _ =>
    (WP.spec_ok _).2 R0
  have RS := sched.set_thread_state.dfR s (L.curW s) h.blk hct D.run
  unfold domain.decode
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  clear ect
  simp only [error.illegal, error.truncated, error.invalid_arg, error.range, bind_ok]
  by_cases hl1 : lbl = fl4_abi.label.DomainSetSet
  · -- SetSet: the argument and extra-cap checks (errors by `Er`), then the target thread
    have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
    rw [if_pos hl1]
    split <;> [exact Er _; refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dom _ => ?_]
    split <;> [exact Er _; refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_]
    simp only [obj.Slot.is_null, bind_ok]
    split <;> [exact Er _; rename_i h0]
    refine WP.spec_bind (D.extra s (WritesIn.refl _ _) sl (hsl ▸ List.getElem_mem hl0) (by simpa using h0))
      fun c hc => ?_
    cases c <;> first | exact Er _ | skip
    rename_i ptr
    have hpT : ptr ∈ H.tcbs := hc.2.1 ptr rfl
    dsimp only
    refine WP.spec_bind (smp.remote_tcb_stall.dfS hA s a ptr h) ?_
    rintro ⟨s1, a1⟩ ⟨h1, -, f1, fw1, l1⟩
    try simp only [WP.uncurry'_pair]
    have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
      rw [stA_eq, f1 _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
    refine WP.spec_bind (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1) fun s2 ⟨h2, fw2, l2⟩ => ?_
    refine WP.spec_bind (sched.set_domain.df s2 ptr dom h2 hpT) fun s3 ⟨b3, fw3, l3⟩ => ?_
    exact (WP.spec_ok _).2 ⟨(DF.ofKL fw1 l1 (LvF.none_le _)).trans
      ((DF.ofKL fw2 l2 (tc_le _ _)).trans (DF.ofKL fw3 l3 (LvF.none_le _))), b3⟩
  rw [if_neg hl1]
  have CF : ∀ index dom du : U64, index.val < 1 → (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let s2 ← sched.set_dom_sched st s1 index dom du
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a)) ⦃ r =>
        DF st H Cs (L.curW s) DomKo s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := fun index dom du hi =>
    WP.spec_bind RS fun s2 ⟨h2, fw2, l2⟩ =>
      WP.spec_bind (sched.set_dom_sched.dfK (c := L.curW s) s2 index dom du h2 hi (by simp [DomKo])
        (by simp [DomKo])) fun s3 ⟨d3, b3⟩ =>
        (WP.spec_ok _).2 ⟨(DF.ofKL fw2 l2 (tc_le _ _)).trans d3, b3⟩
  by_cases hl2 : lbl = fl4_abi.label.DomainScheduleConfigure
  · -- ScheduleConfigure
    rw [if_pos hl2]
    split
    · exact Er _
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun index _ => ?_
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dom _ => ?_
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun du _ => ?_
    simp only [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    step as ⟨i, hi⟩
    split
    · step*
      all_goals first | exact Er _ | exact R0
    rename_i hix
    have hix' : index.val < 1 := by simp at hix hi; omega
    -- the remaining checks: every leaf is an error (`Er`, `DF.refl`) or the restart and `set_dom_sched` (`CF`)
    split
    · step as ⟨i1, _⟩
      exact R0
    unfold domain.MAX_DURATION
    step as ⟨m1, _⟩
    step as ⟨m2, _⟩
    repeat' first
      | exact Er _
      | exact R0
      | exact CF _ _ _ hix'
      | refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun _ _ => ?_
      | split
      | step
  rw [if_neg hl2]
  by_cases hl3 : lbl = fl4_abi.label.DomainScheduleSetStart
  · -- ScheduleSetStart
    rw [if_pos hl3]
    split
    · exact Er _
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun index _ => ?_
    simp only [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    split
    · step as ⟨i, _⟩
      exact R0
    refine WP.spec_bind (sched.dom_sched_duration.spec s index) fun i _ => ?_
    split
    · exact Er _
    refine WP.spec_bind RS fun s2 ⟨h2, fw2, l2⟩ => ?_
    refine WP.spec_bind (obj.ks_set.dfK s2 _ index h2 (by simp [layout.ks.DOM_SCHED_START])
      (by simp [layout.ks.DOM_SCHED_START])) fun s3 ⟨h3, w3, l3⟩ => ?_
    refine WP.spec_bind (obj.ks_set.dfK s3 _ 0#u64 h3 (by simp [layout.ks.DOMAIN_TIME])
      (by simp [layout.ks.DOMAIN_TIME])) fun s4 ⟨h4, w4, l4⟩ => ?_
    step as ⟨i1, _⟩
    refine WP.spec_bind (obj.ks_set.dfK s4 _ i1 h4 (by simp [layout.ks.DOM_SCHED_IDX])
      (by simp [layout.ks.DOM_SCHED_IDX])) fun s5 ⟨h5, w5, l5⟩ => ?_
    refine WP.spec_bind (sched.reschedule_required.dfK s5 h5) fun s6 ⟨b6, f6, l6⟩ => ?_
    exact (WP.spec_ok _).2 ⟨((((DF.ofKL fw2 l2 (tc_le _ _)).trans
      (DF.ofKs w3 (by simp [DomKo, layout.ks.DOM_SCHED_START]) (by simp [layout.ks.DOM_SCHED_START])
        (by simp [layout.ks.DOM_SCHED_START]) l3)).trans
      (DF.ofKs w4 (by simp [DomKo, layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
        (by simp [layout.ks.DOMAIN_TIME]) l4)).trans
      (DF.ofKs w5 (by simp [DomKo, layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX])
        (by simp [layout.ks.DOM_SCHED_IDX]) l5)).trans (DF.ofKL f6 l6 (LvF.none_le _)), b6⟩
  rw [if_neg hl3]
  exact Er _

/-- **`domain::decode` is a `DF` step** (every arm; QueueDecDom's `domain.decode.dec` for the shape). -/
theorem domain.decode.df (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra) :
    domain.decode st ar s a lbl len buf extra ⦃ r => DF st H Cs (L.curW s) DomKo s r.2.1 ⦄ :=
  WP.spec_mono (domain.decode.dfK hA s a lbl len buf extra D) fun _ h => h.1

/-- **The Domain arm of `decode_invocation` keeps `SysL ∧ SymL`** (`domain.decode.df`, `SysL.df`; gen 93: the
state-block offsets off the `OS` slots from `A64Layout.kslo`). -/
theorem syscall.decode_invocation.domain_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (domain.decode.df hA s a lbl len buf extra D) fun r d => by
      obtain ⟨r, s', a'⟩ := r
      exact SysL.df P D.bxi D.run (fun o _ hl y hy => B.ly.kslo o hl y hy) B Y d

/-- **The rejected caps** (Null, Zombie, an Endpoint / Notification cap without send right): no write. -/
theorem syscall.decode_invocation.rej_sysL {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hc : cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
      ∃ p b r, cap = .Notification p b false r)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  rcases hc with rfl | ⟨p, t, n, rfl⟩ | ⟨p, b, r, g, gr, rfl⟩ | ⟨p, b, r, rfl⟩ <;>
  · unfold syscall.decode_invocation
    step with sched.cur_thread.spec as ⟨ct, _⟩
    try simp only [Bool.false_eq_true, ↓reduceIte]
    first
      | exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
      | (refine (WP.spec_ok _).mpr ?_; exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩))


/-! ## The IRQ Ack arm and the TCB SetTLSBase arm -/

/-- The TCB / IRQ invocation labels apart (by value). -/
theorem lbl_ne_of_val {x y : U64} (h : x.val ≠ y.val) : x ≠ y := fun e => h (congrArg UScalar.val e)

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    core.num.U64.MAX, U64.rMax]))

/-- (gen 140) **IRQ Ack is a `DF` step that keeps `BlkOK`** (`ackDF`'s body, moved). -/
theorem interrupt.decode_irq_handler.ackDFK (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) (a : A)
    {lbl : U64} (irq : U64) (hl : lbl = fl4_abi.label.IRQAckIRQ) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => DF st H Cs (L.curW s) ∅ s r.2.1 ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold interrupt.decode_irq_handler
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  rw [if_pos hl]
  refine WP.spec_bind (sched.set_thread_state.dfR s (L.curW s) D.bxi.blk hct D.run) fun s1 ⟨b1, f1, l1⟩ => ?_
  exact WP.spec_bind (hA.mask_irq a irq false) fun _ _ => (WP.spec_ok _).2 ⟨DF.ofKL f1 l1 (tc_le _ _), b1⟩

/-- **IRQ Ack is a `DF` step** (the restart; the mask is arch state). -/
theorem interrupt.decode_irq_handler.ackDF (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) (a : A)
    {lbl : U64} (irq : U64) (hl : lbl = fl4_abi.label.IRQAckIRQ) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => DF st H Cs (L.curW s) ∅ s r.2.1 ⦄ :=
  WP.spec_mono (interrupt.decode_irq_handler.ackDFK hA D a irq hl) fun _ h => h.1

/-- **The IrqHandler arm of `decode_invocation` at Ack keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.irqAck_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {irq : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQAckIRQ) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact WP.spec_mono (interrupt.decode_irq_handler.ackDF hA D a irq hl) fun r d => by
    obtain ⟨r, s', a'⟩ := r
    exact SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d

set_option maxHeartbeats 1000000 in
/-- (gen 140) **TCB SetTLSBase is a `DF` step that keeps `BlkOK`** (`tlsDF`'s body, moved; the target's stall,
the restart, the `TLS_BASE` register word, the reschedule). -/
theorem tcb.decode.tlsDFK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.dfS hA s a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, ec1, f1, fw1, l1⟩
  try simp only [uncurry_apply_pair]
  have d1 : DF st H Cs (L.curW s) ∅ s s1 := DF.ofKL fw1 l1 (LvF.none_le _)
  iterate 21
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, f1 _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (Pₘ := fun r : (core.result.Result Unit error.Exc) × S => DF st H Cs (L.curW s) ∅ s1 r.2 ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2) ?_
    fun r d2 => (WP.spec_ok _).2 ⟨d1.trans d2.1, d2.2⟩
  unfold tcb.decode_set_tls_base
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 ⟨DF.refl _, h1.blk⟩
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun base _ => ?_
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans ec1
  subst e
  refine WP.spec_bind (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1) fun s2 ⟨h2, fw2, l2⟩ => ?_
  refine WP.spec_bind (P0.regs.sanitise.p0 _ _) fun i _ => ?_
  have C2 := LvC.of_blk h2
  have h35 : layout.reg.TLS_BASE.val = 35 := by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
  have hr : layout.reg.TLS_BASE.val < 384 := by rw [h35]; omega
  refine WP.spec_bind (WP.spec_and (WP.spec_and (obj.Tcb.set_reg.wrK s2 t layout.reg.TLS_BASE i (C2.tcb t ht) hr)
    (obj.Tcb.set_reg.rf (v := i) (s := s2) C2.tcb ht hr)) (regW_lv C2 (v := i) ht hr)) ?_
  rintro s3 ⟨⟨⟨K, hK, e3⟩, w3⟩, l3⟩
  have h3 := (blk_rf h2 w3).1
  have f3 : K8.Foot st H.tcbs Cs H.frame ∅ H.scBits ∅ s2 s3 := by
    rw [e3]
    exact K8.foot_field C2.tcb ht (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩
  have d3 : DF st H Cs (L.curW s) ∅ s1 s3 :=
    (DF.ofKL fw2 l2 (tc_le _ _)).trans (DF.ofKL f3 l3 (LvF.none_le _))
  refine WP.spec_bind (sched.cur_thread.spec s3) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · exact WP.spec_bind (sched.reschedule_required.dfK s3 h3) fun s4 ⟨b4, f4, l4⟩ =>
      (WP.spec_ok _).2 ⟨d3.trans (DF.ofKL f4 l4 (LvF.none_le _)), b4⟩
  · exact (WP.spec_ok _).2 ⟨d3, h3⟩

/-- **TCB SetTLSBase is a `DF` step** (the target's stall, the restart, the `TLS_BASE` register word, the
reschedule). -/
theorem tcb.decode.tlsDF (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.tlsDFK hA D hl) fun _ h => h.1

/-- **The Thread arm of `decode_invocation` at SetTLSBase keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.tls_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.tlsDF hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d


/-! (gen 105) `DecArmL` and `syscall.decode_invocation.armL` moved to MdbDfM (with the Suspend /
UnbindNotification arms). -/

end dom

end ST
end R
end W7

end

end Fl4ProofsA64.P1
