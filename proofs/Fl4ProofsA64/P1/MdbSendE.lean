/-
P1 (aarch64, gen 125; gen 151 reorganised): **the `SysL`-only Endpoint-send tops and the Endpoint arm of
`decode_invocation`** (gen-125 ruling item 2; gen-151 ruling item 2: the old `SysL`-only send proofs are projections
of MdbSendQ's carry-bearing bodies, so this module now sits downstream of MdbSendQ).

* (gen 151, moved here, statements unchanged) **`endpoint.send_block.sysL`**, **`endpoint.send_ipc.blockL`**
  (projections of MdbSendQ's `send_block.sysG` / `send_ipc.blockG`), **`syscall.decode_invocation.ep_blockL`** (text
  of MdbSendB's, unchanged), **`endpoint.send_ipc.recvL`** (projection of MdbSendQ's `send_ipc.recvG`); each `…G`
  posts the `XC` carry under `HeapKsOff` / `VrOK`, dropped here (instantiated at `∅`).
* **`syscall.decode_invocation.epL`**: on an Endpoint cap with the send right, the caller's restart (MdbIrqC's
  `sched.set_thread_state.restartS`, QueueInvoke's `restart_blk`), then `send_ipc` on the endpoint's state after the
  restart: receiving — `endpoint.send_ipc.recvL` (the caller can block by QueueInvoke's
  `CanBlock.restart`, it donates only when bound: BoundInv's `resume` at the decode, kept by the restart; the [J]
  `RunVcpuInv` by QueueInvoke's `RunVcpuInv.restart` from `DecPre.rv`), otherwise `send_ipc.blockL`;
  without the send right the error leaf.
* Top **`DecArmLD9`** (`DecArmLD8` ∨ any Endpoint cap) / **`syscall.decode_invocation.armLD9`** (MdbAsidA's
  `armLD8` on the `DecArmLD8` arms, byte-identical; the Endpoint arm by `epL`); (gen 151, moved from MdbPoolA)
  **`DecArmLD10`** / **`syscall.decode_invocation.armLD10`** (MakePool by MdbPoolA's `makePoolL`).

Named premises: none new (QueueDecIrq's [P] `MaxSpi`, QueueSignal's [J] `RunVcpuInv` as in `armLD8`). Case facts:
none new — `armLD9` takes MdbXferL's `hTS` (`TcbSlotsOS`, for the transfer's receive slot), on the Endpoint arm
only.
-/
import Fl4ProofsA64.P1.MdbSendQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-! ## The `SysL`-only send tops (gen 151: moved here, projections of MdbSendQ's `…G` bodies) -/

/-- **The blocking send keeps `SysL ∧ SymL`** (module docstring; gen 151: MdbSendQ's `send_block.sysG` projected): a `DMD e` step (the sender `t`, live before, is the
only object whose liveness words change besides the endpoint `e`, named by an `OS` slot). -/
theorem endpoint.send_block.sysL {A : Type _} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let i ← if can_grant then ok endpoint.FLAG_GRANT else ok 0#u64
      let i1 ← if can_grant_reply then ok endpoint.FLAG_GRANT_REPLY else ok 0#u64
      let i2 ← lift (i ||| i1)
      let i3 ← if do_call then ok endpoint.FLAG_CALL else ok 0#u64
      let f ← lift (i2 ||| i3)
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ⦄ :=
  WP.spec_mono (endpoint.send_block.sysG (Vc := ∅) (Vc' := ∅) (Ub := ∅) (Pt := ∅) a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp hc
    hrun) fun r hh => by
    obtain ⟨_, _⟩ := r
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

/-- **`send_ipc` on an idle or sending endpoint keeps `SysL ∧ SymL`** (module docstring; gen 151: MdbSendQ's
`send_ipc.blockG` projected; QueueBlock's
`send_ipc.block`). -/
theorem endpoint.send_ipc.blockL {A : Type _} {ar : machine.Arch A} {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : blocking = true → CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ⦄ :=
  WP.spec_mono (endpoint.send_ipc.blockG (ar := ar) (Vc := ∅) (Vc' := ∅) (Ub := ∅) (Pt := ∅) a blocking do_call badge can_grant
    can_grant_reply can_donate t e P h hSA B Y hH hst0 hp hc hrun) fun r hh => by
    obtain ⟨_, _⟩ := r
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **The Endpoint arm of `decode_invocation` on an endpoint not receiving keeps `SysL ∧ SymL`** (module
docstring): with the send right the caller's restart (MdbIrqC's `sched.set_thread_state.restartS`) and
`send_ipc.blockL` (the caller can block by QueueInvoke's `CanBlock.restart`, the invoked slot names the endpoint);
otherwise the error leaf. `hst` selects the block half of `send_ipc`: the receiving endpoint (state 2) is the
receive half, owed (`endpoint.send_ipc.recvL`, handoff §128). -/
theorem syscall.decode_invocation.ep_blockL {A : Type _} {ar : machine.Arch A} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {e b : U64} {sd rv g gr : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr))
    (hst : L.epState s e ≠ 2#u64) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ r s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  have hH : H e = some .ep := D.cap.1.1 e b sd rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartS D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨h1, k1, kb1, B1, Y1⟩, -, f1, e1, kt1⟩
    have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
    obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := D.bxi.blk
    have es : L.epState s1 e = L.epState s e := by
      unfold LawfulStore.epState; rw [(f1.epQ q hX.1 hSg.sub (Or.inl hH)).2]
    have hst0 : L.epState s1 e = 0#u64 ∨ L.epState s1 e = 1#u64 := by
      obtain ⟨⟨Q1, R1, q1⟩, -⟩ := h1
      rcases ep_state3 q1 hH with e0 | e0 | e0
      · exact Or.inl e0
      · exact Or.inr e0
      · rw [es] at e0; exact absurd e0 hst
    refine WP.spec_bind (endpoint.send_ipc.blockL a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA B1 Y1
      hH hst0 hp (fun _ => D.cb.restart hT kt1 e1) (by rw [e1]; exact fun h => not_runnable_inactive (h ▸ runnable_restart))) ?_
    rintro ⟨s2, a2⟩ hh
    simp only [WP.uncurry'_pair] at hh
    exact (WP.spec_ok _).2 ⟨hh.1, hh.2.1⟩
  · exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)


/-- **`send_ipc` on a receiving endpoint keeps `SysL ∧ SymL`** (module docstring; gen 151: MdbSendQ's
`send_ipc.recvG` projected; QueueIpc's `send_ipc.ipc`,
receive branch): the dequeue, the transfer, the reply unlinked from the receiver, the caller arm, the tail; the
tail's `SndT` from the post-transfer state closed by `SndT.dmd` (`p = 0`) and `SysL.dfMDO`. -/
theorem endpoint.send_ipc.recvL (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst : L.epState s e = 2#u64) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hRV : RunVcpuInv st H.tcbs s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ⦄ :=
  WP.spec_mono (endpoint.send_ipc.recvG (Vc := ∅) (Vc' := ∅) (Ub := ∅) (Pt := ∅) hA a blocking do_call badge can_grant
    can_grant_reply can_donate t e P h hSA hTS B Y hH hst hp hc hrun hdon hRV) fun r hh => by
    obtain ⟨_, _⟩ := r
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

/-! ## The Endpoint arm -/

set_option maxHeartbeats 2000000 in
/-- **The Endpoint arm of `decode_invocation` keeps `SysL ∧ SymL`** (module docstring). -/
theorem syscall.decode_invocation.epL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {e b : U64} {sd rv g gr : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ r s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  have hH : H e = some .ep := D.cap.1.1 e b sd rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := D.bxi.2.1.resume D.act
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartS D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨h1, k1, kb1, B1, Y1⟩, -, -, e1, kt1⟩
    have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
    have hc1 := D.cb.restart hT kt1 e1
    have hr1 : L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE := by
      rw [e1]; exact fun h => not_runnable_inactive (h ▸ runnable_restart)
    have post : ∀ r : S × A, SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ∧ (BlkOK st H.tcbs Cs H.omega H H.frame
        H.replies H.scs H.ntfns H.scBits Ac r.1) → (ok ((core.result.Result.Ok () : core.result.Result Unit
          error.Exc), r.1, r.2) : Result _) ⦃ r s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ :=
      fun r hh => (WP.spec_ok _).2 ⟨hh.1, hh.2.1⟩
    by_cases hst1 : L.epState s1 e = 2#u64
    · refine WP.spec_bind (endpoint.send_ipc.recvL hA a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA hTS
        B1 Y1 hH hst1 hp hc1 hr1 (fun _ => by rw [kt1.scf hct]; exact hsc)
        (D.rv.restart kt1 (D.rv.zero hct D.nvm))) fun r hh => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hh
      exact post (s2, a2) hh
    · obtain ⟨⟨Q1, R1, q1⟩, -⟩ := id h1
      have hst0 : L.epState s1 e = 0#u64 ∨ L.epState s1 e = 1#u64 := by
        rcases ep_state3 q1 hH with e0 | e0 | e0
        · exact Or.inl e0
        · exact Or.inr e0
        · exact absurd e0 hst1
      refine WP.spec_bind (endpoint.send_ipc.blockL a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA B1 Y1
        hH hst0 hp (fun _ => hc1) hr1) fun r hh => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hh
      exact post (s2, a2) hh
  · exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)

/-! ## The decode top -/

/-- (gen 125) The arms of `armLD8` and every Endpoint cap. -/
def DecArmLD9 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD8 cap lbl ∨ ∃ e b sd rv g gr, cap = .Endpoint e b sd rv g gr

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD9` arm** (module docstring): MdbAsidA's `armLD8` on
the `DecArmLD8` arms (byte-identical), the Endpoint arm by `epL` under MdbXferL's case fact `hTS`. -/
theorem syscall.decode_invocation.armLD9 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD9 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hRV : RunVcpuInv st H.tcbs s)
    (hPO : ∀ p b, cap = .AsidPool p b → lbl = fl4_abi.label.ARMASIDPoolAssign → PoolOff st H Cs OS s)
    (hTS : ∀ e b sd rv g gr, cap = .Endpoint e b sd rv g gr → TcbSlotsOS H.tcbs OS)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨e, b, sd, rv, g, gr, rfl⟩
  · exact syscall.decode_invocation.armLD8 hA hM D P B Y hcap hfm hSA I a hc hrv hIB hIq hSC hRV hPO len blk call
      don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.epL hA D P B Y hSA (hTS e b sd rv g gr rfl) hcap a lbl len blk call
      don fp buf) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

/-! ## The decode top with MakePool (gen 151: moved from MdbPoolA) -/

/-- (gen 130) The arms of `armLD9` and ASIDControl MakePool. -/
def DecArmLD10 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD9 cap lbl ∨ (cap = .AsidControl ∧ lbl = fl4_abi.label.ARMASIDControlMakePool)

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD10` arm** (module docstring): MdbSendE's `armLD9` on
the `DecArmLD9` arms (byte-identical), MakePool by `makePoolL` (`DelIn.del.vr`, `hSC`). -/
theorem syscall.decode_invocation.armLD10 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD10 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hRV : RunVcpuInv st H.tcbs s)
    (hPO : ∀ p b, cap = .AsidPool p b → lbl = fl4_abi.label.ARMASIDPoolAssign → PoolOff st H Cs OS s)
    (hTS : ∀ e b sd rv g gr, cap = .Endpoint e b sd rv g gr → TcbSlotsOS H.tcbs OS)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨rfl, hl⟩
  · exact syscall.decode_invocation.armLD9 hA hM D P B Y hcap hfm hSA I a hc hrv hIB hIq hSC hRV hPO hTS len blk
      call don fp buf
  · exact syscall.decode_invocation.makePoolL D P B Y I.del.vr hSC a hl len blk call don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
