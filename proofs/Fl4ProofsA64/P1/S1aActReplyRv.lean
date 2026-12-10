import Fl4ProofsA64.P1.S1aActReplyCc

/-!
P1 (aarch64, W30 slot 2): **`do_reply_transfer` keeps `SchedAct` together with [J] `RunVcpuInv`** (the `Reply` / `ReplyRecv` entries
need both at the end of the step), from `ipc.do_reply_transfer.bxiPC` with `P := PC ∧ RunVcpuInv`, `Cc := CcR s0`.

The hooks of S1aActReplyCc get their `RunVcpuInv` half:
* **`ipc.reply_remove.pcrc`** (`hRR`): `ipc.reply_remove.rp`'s `RunVcpuInv`;
* **`sporadic.unblock_check.rv`**, **`.pcrc`** (`hUB`): the step keeps every TCB field below 4096 (`unblock_check.all`), so `STATE` and
  `RUN_VCPU`;
* **`ipc.do_ipc_transfer.pcrc`** (`hXFC`'s `P`): `XferPost`'s TCB frame (fields `3328 ≤ K < 4096` but `FAULT_W1`);
* **`faults.handle_fault_reply.pcrc`** (`hHF`): the fault reply writes only the receiver's user context (`xfer_keep`);
* **`sched.set_thread_state.pcrc`** (`hST`): `sched.set_thread_state.rvi`; the replied-to thread is `INACTIVE` and so runs no VCPU
  (`RunVcpuInv.zero`);
* **`wr_fault.pcrc`** (`hCF`): `RunVcpuInv.wr_field` (the fault word is TCB offset 3376).
* **`ipc.do_reply_transfer.pcrC`**: `do_reply_transfer` keeps `BXI`, `SchedAct` and `RunVcpuInv`. The same two **[S]** as `pcC`
  (`hTLC` now with `RunVcpuInv` in its post: the timeout fault's tail; `hXGt` is trivial for the guard `G := fun _ => True`).

Named premises: those of S1aActReplyCc. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`reply_remove` keeps `PC`, `RunVcpuInv` and `CcR`** (the hook `hRR` of `bxiPC`). -/
theorem ipc.reply_remove.pcrc (hA : P0.ArchTotal ar) (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (a : A) (r i : U64) (hr : r ∈ H.replies) (hiT : i ∈ H.tcbs)
    (hri : L.mem s (rTcbA r) = i) (hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) (hC : CcR st H Cs OS Vc ia ie Ac s0 s) :
    Pres (fun s' => (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ∧ CcR st H Cs OS Vc ia ie Ac s0 s') Prod.fst
      (ipc.reply_remove st ar s a r i) := by
  intro Q hq
  have R := hC.1.1.1
  refine WP.spec_mono (WP.spec_and (ipc.reply_remove.pcc hA t0 I hc0 hks a r i hr hiT hri hbor hP.2 hP.1 hC Q hq)
    (WP.spec_mono (ipc.reply_remove.rp hA a r i R.blk R.sys.ly.h0 R.sym R.sys.vr hP.2 hr hiT hri hbor)
      fun _ h => h.2.2.2.2)) fun _ ⟨⟨hq', hp, hc⟩, rv⟩ => ⟨hq', ⟨hp, rv⟩, hc⟩

/-- **`unblock_check` keeps `RunVcpuInv`**. -/
theorem sporadic.unblock_check.rv {s : S} (b : BK s) (hRV : RunVcpuInv st H.tcbs s) (t i : U64) (ht : t ∈ H.tcbs)
    (hi : i = L.mem s (scA t)) (hi0 : i ≠ 0#u64) (hiA : i ∈ Ac) :
    sporadic.unblock_check st s i ⦃ s' => RunVcpuInv st H.tcbs s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id b
  refine WP.spec_mono (sporadic.unblock_check.all s t i q hB hX hS hSg ht hi hi0 hiA) ?_
  rintro s4 ⟨-, -, -, -, -, -, -, -, f4, -⟩
  exact hRV.keep (fun y hy => by rw [stA_eq]; exact f4 y hy _ (by simp) (by simp))
    fun y hy => f4 y hy 3672#u64 (by simp) (by simp)

/-- **`unblock_check` keeps `PC`, `RunVcpuInv` and `CcR`** (the hook `hUB` of `bxiPC`). -/
theorem sporadic.unblock_check.pcrc (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (t i : U64) (ht : t ∈ H.tcbs) (hi : i = L.mem s (scA t)) (hi0 : i ≠ 0#u64)
    (hiA : i ∈ Ac) (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) (hC : CcR st H Cs OS Vc ia ie Ac s0 s) :
    Pres (fun s' => (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ∧ CcR st H Cs OS Vc ia ie Ac s0 s') id
      (sporadic.unblock_check st s i) := by
  intro Q hq
  refine WP.spec_mono (WP.spec_and (sporadic.unblock_check.pcc t0 I hc0 hks t i ht hi hi0 hiA hP.1 hC Q hq)
    (sporadic.unblock_check.rv hC.1.1.1.blk hP.2 t i ht hi hi0 hiA)) fun _ ⟨⟨hq', hp, hc⟩, rv⟩ => ⟨hq', ⟨hp, rv⟩, hc⟩

/-- **`do_ipc_transfer` at a `CcR` state keeps `PC` and `RunVcpuInv`** (the hook `hXFC`'s `P`; its post also gives `XferPost`). -/
theorem ipc.do_ipc_transfer.pcrc (hA : P0.ArchTotal ar) (t0 : U64) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A)
    (P0 : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (W : CcR st H Cs OS Vc ia ie Ac s0 s) {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (hq : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s' ∧
        (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ⦄ :=
  WP.spec_mono (ipc.do_ipc_transfer.pcc hA t0 a P0 hSA hTS W hs hr hq hP.1) fun _ ⟨h, hpc⟩ => by
    obtain ⟨-, -, -, -, -, -, -, -, fr, -⟩ := id h
    exact ⟨h, hpc, hP.2.keep (fun y hy => by rw [stA_eq]; exact fr y hy _ (by simp) (by simp) (by simp) (by simp))
      fun y hy => fr y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)⟩

/-- **The fault reply keeps `PC` and `RunVcpuInv`** (the hook `hHF`). -/
theorem faults.handle_fault_reply.pcrc {T Cs Ω : Set U64} {H : Heap}
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (t0 : U64) (s : S) (a : A) (rcv snd : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hr : rcv ∈ T) (hP : PC st t0 s ∧ RunVcpuInv st T s) :
    Pres (fun s' => PC st t0 s' ∧ RunVcpuInv st T s') (fun r => r.2.1) (faults.handle_fault_reply st ar s a rcv snd) := by
  intro Qp hq
  refine WP.spec_mono (WP.spec_and (PC.handle_fault_reply (Cs := Cs) (Ω := Ω) (H := H) (X := X) (Q := Q) (R := R) s a rcv snd
    h hr hP.1 Qp hq) (WP.spec_mono (faults.handle_fault_reply.rf (ar := ar) (s := s) (a := a) (rcv := rcv)
    (snd := snd) h.tcbs hr) ?_)) fun _ ⟨⟨hq', hp⟩, rv⟩ => ⟨hq', hp, rv⟩
  intro r w
  have hU : UserOK st T Cs Ω H (∅ : Set U64) s := fun b hb => absurd hb (by simp)
  obtain ⟨f, -, -, -⟩ := xfer_keep h hU w
  exact hP.2.keep (fun y hy => by rw [stA_eq]; exact f y hy _ (by simp) (by simp) (by simp))
    fun y hy => f y hy 3672#u64 (by simp) (by simp) (by simp)

/-- **`set_thread_state` of the (inactive) replied-to thread keeps `PC` and `RunVcpuInv`** (the hook `hST`). -/
theorem sched.set_thread_state.pcrc {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (t0 : U64) (s : S) (i v : U64)
    (hb : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hi : i ∈ T) (hst : L.mem s (stA i) = sched.TS_INACTIVE)
    (hP : PC st t0 s ∧ RunVcpuInv st T s) :
    Pres (fun s' => PC st t0 s' ∧ RunVcpuInv st T s') id (sched.set_thread_state st s i v) := by
  intro Qp hq
  obtain ⟨⟨Q, R, q⟩, hB, hX, hSg, hS⟩ := hb
  refine WP.spec_mono (WP.spec_and (PC.set_thread_state (Cs := Cs) (Ω := Ω) (H := H) s i v q hi hP.1 Qp hq)
    (sched.set_thread_state.rvi (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp) (Scs := Scs) (Nt := Nt) (Z := Z) s i v Q R q
      hi hX.1 hSg.sub hP.2
      (Or.inr (hP.2.zero hi (by rw [hst]; simp [sched.TS_INACTIVE, sched.TS_RUNNING_VM]))))) fun _ ⟨⟨hq', hp⟩, _, rv⟩ =>
    ⟨hq', hp, rv⟩

/-- **Clearing the fault word keeps `PC` and `RunVcpuInv`** (the hook `hCF`). -/
theorem wr_fault.pcrc {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (t0 : U64) (s : S) (i : U64)
    (hb : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hi : i ∈ T) (hP : PC st t0 s ∧ RunVcpuInv st T s) :
    PC st t0 (L.wr s (faultA i) fl4_abi.consts.fault.NullFault) ∧
      RunVcpuInv st T (L.wr s (faultA i) fl4_abi.consts.fault.NullFault) :=
  ⟨PC.clear_fault s i hb.1.choose_spec.choose_spec hi hP.1,
    hP.2.wr_field (t := i) (K := 3376#u64) hb.1.choose_spec.choose_spec.tcbs hi (by simp) (by simp) (by simp) (by simp)⟩

/-- **`do_reply_transfer` keeps `BXI`, `SchedAct` and `RunVcpuInv`, from the chain's per-call facts** (module docstring). -/
theorem ipc.do_reply_transfer.pcrC {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S}
    (hA : P0.ArchTotal ar) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (P0 : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (W : CcR st H Cs OS Vc ia ie Ac s0 s)
    (userOK : ∀ (Ac : Set U64) (s : S), BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s →
      UserOK st H.tcbs Cs H.omega H U s)
    (a : A) (ct r : U64) (grant : Bool)
    (G : S → Prop) (hGF : ∀ s s', G s → Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' → G s')
    (hGD : ∀ s s', G s → FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' → G s')
    (hGW : ∀ s s', G s → WritesIn st s s' (Cur0W st H.tcbs Cs H.omega H H.frame H.scs H.scBits s) → G s')
    (hXGt : ∀ (s1 : S) (a1 : A) (snd ep badge : U64) (grant : Bool) (rcv : U64), CcR st H Cs OS Vc ia ie Ac s0 s1 →
      G s1 →
      ipc.do_ipc_transfer st ar s1 a1 snd ep badge grant rcv ⦃ s' => G s' ⦄)
    (hTLC : ∀ (s1 : S) (a1 : A) (i ft : U64), BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 →
      RTail st H.tcbs Ac s1 i → UserOK st H.tcbs Cs H.omega H U s1 →
      G s1 → i = L.mem s (rTcbA r) →
      (PC st (L.mem s (rTcbA r)) s1 ∧ RunVcpuInv st H.tcbs s1) →
      replyTailProg ar st s1 a1 i ft ⦃ s' _ => BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        (PC st (L.mem s (rTcbA r)) s' ∧ RunVcpuInv st H.tcbs s') ⦄)
    (h : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hr : r ∈ H.replies)
    (hct : ct ∈ H.tcbs) (hRV : RunVcpuInv st H.tcbs s) (hG : G s)
    (hs : SchedAct st s) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ =>
      BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ SchedAct st s' ∧
        RunVcpuInv st H.tcbs s' ⦄ := by
  have hT := h.1.choose_spec.choose_spec.tcbs
  have hcT := h.1.choose_spec.choose_spec.curT
  have hcur0 : CurNeW st (L.mem s (rTcbA r)) s := by
    by_cases h0 : L.mem s (rTcbA r) = 0#u64
    · intro _ _ e
      exact (hT _ hcT).ne0 (by show (L.curW s).val = 0; rw [e.trans h0]; rfl)
    · obtain ⟨-, -, -, hst2⟩ := h.2.2.1.2.1.back r hr h0
      intro h0a _
      rcases hst2 with e | e
      · exact SchedAct.curNeR hs h.2.1 (by rw [e]; exact Or.inr rfl) (by rw [e]; exact not_runnable_reply) h0a
      · exact SchedAct.curNeR hs h.2.1 (by rw [e]; exact Or.inl (Or.inr (Or.inl rfl)))
          (by rw [e]; exact not_runnable_of_blocked (Or.inr (Or.inl rfl))) h0a
  refine WP.spec_mono (ipc.do_reply_transfer.bxiPC hA userOK G hGF hGD hGW (L.mem s (rTcbA r))
    (fun s1 => PC st (L.mem s (rTcbA r)) s1 ∧ RunVcpuInv st H.tcbs s1) (CcR st H Cs OS Vc ia ie Ac s0)
    (fun s1 a1 r1 i1 hb hr1 hi1 hrt hst hrv hp hc => ipc.reply_remove.pcrc hA _ I hc0 hks a1 r1 i1 hr1 hi1 hrt hst hp hc)
    (fun s1 t i Q R q hB hX hS hSg ht hi hi0 hiA hp hc => sporadic.unblock_check.pcrc _ I hc0 hks t i ht hi hi0 hiA hp hc)
    (fun s1 a1 snd ep badge grant1 rcv Q R hsnd hrcv q hB hX hS hSg hU hG1 hp hc =>
      WP.spec_mono (WP.spec_and (ipc.do_ipc_transfer.pcrc hA _ a1 P0 hSA hTS hc hsnd hrcv q hp)
        (hXGt s1 a1 snd ep badge grant1 rcv hc hG1)) fun _ ⟨⟨xp, pc⟩, xg⟩ => ⟨⟨xp, xg⟩, pc⟩)
    (fun s1 a1 rcv snd hb hr' hsnd hp =>
      faults.handle_fault_reply.pcrc _ s1 a1 rcv snd hb.1.choose_spec.choose_spec hr' hp)
    (fun s1 i v hb hi hst _ hp => sched.set_thread_state.pcrc _ s1 i v hb hi hst hp)
    (fun s1 i hb hi hp => wr_fault.pcrc _ s1 i hb hi hp)
    hTLC s a ct r grant h hr hct hRV hG rfl ⟨⟨hs, hcur0⟩, hRV⟩ W) fun _ hh => ⟨hh.1, hh.2.1.1, hh.2.2⟩

end Fl4ProofsA64.P1.W7.R.ST
