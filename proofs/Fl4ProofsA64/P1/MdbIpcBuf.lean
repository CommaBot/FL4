/-
P1 (aarch64, gen 113): **TCB SetIPCBuffer and Configure on `SysL ∧ SymL`** (Architect ruling of 2026-11-29 14:37Z,
item 2; unconditional on `RUN_VCPU`: no `RUN_VCPU (target) = 0` case fact).

* **`obj.Tcb.set_ipc_buffer.delR`**: the `IPC_BUFFER` write (offset 3512) of a 1024-aligned value keeps MdbDelIn's
  `DelR` and every `OS` slot word: `Cur0R` (QueueDecTcbV's `install_buffer.cur0` text), `SlotTy` / `VcTy` / `VcCap`
  / `IrqN` / `FrUb` along `OSKeep` (`VcTy` by `VcTy.keep`: no VCPU word, link word or buffer-slot word written),
  `Ty` by `TyK` (no `VsR` word), `SysL ∧ SymL` by MdbLiveX's **`SysL.dfT`** (no liveness word, `LvF.junk`; the new
  `IpcAl` from the value's alignment, every other `IPC_BUFFER` word kept).
* **`tcb.install_buffer.sysL`**: `install_buffer` from `DelR` keeps `SysL ∧ SymL`: MdbDelIn's `cdt.delete.delR` /
  MdbInsL's `cdt.delete.nullR` on the buffer slot (slot 2), the write, then (if `still_valid`) MdbInsL's
  `cdt.insert_with_cap.sysLVB` of the non-device frame into the buffer slot (**`soa_frame`**, **`InsC.frame`**, the
  `BufCap` case of MdbInsL's `cdt.insert_with_cap.bufF`; the destination covered by the invoked `Thread` cap), then
  `reschedule_required` (MdbLiveX's `sched.reschedule_required.dfK`, `SysL.dfT` with no liveness word) — `BXI` at the
  insert's end by QueueDelRv's `Cur0R.capw7` over MdbStepF's `insert_with_cap.lrF` cap-slot words.
* **`tcb.derive_for_buffer.buf`**: the returned address is 1024-aligned (`check_valid_ipc_buffer`, `bits::IPC_BUFFER
  = 10`, or `0`) and a nonzero source slot is the extra slot with a non-device frame (`derive_cap`, encodable).
* Arms: **`tcb.decode_set_ipc_buffer.sysL`** / **`tcb.decode_configure.sysL`** (the caller's restart by MdbDelIn's
  `tcb.restart_caller.delR`; Configure's CTable / VTable installs by MdbInsJ's `tcb.install_tcb_cap.delR` with
  MdbSetSpL's `derive_roots.tk`; errors at the stalled state by MdbLiveX's `SysL.df`), the `tcb.decode` and
  `decode_invocation` tops, **`DecArmLD3`** (`DecArmLD2` ∨ SetIPCBuffer ∨ Configure) and
  **`syscall.decode_invocation.armLD3`** (`armLD2` on the `DecArmLD2` arms; `armLD2` byte-identical, the ruled
  fallback: its proof `rcases`-splits two disjuncts).

`FrUb` (MdbFrUb) is carried in `DelIn` / `DelR` (kept by every step here); this module's posts are `SysL ∧ SymL`, so
the buffer insert's `JV` (`RunBuf` of a running target from `FrUb`) is not needed yet.

Named premises: none. Case facts: MdbDelIn's `DelIn` (every field owed at the entry layer, `FrUb` included).
-/
import Fl4ProofsA64.P1.MdbSetSpL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The `IPC_BUFFER` write -/

set_option maxHeartbeats 4000000 in
/-- **The `IPC_BUFFER` write of a 1024-aligned value keeps `DelR` and every `OS` slot word** (module docstring). -/
theorem obj.Tcb.set_ipc_buffer.delR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {t v : U64} (ht : t ∈ H.tcbs) (hv : v.val % 1024 = 0) :
    obj.Tcb.set_ipc_buffer st t s v ⦃ s' => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s' ∧ OSKeep st OS s s' ⦄ := by
  refine WP.spec_mono (obj.Tcb.set_ipc_buffer.wr s t v) fun s' e => ?_
  subst e
  obtain ⟨Ac1, hb1⟩ := R.jv.1.parts
  have q := hb1.1.choose_spec.choose_spec
  have hT1 := q.tcbs
  have hO := I.del.os
  have ha : Aligned (wa t 3512#u64) := field_aligned (hT1 t ht) (by simp) (by simp)
  have w : WritesIn st s (L.wr s (wa t 3512#u64) v) (· = wa t 3512#u64) := writesIn_wr ha
  have k : OSKeep st OS s (L.wr s (wa t 3512#u64) v) := OSKeep.of_off hO w fun y hy o ho h8 e =>
    ib_not_os q hO ht (by rw [ibWordA_eq, ← e]; exact (osw hO hy).2 o ho h8)
  obtain ⟨an, fr⟩ := fld_wr (K := 3512#u64) (v := v) hb1 ht (by simp) (by simp)
  have hct : L.curW s ∈ H.tcbs := q.curT
  have c0 : Cur0R st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0
      (L.wr s (wa t 3512#u64) v) :=
    ⟨Cur0.mk R.jv.1.1.1 (bxi_field hb1 ht (by simp) (by simp) (by simp) (by simp)) an.2.2
      (cscW_wr_field hT1 (q.nodes _ q.cur) ht (by simp) (by simp))
      (Or.inl (by rw [scA_eq]; exact fr _ hct _ (by simp) (by simp) (fun _ => by simp)))
      (Or.inl an.1) (Or.inl (by rw [stA_eq]; exact fr _ hct _ (by simp) (by simp) (fun _ => by simp)))
      (WritesIn.mono w fun _ hb => Or.inl (hb ▸ kw_field (Es := EH H) ht (by simp) (by simp) (by simp))),
      R.jv.1.1.2.wr_field hT1 ht (by simp) (by simp) (by simp) (by simp)⟩
  have vk : VsKeep st (L.ksb s0) Pt s (L.wr s (wa t 3512#u64) v) := VsKeep.of_w I.del.vr.al w fun b hb e =>
    out_ne_field (q.omega _ (I.del.vr.om b hb)) ht (hT1 t ht) (K := 3512#u64) (by simp) (by rw [e])
  have vt : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub (L.wr s (wa t 3512#u64) v) :=
    R.jv.2.keep ⟨L.ksb_wr _ _ _, fun b hb => w.mem_eq (R.jv.2.w hb).1 fun e =>
        out_ne_field (q.omega _ (R.jv.2.w hb).2.1) ht (hT1 t ht) (K := 3512#u64) (by simp) (by rw [e]),
      fun y hy => fr y hy 3664#u64 (by simp) (by simp) (fun _ => by simp),
      fun y hy => fr y hy 3672#u64 (by simp) (by simp) (fun _ => by simp),
      fun y hy => Or.inl (by
        rw [DPF.slot_cap_dec, DPF.slot_cap_dec, (k _ (I.del.vc.bcov y hy)).1, (k _ (I.del.vc.bcov y hy)).2.1])⟩
  have ia : IpcAl st H (L.wr s (wa t 3512#u64) v) := fun y hy => by
    by_cases e : y = t
    · subst e; rw [ibWordA_eq, L.mem_wr_same ha]; exact hv
    · rw [ibWordA_eq, fr y hy 3512#u64 (by simp) (by simp) (fun h => absurd h.symm e)]; exact R.sys.ipc y hy
  have lvN : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s (L.wr s (wa t 3512#u64) v) :=
    (LvF.wrT (LvC.of_blk hb1.blk) ht (K0 := 3512#u64) (by simp) (by simp) (j := 3512) (by simp)).junk
      (fun _ _ e => by obtain ⟨-, rfl⟩ := e; unfold LvO; omega) (fun _ _ e => False.elim e)
      (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)
  obtain ⟨y', sy'⟩ := SysL.dfT (Ko := ∅) (Bw := (· = wa t 3512#u64)) I.del.heap hO hb1 (Or.inr lvN)
    (fun _ h => absurd h (Set.notMem_empty _)) (fun b e => Or.inr ⟨t, ht, e⟩)
    (fun x hx b h1 h2 e => by
      subst e; exact ib_not_os q hO ht (Or.inr ⟨⟨x, hx, h1, h2⟩, Set.notMem_empty _⟩))
    R.sys R.sym ⟨w.mono fun b e => Or.inr e, lvN.mono (LvF.none_le _)⟩ ia
  exact ⟨⟨⟨⟨c0, R.jv.1.2.keep k⟩, vt⟩, I.tyk s _ R.ty vk, y', sy', R.vc.keepO k,
    IrqN.oka I.del.irq R.irq (OKA.of_osk k), R.fu.keepO k⟩, k⟩

/-! ## `install_buffer` -/

set_option maxHeartbeats 4000000 in
/-- **`install_buffer` from `DelR` keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.install_buffer.sysL {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {target slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hba : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ ptr size rights x1 x2 x3 x4,
      buffer.1 = .Frame ptr size rights false x1 x2 x3 x4) ∧ CapRt.EncWf buffer.1) :
    tcb.install_buffer st ar s a target slot baddr buffer ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have hx := R.slot I ht hi
  unfold tcb.install_buffer
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (cdt.delete.delR I R hx) (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨R1, n1⟩
  try simp only [uncurry_apply_pair] at R1 n1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨R1.sys, R1.sym⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target layout.tcb.SLOT_BUFFER) = .Null := okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (obj.Tcb.set_ipc_buffer.delR I R1 ht hba) ?_
  rintro s2 ⟨R2, k2⟩
  have hy2 : capA st s2 (slotIdx target layout.tcb.SLOT_BUFFER) = .Null := by rw [k2.capA hx.1]; exact hy0
  obtain ⟨c, src⟩ := buffer
  simp only at hbuf
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (tcb.still_valid.soa s2 target slot c src) fun b hb => ?_
  refine WP.spec_bind (Pₘ := fun s3 => SysL st H Cs OS ia ie s3 ∧ SymL st H Cs s3 ∧
    ∃ Ac', BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3) ?_ fun s3 h3 => ?_
  · split
    swap
    · exact (WP.spec_ok _).2 ⟨R2.sys, R2.sym, R2.jv.1.parts⟩
    rename_i hbt
    obtain ⟨hs0, hso, hst⟩ := hb hbt
    obtain ⟨hsO, ⟨ptr, size, rights, x1, x2, x3, x4, rfl⟩, hw⟩ := hbuf hs0
    obtain ⟨r', m', e', a', v', hsc⟩ := soa_frame hso
    have C : InsC (.Frame ptr size rights false x1 x2 x3 x4) (capA st s2 src) := by rw [hsc]; exact InsC.frame
    have hxy : src ≠ slotIdx target layout.tcb.SLOT_BUFFER := fun e => C.nn (by rw [e]; exact hy2)
    obtain ⟨Ac2, hb2⟩ := R2.jv.1.parts
    have nn := (R2.sys.sys.stz.1.1.mdbS.lnk I.del.os hsO).2
    unfold cdt.insert
    rw [capA_eq, bind_ok]
    refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.sysLVB I.del.heap I.del.os hb2 R2.sys R2.sym R2.vc hsO hx.1
      hxy (I.del.dcan _ hx) rfl hy2
      (Or.inr ⟨Or.inr ⟨ptr, size, rights, x1, x2, x3, x4, rfl⟩,
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩)
      ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw (fun h => by cases h) C
      (tcb_slot_notEptS I.del.heap ht hi (by simp [layout.tcb.SLOT_BUFFER])))
      (cdt.insert_with_cap.lrF I.del.os (LR.self s2) hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw nn)) ?_
    rintro s3 ⟨⟨b3, y3, -⟩, w3, -⟩
    exact ⟨b3, y3, (Cur0R.capw7 R2.jv.1.1 w3 fun _ h => h).bxi⟩
  obtain ⟨B3, Y3, Ac3, hb3⟩ := h3
  refine WP.spec_bind (sched.cur_thread.spec s3) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · refine WP.spec_bind (sched.reschedule_required.dfK s3 hb3.blk) fun s4 ⟨_, f4, l4⟩ => ?_
    obtain ⟨Q3, Rq3, q3⟩ := hb3.blk.1
    have hSg := hb3.blk.2.2.2.2
    refine (WP.spec_ok _).2 ?_
    exact SysL.dfT (Ko := ∅) (Bw := fun _ => False) I.del.heap I.del.os hb3 (Or.inr l4)
      (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => h.elim) (fun _ _ _ _ _ h => h) B3 Y3
      (DFB.ofDF (DF.ofKL f4 l4 (LvF.none_le _)))
      (B3.ipc.keep (IbK.of_w q3.tcbs f4 fun y hy hk => ib_not_kw8 q3 (fun c hc => absurd hc (Set.notMem_empty c))
        hSg.sub (fun e he => absurd he (Set.notMem_empty e)) hy (Or.inl hk)))
  · exact (WP.spec_ok _).2 ⟨B3, Y3⟩

/-! ## `derive_for_buffer` -/

/-- A zero `vptr &&& m` with `m = 2^10 - 1` is 1024-alignment. -/
theorem and_mask_mod {b m : U64} (hm : m.val = 2 ^ 10 - 1) (h : b.val &&& m.val = 0) : b.val % 1024 = 0 := by
  rw [hm, Nat.and_two_pow_sub_one_eq_mod] at h
  simpa using h

set_option maxHeartbeats 2000000 in
/-- **`derive_for_buffer`'s result** (module docstring). -/
theorem tcb.derive_for_buffer.buf (s : S) (baddr bslot : U64) :
    tcb.derive_for_buffer st s baddr bslot ⦃ r => ∀ c src, r = .Ok (c, src) → baddr.val % 1024 = 0 ∧
      (src ≠ 0#u64 → src = bslot ∧ (∃ ptr size rights x1 x2 x3 x4,
        c = .Frame ptr size rights false x1 x2 x3 x4) ∧ CapRt.EncWf c) ⦄ := by
  unfold tcb.derive_for_buffer
  split
  · rename_i h0
    rw [capA_eq, bind_ok]
    exact (WP.spec_ok _).2 fun c src e => by
      cases e
      exact ⟨by rw [h0]; rfl, fun h => absurd rfl h⟩
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (objects.derive_cap.wf s bslot _ (CapRt.decodeF_encWf _ _)) fun r hr => ?_
  rcases r with c' | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw := hr c' rfl
  cases c' <;> simp only [vspace.check_valid_ipc_buffer, error.illegal, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] <;>
    try exact (WP.spec_ok _).2 fun c src e => by cases e
  rename_i ptr size rights dev x1 x2 x3 x4
  cases dev
  · simp only [Bool.false_eq_true, ↓reduceIte, fl4_abi.consts.bits.IPC_BUFFER]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hm : i1.val = 2 ^ 10 - 1 := by simp_all
    simp only [lift, bind_ok]
    split
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      exact (WP.spec_ok _).2 fun c src e => by cases e
    · rename_i h0
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact (WP.spec_ok _).2 fun c src e => by
        cases e
        exact ⟨and_mask_mod hm (by simpa using h0), fun _ => ⟨rfl, ⟨_, _, _, _, _, _, _, rfl⟩, hw⟩⟩
  · simp

/-! ## The arms -/

/-- **An install step's continuation shape** (`delR_bind` with the continuation's invariant `Q2` implied by the
step's `Q1`). -/
theorem qq_bind {Q1 Q2 : S → Prop} {m : Result ((core.result.Result Unit error.Exc) × S × A)}
    {k : S → A → Result ((core.result.Result Unit error.Exc) × S × A)} (hm : m ⦃ r => Q1 r.2.1 ⦄)
    (hk : ∀ s' a', Q1 s' → k s' a' ⦃ r => Q2 r.2.1 ⦄) (hQ : ∀ s', Q1 s' → Q2 s') :
    (do
      let (r, s1, a1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => k s1 a1
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame error.Exc) residual
        ok (r1, s1, a1)) ⦃ r => Q2 r.2.1 ⦄ :=
  by
  refine WP.spec_bind hm ?_
  rintro ⟨r, s1, a1⟩ h1
  try simp only [uncurry_apply_pair]
  rcases r with _ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact hk s1 a1 h1
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 (hQ _ h1)

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`). -/
local macro "eleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)))

set_option hygiene false in
/-- An extra-slot read with its error leaf (its slot in `OS`). -/
local macro "xslotO" i:term "as" x:ident "," hO:ident : tactic => `(tactic| (
  refine WP.spec_bind (tcb.extra_with_length.memi _ $i _ (by simp)) ?_
  rintro r hx
  rcases r with $x:ident | e
  swap
  · eleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have $hO:ident : $x ∈ OS := P.ext $x (hx $x rfl).1 (hx $x rfl).2
  clear hx))

set_option hygiene false in
/-- `derive_for_buffer` with its error leaf. -/
local macro "dbuf" s:term "," b:term "," x:term : tactic => `(tactic| (
  refine WP.spec_bind (tcb.derive_for_buffer.buf $s $b $x) fun r hr => ?_
  rcases r with ⟨bc, bs⟩ | e
  swap
  · eleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hba, hbs⟩ := hr bc bs rfl))

set_option maxHeartbeats 4000000 in
/-- **SetIPCBuffer after the stall keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.decode_set_ipc_buffer.sysL {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_ipc_buffer st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_set_ipc_buffer
  xslotO 0#usize as x0, hO0
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun baddr _ => ?_
  dbuf s1, baddr, x0
  refine WP.spec_bind (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1) fun s2 ⟨_, R2⟩ => ?_
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  exact qq_bind (Q1 := fun x => SysL st H Cs OS ia ie x ∧ SymL st H Cs x)
    (Q2 := fun x => SysL st H Cs OS ia ie x ∧ SymL st H Cs x) (tcb.install_buffer.sysL (buffer := (bc, bs)) I R2 ht P.src hba fun h => by
      obtain ⟨e, hf, hw⟩ := hbs h; exact ⟨e ▸ hO0, hf, hw⟩)
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **Configure after the stall keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.decode_configure.sysL {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_configure
  xslotO 0#usize as x0, hO0
  xslotO 1#usize as x1, hO1
  xslotO 2#usize as x2, hO2
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun vdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun baddr _ => ?_
  dbuf s1, baddr, x2
  refine WP.spec_bind (tcb.derive_roots.tk s1 t cdata vdata x0 x1) fun r hr => ?_
  rcases r with ⟨cc, vc⟩ | e
  swap
  · eleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hcc, hvc⟩ := hr cc vc rfl
  refine WP.spec_bind (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1) fun s2 ⟨_, R2⟩ => ?_
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  have sl : ∀ s', DelR st H Cs OS Vc Ub Ac Ty ia ie s s' → SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
    fun _ R => ⟨R.sys, R.sym⟩
  refine qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x)
    (Q2 := fun x => SysL st H Cs OS ia ie x ∧ SymL st H Cs x) (tcb.install_tcb_cap.delR I R2 ht (by simp [layout.tcb.SLOT_CTABLE])
    (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hO0) (fun _ => hcc) (by simp [layout.tcb.SLOT_CTABLE]))
    (fun s3 a3 R3 => ?_) sl
  refine qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x)
    (Q2 := fun x => SysL st H Cs OS ia ie x ∧ SymL st H Cs x) (tcb.install_tcb_cap.delR I R3 ht (by simp [layout.tcb.SLOT_VTABLE])
    (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hO1) (fun _ => hvc) (by simp [layout.tcb.SLOT_VTABLE]))
    (fun s4 a4 R4 => ?_) sl
  exact qq_bind (Q1 := fun x => SysL st H Cs OS ia ie x ∧ SymL st H Cs x)
    (Q2 := fun x => SysL st H Cs OS ia ie x ∧ SymL st H Cs x) (tcb.install_buffer.sysL (buffer := (bc, bs)) I R4 ht P.src hba fun h => by
      obtain ⟨e, hf, hw⟩ := hbs h; exact ⟨e ▸ hO2, hf, hw⟩)
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB SetIPCBuffer keeps `SysL ∧ SymL`** (module docstring; `DelIn`). -/
theorem tcb.decode.setIpcBufL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetIPCBuffer) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 12
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_ipc_buffer.sysL I D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- **TCB Configure keeps `SysL ∧ SymL`** (module docstring; `DelIn`). -/
theorem tcb.decode.configureL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBConfigure) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 8
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_configure.sysL I D P B Y h1 d1 ds1 vk1

/-- **The Thread arm of `decode_invocation` at a `tcb.decode` label keeps `SysL ∧ SymL`** (the shared wrapper:
`decode_invocation`'s Thread arm is `tcb.decode`). -/
theorem syscall.decode_invocation.tcbL {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64}
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool)
    (buf : U64)
    (hd : ∀ (lbl' : U64) (call' : Bool), lbl' = lbl →
      tcb.decode st ar s a lbl' t { length := len, buf, call := call', slot, extra } ⦃ r =>
        SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (hd _ _ rfl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-! ## The decode top -/

/-- **The `decode_invocation` arms of `armLD3`** (module docstring): `DecArmLD2`, (gen 113) TCB SetIPCBuffer and
Configure. -/
def DecArmLD3 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD2 cap lbl ∨ ∃ t, cap = .Thread t ∧ (lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure)

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD3` arm** (module docstring): MdbSetSpL's `armLD2` on
the `DecArmLD2` arms, SetIPCBuffer / Configure over the decode's deletion inputs `DelIn`. -/
theorem syscall.decode_invocation.armLD3 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD3 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl | hl⟩
  · exact syscall.decode_invocation.armLD2 hA D P B Y hcap hfm hSA I a hc hrv hIB len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.tcbL B Y a len blk call don fp buf fun _ _ e =>
      tcb.decode.setIpcBufL hA I D P B Y (e.trans hl)) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩
  · exact WP.spec_mono (syscall.decode_invocation.tcbL B Y a len blk call don fp buf fun _ _ e =>
      tcb.decode.configureL hA I D P B Y (e.trans hl)) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
