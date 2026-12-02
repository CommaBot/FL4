/-
P3 (line mmuAD, gen 39): **X86VCPUEnableIOPort end to end at `JAtZV3`** — the extracted `vcpu.decode` at label
`X86VCPUEnableIOPort` (vcpu.rs l. 1007-1062 on VMX, `len ≥ 2`: `low = f & 0xffff`, `high = value & 0xffff`,
`low > high` → `InvalidArgument 0`; `ex[0]` null → `TruncatedMessage`; `ex[0]`'s cap not `IoPort` → `IllegalOperation`;
`IoPort first last prior` with `low < first` or `high > last` → `InvalidArgument 0`; else the walk of the VCPU list
(l. 1035-1045: `prior = 0` stalls and revokes nothing), `ex[0].set_cap(IoPort first last v)` (l. 1046),
`ports(s, v, low, high, false)` and `set_thread_state(ct, TS_RESTART)`) paired with the extended spec's
`decodeVcpuInvocation` (`.enableIoPort v (f &&& 0xffff) (x &&& 0xffff) (.ioPortCap first last) slot`, the same four
errors in the same order) and `performVcpuInvocationF (.enableIoPort …)` (`ioPortRevoke`, which does nothing:
`ioPortOwner = none`, decision Q2; then `vcpuUpdate v (setPorts lo hi false)`, reply `[]`), in `VDecPostC` form,
tail (a).

* Spec side: `zv_decode_eio_inv`, `zv_decode_eio_nil`, `zv_decode_eio_ill`, `zv_decode_eio_rng`, `zv_decode_eio_ok`,
  `zv_perform_eio`; `zv_absIo_ne`, `zv_sw16` (`setWidth 64 (ofNat 16 q) = q` below `2^16`).
* `zv_walk0`: the VCPU-list walk `decode_loop3` with `prior = 0` returns its state unchanged (each step reads the
  `NEXT` word only; `fuel` bounds it).
* **`JAtZV3.enableIoPortJ`**: the label at `JAtZV3`, VMX, `len ≥ 2`, under the scope **`IoFresh b c`** (gen 37:
  the cap's owner word is 0) and **the slot scope** `b = false → ex[0] = cslotAddr (pc, idx)` for a CNode `pc` of
  `Z.th` (the front end's extra-cap lookup, P3/JAtZV3EioFront), and `Canonical p` (the invoked cap's decoded
  pointer). The `set_cap` step is P3/JAtZV3SlotIo's `JAtZV3.ioOwnJ`, the bitmap step P3/JAtZV3VDio's `portsLoopJ`
  with `d = false`.

No named premise beyond those of `disableIoPortJ` ([P] `ZvVirtAgree arI`, `ARKeep arI AR`). No existing statement
changed.

mmuAD gen 42b41 (decision Q2, VIRT-PLAN.md §3.3.1): the spec's cap carries the owner and the perform writes it
(`ioPortSetOwner c v slot` = `setCap (ioPortCap first last (some v)) slot`, FL4's `ex[0].set_cap`). Statements
changed: `zv_absIo_ne`, `zv_decode_eio_ill` / `_rng` / `_ok` (the cap's owner `o`), **`zv_perform_eio`** (the
outcome after the owner write `σ1`, the cap with owner `none` = `IoFresh`), **`JAtZV3.enableIoPortJ`** (its post at
`VDecPostC … (Ipc.exAt ex 0)`: the spec's first extra cap's slot is FL4's `ex[0]` (`VCaps`), identified with the CNode
slot by `cslotAddr_inj`; `JAtZV3.ioOwnJ` gives the spec's owner write).
-/
import Fl4Proofs.P3.JAtZV3SlotIo
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The spec side -/

section
open Fl4Spec

theorem zv_decode_eio_inv (hvk : virtKind ≠ .svm) {args : List Data} (hl : 2 ≤ args.length) {f x : Word}
    (h0 : args.getD 0 0 = f) (h1 : args.getD 1 0 = x) (hgt : f &&& 0xffff > x &&& 0xffff) (v : ObjRef)
    (ec : List (Cap × CslotPtr)) :
    decodeVcpuInvocation (Z := Unit) 79 args v ec = NonDetE.throwError (.invalidArgument 0) := by
  have hn : ¬ args.length < 2 := by omega
  unfold decodeVcpuInvocation; rw [zv_label_eio]
  simp only [hvk, hn, h0, h1, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem zv_decode_eio_nil (hvk : virtKind ≠ .svm) {args : List Data} (hl : 2 ≤ args.length) {f x : Word}
    (h0 : args.getD 0 0 = f) (h1 : args.getD 1 0 = x) (hgt : ¬ f &&& 0xffff > x &&& 0xffff) (v : ObjRef) :
    decodeVcpuInvocation (Z := Unit) 79 args v [] = NonDetE.throwError .truncatedMessage := by
  have hn : ¬ args.length < 2 := by omega
  unfold decodeVcpuInvocation; rw [zv_label_eio]
  simp only [hvk, hn, h0, h1, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem zv_decode_eio_ill (hvk : virtKind ≠ .svm) {args : List Data} (hl : 2 ≤ args.length) {f x : Word}
    (h0 : args.getD 0 0 = f) (h1 : args.getD 1 0 = x) (hgt : ¬ f &&& 0xffff > x &&& 0xffff) (v : ObjRef)
    {cr : Cap} (hcr : ∀ a b o, cr ≠ .archObjectCap (.ioPortCap a b o)) (cp : CslotPtr) (rest : List (Cap × CslotPtr)) :
    decodeVcpuInvocation (Z := Unit) 79 args v ((cr, cp) :: rest) = NonDetE.throwError .illegalOperation := by
  have hn : ¬ args.length < 2 := by omega
  unfold decodeVcpuInvocation; rw [zv_label_eio]
  simp only [hvk, hn, h0, h1, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem zv_decode_eio_rng (hvk : virtKind ≠ .svm) {args : List Data} (hl : 2 ≤ args.length) {f x : Word}
    (h0 : args.getD 0 0 = f) (h1 : args.getD 1 0 = x) (hgt : ¬ f &&& 0xffff > x &&& 0xffff) (v : ObjRef)
    (fs ls : BitVec 16) (o : Option ObjRef) (cp : CslotPtr) (rest : List (Cap × CslotPtr))
    (hr : f &&& 0xffff < BitVec.setWidth 64 fs ∨ x &&& 0xffff > BitVec.setWidth 64 ls) :
    decodeVcpuInvocation (Z := Unit) 79 args v ((.archObjectCap (.ioPortCap fs ls o), cp) :: rest) =
      NonDetE.throwError (.invalidArgument 0) := by
  have hn : ¬ args.length < 2 := by omega
  unfold decodeVcpuInvocation; rw [zv_label_eio]
  simp only [hvk, hn, h0, h1, hgt, hr, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem zv_decode_eio_ok (hvk : virtKind ≠ .svm) {args : List Data} (hl : 2 ≤ args.length) {f x : Word}
    (h0 : args.getD 0 0 = f) (h1 : args.getD 1 0 = x) (hgt : ¬ f &&& 0xffff > x &&& 0xffff) (v : ObjRef)
    (fs ls : BitVec 16) (o : Option ObjRef) (cp : CslotPtr) (rest : List (Cap × CslotPtr))
    (hr : ¬ (f &&& 0xffff < BitVec.setWidth 64 fs ∨ x &&& 0xffff > BitVec.setWidth 64 ls)) :
    decodeVcpuInvocation (Z := Unit) 79 args v ((.archObjectCap (.ioPortCap fs ls o), cp) :: rest) =
      NonDetE.returnOk (.enableIoPort v (f &&& 0xffff) (x &&& 0xffff) (.ioPortCap fs ls o) cp) := by
  have hn : ¬ args.length < 2 := by omega
  unfold decodeVcpuInvocation; rw [zv_label_eio]
  simp only [hvk, hn, h0, h1, hgt, hr, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem zv_perform_eio {σ σ1 : State Unit} {v : ObjRef} {vs : VcpuState}
    (hk : σ1.kheap v = some (.archObj (.vcpu vs))) (lo hi : Word) (F L : IoPort) (sl : CslotPtr)
    (hs : setCap (Z := Unit) (.archObjectCap (.ioPortCap F L (some v))) sl σ = ({((), σ1)}, False)) :
    performVcpuInvocationF (Z := Unit) (.enableIoPort v lo hi (.ioPortCap F L none) sl) σ =
      ({([], Notif.updK σ1 v (.archObj (.vcpu (vs.setPorts lo hi false))))}, False) := by
  have hr : ioPortRevoke (Z := Unit) (.ioPortCap F L none) σ = ({((), σ)}, False) := rfl
  have ho : ioPortSetOwner (Z := Unit) (.ioPortCap F L none) v sl σ = ({((), σ1)}, False) := hs
  show ((ioPortRevoke (Z := Unit) (.ioPortCap F L none)) >>= fun _ => (ioPortSetOwner (Z := Unit) (.ioPortCap F L none)
    v sl) >>= fun _ => (vcpuUpdate (Z := Unit) v (VcpuState.setPorts lo hi false)) >>=
    fun _ => (pure [] : SMonad Unit (List Data))) σ = _
  rw [Notif.nd_bind_one hr, Notif.nd_bind_one ho, Notif.nd_bind_one (zv_vcpuUpdate_eq hk _)]
  rfl

end

theorem zv_absIo_ne {c : capability.Cap} (h : ∀ f l q, c ≠ .IoPort f l q) (a b : BitVec 16) (o : Option Fl4Spec.ObjRef) :
    absCap c ≠ .archObjectCap (.ioPortCap a b o) := by
  intro e
  cases c <;> simp [absCap] at e
  all_goals exact h _ _ _ rfl

theorem zv_sw16 {q : U64} (h : q.val < 2 ^ 16) : BitVec.setWidth 64 (BitVec.ofNat 16 q.val) = q.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UScalar.bv_toNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## The VCPU-list walk without a prior owner -/

theorem zv_walk0 {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
    (s : S) (a : A) (first last old fuel : U64) :
    vcpu.decode_loop3 st arI s a first last 0#u64 old fuel ⦃ r => r = (s, a) ⦄ := by
  unfold vcpu.decode_loop3
  apply loop.spec_decr_nat (measure := fun y : S × A × U64 × U64 => y.2.2.2.val)
    (inv := fun y => y.1 = s ∧ y.2.1 = a)
  · rintro ⟨s2, a2, o, fu⟩ ⟨e1, e2⟩
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    unfold vcpu.decode_loop3.body
    split
    · rename_i hne
      split
      · rename_i hfu
        have ho : ¬ o = 0#u64 := by simpa using hne
        step as ⟨fu1, hfu1⟩
        rw [if_neg ho, bind_ok]
        try dsimp only
        unfold vcpu.get
        simp only [lift, bind_ok]
        refine WP.spec_bind (P1.LawfulStore.read_spec s2 _) fun o1 _ => ?_
        rw [WP.spec_ok]
        refine ⟨rfl, rfl, ?_⟩
        show fu1.val < fu.val
        scalar_tac
      · rw [WP.spec_ok]
    · rw [WP.spec_ok]
  · exact ⟨rfl, rfl⟩

/-! ## The invocation -/

section
open Classical Fl4Proofs.P3.Vs
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64}

set_option maxHeartbeats 16000000 in
/-- **X86VCPUEnableIOPort at `JAtZV3`, VMX, `len ≥ 2`** (module docstring). -/
theorem VmBase.enableIoPortJ
    {Q : Set U64 → (U64 → List U64) → S → A → Fl4Spec.State Unit → Prop}
    (J : VmBase (L := L) arI V AR Z H Cs Ac Lst D s a σ)
    (hQ : ∀ a', AR a' σ.archState.x64CurrentCr3 → Q Ac Lst s a' σ) (hK : ARKeep arI AR)
    (hVA : ZvVirtAgree arI) (hvk : Fl4Spec.virtKind ≠ .svm) {p : U64} (hp : p ∈ V)  {len : U64} (hlen : 2 ≤ len.val)
    (call : Bool) (buf : U64) (ex : Array obj.Slot 3#usize) {sl : obj.Slot} {b : Bool}
    (hsl : Array.index_usize ex 0#usize = ok sl) (hbn : obj.Slot.is_null sl = ok b) {c : capability.Cap}
    (hc : b = false → obj.Slot.cap st sl s = ok c)
    (hsc : b = false → ∃ pc r idx, Z.th pc = some (.cnode r) ∧ idx.length = r ∧ sl = cslotAddr (pc.bv, idx))
    (hCore : ∀ a' ct first last prior lo hi pc r idx,
      Q Ac Lst s a' σ → Z.th pc = some (.cnode r) → idx.length = r →
      sl = cslotAddr (pc.bv, idx) → b = false → c = .IoPort first last prior →
      capV (L.mem s) sl = .IoPort first last prior →
      first.val < 65536 → last.val < 65536 → first.val ≤ last.val →
      lo.val ≤ hi.val → hi.val < 65536 →
      (do
        let old ← obj.ks_get st s layout.ks.VCPU_HEAD
        let (s3, a2) ← vcpu.decode_loop3 st arI s a' first last prior old layout.WALK_FUEL
        let s5 ← obj.Slot.set_cap st sl s3 (.IoPort first last p)
        let s6 ← vcpu.ports st s5 p lo hi false
        let s7 ← sched.set_thread_state st s6 ct sched.TS_RESTART
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s7, a2)) ⦃ res =>
          ∃ σ' Ac' Lst' s6, res.1 = .Ok () ∧
            Fl4Spec.performVcpuInvocationF (Z := Unit) (.enableIoPort p.bv lo.bv hi.bv
              (.ioPortCap (BitVec.ofNat 16 first.val) (BitVec.ofNat 16 last.val) (ioOwnerOf prior)) (pc.bv, idx)) σ =
                ({([], σ')}, False) ∧ Q Ac' Lst' s6 res.2.2 σ' ∧
            sched.set_thread_state st s6 ct sched.TS_RESTART = ok res.2.1 ⦄) :
    vcpu.decode st arI s a fl4_abi.label.X86VCPUEnableIOPort len p call buf ex ⦃ rr =>
      VDecPostQ st Q (VCaps Z.th (Ipc.exAt ex 0) b c) Ac Lst s σ fl4_abi.label.X86VCPUEnableIOPort len p call buf
        rr ⦄ := by
  have g0 : len > 0#u64 := by scalar_tac
  have g1 : len > 1#u64 := by scalar_tac
  have g2 : ¬ len < 2#u64 := by scalar_tac
  have B := J.base
  have hS := B.xtop.fin.1.1.1
  have hvt : L.mem s (vTcbA p) = 0#u64 ∨ L.mem s (vTcbA p) ∈ Z.T :=
    (J.extv.back p hp).imp id (fun h => B.thT _ h.1)
  unfold vcpu.decode
  refine WP.spec_bind (zv_vcpu_stall_id (arI := arI) hK hS a B.ar hvt) ?_
  rintro ⟨s1, a1⟩ ⟨e1, hAR1⟩
  try simp only [uncurry_apply_pair]
  try simp only at e1 hAR1
  subst s1
  have J1 := hQ _ hAR1
  obtain ⟨ct, hct, -⟩ := P1.spec_ex_fd (P1.sched.cur_thread.spec (st := st) s)
  rw [hct, bind_ok]
  obtain ⟨i, hi, hi2, -⟩ := hVA a1
  have h2 : ¬ i = 2#u64 := fun e => hvk (hi2.1 e)
  rw [hi, bind_ok]
  obtain ⟨f, hf, -⟩ := P1.spec_ex_fd (P0.msg.syscall_arg.p0 st s ct buf 0#u64 (P1.LawfulStore.total (st := st)))
  obtain ⟨x, hx, -⟩ := P1.spec_ex_fd (P0.msg.syscall_arg.p0 st s ct buf 1#u64 (P1.LawfulStore.total (st := st)))
  rw [if_pos g0, hf, bind_ok, if_pos g1, hx, bind_ok]
  have nSetTCB := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUSetTCB
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUSetTCB])
  have nWriteRegisters := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUWriteRegisters
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUWriteRegisters])
  have nFlushTLB := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUFlushTLB
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUFlushTLB])
  have nReadVMCS := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUReadVMCS
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUReadVMCS])
  have nWriteVMCS := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUWriteVMCS
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUWriteVMCS])
  have nReadVMCB := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUReadVMCB
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUReadVMCB])
  have nWriteVMCB := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUWriteVMCB
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUWriteVMCB])
  have nReadMSR := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUReadMSR
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUReadMSR])
  have nWriteMSR := zv_n fl4_abi.label.X86VCPUEnableIOPort fl4_abi.label.X86VCPUWriteMSR
    (by simp [fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUWriteMSR])
  simp only [if_neg nSetTCB, if_neg nWriteRegisters, if_neg nFlushTLB, if_neg nReadVMCS, if_neg nWriteVMCS,
    if_neg nReadVMCB, if_neg nWriteVMCB, if_neg nReadMSR, if_neg nWriteMSR, ↓reduceIte,
    if_neg h2, if_neg g2, lift, bind_ok, not_true_eq_false, decide_false]
  have hf0 : ∀ args : List Fl4Spec.Data, VArgs st s ct buf len args → args.getD 0 0 = f.bv :=
    fun args hA => hA.a0 (by omega) hf
  have hx1 : ∀ args : List Fl4Spec.Data, VArgs st s ct buf len args → args.getD 1 0 = x.bv :=
    fun args hA => hA.a1 (by omega) hx
  by_cases hlh : (f &&& 65535#u64) > (x &&& 65535#u64)
  · have hgt : f.bv &&& 0xffff > x.bv &&& 0xffff := by
      rw [← zv_mask_bv, ← zv_mask_bv]; exact (Sched.gt_bv _ _).1 hlh
    simp only [if_pos hlh, error.invalid_arg, bind_ok, WP.spec_ok]
    exact ⟨ct, hct, fun args ec hA _ => Or.inl ⟨_, .invalidArgument 0, rfl, rfl, by
      rw [zv_eio_bv, zv_decode_eio_inv hvk (by rw [hA.1]; exact hlen) (hf0 args hA) (hx1 args hA) hgt],
      rfl, J1⟩⟩
  have hle : ¬ f.bv &&& 0xffff > x.bv &&& 0xffff := by
    rw [← zv_mask_bv, ← zv_mask_bv]; exact fun h => hlh ((Sched.gt_bv _ _).2 h)
  have hlo : (f &&& 65535#u64).val ≤ (x &&& 65535#u64).val := by
    have := fun h => hlh ((gt_iff_lt).2 h); scalar_tac
  rw [if_neg hlh, hsl, bind_ok, hbn, bind_ok]
  cases b with
  | true =>
    rw [if_pos rfl]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    exact ⟨ct, hct, fun args ec hA hC => Or.inl ⟨_, .truncatedMessage, rfl, trivial, by
      rw [hC.1 rfl, zv_eio_bv, zv_decode_eio_nil hvk (by rw [hA.1]; exact hlen) (hf0 args hA) (hx1 args hA) hle],
      rfl, J1⟩⟩
  | false =>
    rw [if_neg Bool.false_ne_true, hc rfl, bind_ok]
    have ILL : (∀ f' l' q, c ≠ .IoPort f' l' q) →
        (do
          let r ← error.illegal Unit
          ok (r, s, a1)) ⦃ rr => VDecPostQ st Q (VCaps Z.th (Ipc.exAt ex 0) false c) Ac Lst s σ
            fl4_abi.label.X86VCPUEnableIOPort len p call buf rr ⦄ := by
      intro hni
      simp only [error.illegal, bind_ok, WP.spec_ok]
      refine ⟨ct, hct, fun args ec hA hC => Or.inl ⟨_, .illegalOperation, rfl, trivial, ?_, rfl, J1⟩⟩
      obtain ⟨cp, rest, hec, -⟩ := hC.2 rfl
      rw [hec, zv_eio_bv, zv_decode_eio_ill hvk (by rw [hA.1]; exact hlen) (hf0 args hA) (hx1 args hA) hle p.bv
        (zv_absIo_ne hni) cp rest]
    cases c
    case IoPort first last prior =>
      dsimp only
      obtain ⟨pc, r, idx, hpc, hidx, hsle⟩ := hsc rfl
      subst hsle
      have hcx : capV (L.mem s) (cslotAddr (pc.bv, idx)) = .IoPort first last prior := by
        have h' := hc rfl
        rw [slot_cap_eq] at h'
        exact capV_of_capAt h'
      have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
      have hwf : first.val < 2 ^ 16 ∧ last.val < 2 ^ 16 ∧ first.val ≤ last.val := by
        obtain ⟨c0, a0, hc0, hr0, -⟩ := B.xtop.rel.2.1.1.abs_cap hA
        have e := capV_of_capAt hc0
        rw [hcx] at e
        subst e
        exact hr0.1
      have hfs : BitVec.setWidth 64 (BitVec.ofNat 16 first.val) = first.bv := zv_sw16 hwf.1
      have hls : BitVec.setWidth 64 (BitVec.ofNat 16 last.val) = last.bv := zv_sw16 hwf.2.1
      have habs : absCap (.IoPort first last prior) =
          .archObjectCap (.ioPortCap (BitVec.ofNat 16 first.val) (BitVec.ofNat 16 last.val) (ioOwnerOf prior)) := rfl
      by_cases hl1 : (f &&& 65535#u64) < first
      · rw [if_pos hl1]
        simp only [error.invalid_arg, bind_ok, WP.spec_ok]
        refine ⟨ct, hct, fun args ec hA' hC => Or.inl ⟨_, .invalidArgument 0, rfl, rfl, ?_, rfl, J1⟩⟩
        obtain ⟨cp, rest, hec, -⟩ := hC.2 rfl
        rw [hec, habs, zv_eio_bv, zv_decode_eio_rng hvk (by rw [hA'.1]; exact hlen) (hf0 args hA') (hx1 args hA') hle
          p.bv _ _ _ cp rest (Or.inl (by rw [hfs, ← zv_mask_bv]; exact (Sched.lt_bv _ _).1 hl1))]
      rw [if_neg hl1]
      by_cases hl2 : (x &&& 65535#u64) > last
      · rw [if_pos hl2]
        simp only [error.invalid_arg, bind_ok, WP.spec_ok]
        refine ⟨ct, hct, fun args ec hA' hC => Or.inl ⟨_, .invalidArgument 0, rfl, rfl, ?_, rfl, J1⟩⟩
        obtain ⟨cp, rest, hec, -⟩ := hC.2 rfl
        rw [hec, habs, zv_eio_bv, zv_decode_eio_rng hvk (by rw [hA'.1]; exact hlen) (hf0 args hA') (hx1 args hA') hle
          p.bv _ _ _ cp rest (Or.inr (by rw [hls, ← zv_mask_bv]; exact (Sched.gt_bv _ _).1 hl2))]
      rw [if_neg hl2]
      have hr : ¬ (f.bv &&& 0xffff < BitVec.setWidth 64 (BitVec.ofNat 16 first.val) ∨
          x.bv &&& 0xffff > BitVec.setWidth 64 (BitVec.ofNat 16 last.val)) := by
        rw [hfs, hls, ← zv_mask_bv, ← zv_mask_bv]
        rintro (h | h)
        · exact hl1 ((Sched.lt_bv _ _).2 h)
        · exact hl2 ((Sched.gt_bv _ _).2 h)
      simp only [bind_ok]
      refine WP.spec_mono (hCore a1 ct first last prior (f &&& 65535#u64) (x &&& 65535#u64)
        pc r idx J1 hpc hidx rfl rfl rfl hcx hwf.1 hwf.2.1 hwf.2.2
        (by exact le_of_not_gt hlh) (zv_mask_lt x)) ?_
      rintro res ⟨σ', Ac', Lst', s6, hok, hperf, J6, h7⟩
      refine ⟨ct, hct, fun args ec hA' hC => ?_⟩
      obtain ⟨cp, rest, hec, hAc, hcxe⟩ := hC.2 rfl
      have hx0 : Ipc.exAt ex 0 = cslotAddr (pc.bv, idx) := by
        have h' := hsl
        rw [Ipc.index_exAt ex 0#usize (by decide)] at h'
        exact ok_inj h'
      have hcp : cp = (pc.bv, idx) := cslotAddr_inj B.xtop.rel.1 hAc hA (hcxe.trans hx0)
      subst hcp
      exact Or.inr ⟨.enableIoPort p.bv (f.bv &&& 0xffff) (x.bv &&& 0xffff)
        (.ioPortCap (BitVec.ofNat 16 first.val) (BitVec.ofNat 16 last.val) (ioOwnerOf prior)) (pc.bv, idx), [], s6, σ', Ac', Lst', hok,
        by rw [hec, habs, zv_eio_bv, zv_decode_eio_ok hvk (by rw [hA'.1]; exact hlen) (hf0 args hA') (hx1 args hA')
          hle p.bv _ _ _ (pc.bv, idx) rest hr],
        by rw [← zv_mask_bv, ← zv_mask_bv]; exact hperf, J6, Or.inl ⟨rfl, h7⟩⟩
    all_goals (dsimp only; exact ILL (fun f' l' q e => by cases e))

/-- **X86VCPUEnableIOPort at `JAtZV3`, VMX, `len ≥ 2`** (module docstring). -/
theorem JAtZV3.enableIoPortJ (J : JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s a σ) (hK : ARKeep arI AR)
    (hVA : ZvVirtAgree arI) (hvk : Fl4Spec.virtKind ≠ .svm) {p : U64} (hp : p ∈ V) (hcan : Canonical p)
    {vs : Fl4Spec.VcpuState} (hk : σ.kheap p.bv = some (.archObj (.vcpu vs))) {len : U64} (hlen : 2 ≤ len.val)
    (call : Bool) (buf : U64) (ex : Array obj.Slot 3#usize) {sl : obj.Slot} {b : Bool}
    (hsl : Array.index_usize ex 0#usize = ok sl) (hbn : obj.Slot.is_null sl = ok b) {c : capability.Cap}
    (hc : b = false → obj.Slot.cap st sl s = ok c) (hio : IoFresh b c)
    (hsc : b = false → ∃ pc r idx, Z.th pc = some (.cnode r) ∧ idx.length = r ∧ sl = cslotAddr (pc.bv, idx)) :
    vcpu.decode st arI s a fl4_abi.label.X86VCPUEnableIOPort len p call buf ex ⦃ rr =>
      VDecPostC (L := L) arI V X AR Z H Cs Ac Lst D s σ fl4_abi.label.X86VCPUEnableIOPort len p call buf b c (Ipc.exAt ex 0)
        rr ⦄ := by
  refine J.toB.enableIoPortJ (Q := fun Ac' Lst' => JAtZV3 (L := L) arI V X AR Z H Cs Ac' Lst' D) (fun _ h => J.archV h) hK hVA hvk hp hlen call buf ex hsl hbn hc hsc ?_
  intro a1 ct first last prior lo hi pc r idx J1 hpc hidx hsle hb0 hC hcx _ _ _ hlo hhi
  have hpr : prior = 0#u64 := hio hb0 first last prior hC
  subst prior sl
  obtain ⟨old, hold, -⟩ := P1.spec_ex_fd
    (P0.obj.ks_get.p0 st s layout.ks.VCPU_HEAD (P1.LawfulStore.total (st := st)))
  rw [hold, bind_ok]
  refine WP.spec_bind (zv_walk0 (arI := arI) s a1 first last old layout.WALK_FUEL) ?_
  rintro r3 rfl
  refine WP.spec_bind (J1.ioOwnJ hpc hidx hcx hp hcan) ?_
  rintro s5 ⟨σ5, hσ5, hvk5, J5, -, -⟩
  have hk5 : σ5.kheap p.bv = some (.archObj (.vcpu vs)) := by rw [hvk5 p hp]; exact hk
  have hop : ioOwnerOf p = some p.bv := by
    unfold ioOwnerOf
    rw [if_neg (fun h => J1.z2.zv.extv.nz p hp (UScalar.eq_of_val_eq (by rw [h]; rfl)))]
  have hσ5' : Fl4Spec.setCap (Z := Unit) (.archObjectCap (.ioPortCap (BitVec.ofNat 16 first.val)
      (BitVec.ofNat 16 last.val) (some p.bv))) (pc.bv, idx) σ = ({((), σ5)}, False) := by
    rw [← hop]; exact hσ5
  unfold vcpu.ports
  have J5' : JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s5 a1
      (Notif.updK σ5 p.bv (.archObj (.vcpu (vsIoLt vs lo.val lo.val false)))) := by
    rw [vsIoLt_self, v3_updK_self hk5]; exact J5
  refine WP.spec_bind (J5'.portsLoopJ hvk hp hhi false hk5 _ s5 lo le_rfl
    (by omega)) fun s6 J6 => ?_
  obtain ⟨s7, h7, -⟩ := P1.spec_ex_fd
    (P0.sched.set_thread_state.p0 st s6 ct sched.TS_RESTART (P1.LawfulStore.total (st := st)))
  rw [h7, bind_ok, WP.spec_ok]
  have eP : vsIoLt vs lo.val (hi.val + 1) false =
      vs.setPorts lo.bv hi.bv false :=
    vsIoLt_setPorts vs false (UScalar.bv_toNat lo).symm (by rw [UScalar.bv_toNat])
  rw [eP] at J6
  exact ⟨_, Ac, Lst, s6, rfl, zv_perform_eio hk5 _ _ _ _ _ hσ5', J6, h7⟩

end

end

end Fl4Proofs.P3
