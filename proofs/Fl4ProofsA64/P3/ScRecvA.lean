/-
P3 (aarch64, A64-P3-MCS gen 9): **the SC tails of `receive_signal` and `complete_signal`** on `SchedSRA` (ruling
01:09Z gen-9 item 1; the IPC line's `SchedOpsA.recvTail` / `.completeTail`, x86 `P3/ScTails`' `recvTail_refines` /
`completeTail_refines` through `DonateHyp`).

* **`rustRecvTailA` / `rustCompleteTailA`** and **`specRecvTailA` / `specCompleteTailA`**: the IPC line's
  `rustRecvTail` / `rustCompleteTail` / `specRecvTail` / `specCompleteTail` (`P3/SchedOpsA` on `par/a64-p3-ipc`), the
  same texts (`rfl` at the join), with the FL4 bodies after the donation named (`recvBodyA`, `completeBodyA`).
* **`recv_body_eqA`**: FL4's body after the donation is `notification::unblock_sporadic t` (the `cur_sc` test and
  the sporadic test commute; for a null SC both are no-ops). **`complete_body_eqA`**: the complete body is the same
  guarded by `t.SC = n.SC`. **`complete_spec_eqA`**: the spec's complete body is `if_sporadic_cur_sc_test_refill_
  unblock_check` of `t`'s SC guarded by `scOpt = ntfn_sc`.
* **`optScA_eq_of`**: the renamed SC words are injective off `idle_sc_ptr` (`ScInvA.ntfnIdle` excludes it for a
  notification's word).
* **`SchedSRN.offW`**: a word off every TCB of `Z.T`, off the kernel-state block and off the SC footprint lies off
  the donation's write set (gen 9's `maybe_donate_localA` `WritesIn`).
* **`recv_tail_localA`** / **`complete_tail_localA`** (`SchedOpsA.recvTail` / `.completeTail`, local case, every
  donation case selected by the words as `wake_tail_localA`): single spec outcome, `SchedSRA` after with new release
  lists. (Gen 10) corollaries of **`recv_tail_frameA`** / **`complete_tail_frameA`**, the same with the frame `MFrA`
  (`P3/ScSWrA`).

No named premise. Hypotheses: as `wake_tail_localA` (`hon` / `hd`, `DonLocalA` unfolded: **stop-first finding, gen 9** — IPC's
`recvTail` / `completeTail` contracts take neither; the receiver is the current thread at both call sites, so `hon`
is `SchedSRA.curOn`, and the donation clause is the one `wakeTail` takes since IPC gen 8); for `complete_tail_localA`
the placement of the notification's `SC` word (`hnA` / `hnS` / `hnT` / `hnK`: aligned, off the SC footprint, every
TCB of `Z.T` and the kernel-state block — IPC's `NPlaced` with `Z.th`), read across the donation.
-/
import Fl4ProofsA64.P3.ScRetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The texts -/

section Defs
variable {S A : Type} (st : machine.Store S) (ar : machine.Arch A)

/-- FL4's receive tail after the donation (the IPC line's `rustRecvTail` body). -/
def recvBodyA (s3 : S) (a1 : A) (t : obj.Tcb) : Result (S × A) := do
  let i ← obj.Tcb.sc st t s3
  let s4 ← sched.cur_sc st s3
  let b1 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc i s4
  if b1
  then
    let b2 ← sporadic.sc_sporadic st s3 i
    if b2
    then
      let s5 ← sporadic.unblock_check st s3 i
      ok (s5, a1)
    else ok (s3, a1)
  else ok (s3, a1)

/-- The IPC line's `rustRecvTail`. -/
def rustRecvTailA (s : S) (a : A) (t : obj.Tcb) (n : U64) : Result (S × A) := do
  let (s3, a1) ← notification.maybe_donate_sched_context st ar s a t n
  recvBodyA st s3 a1 t

/-- FL4's complete tail after the donation (the IPC line's `rustCompleteTail` body). -/
def completeBodyA (s3 : S) (a1 : A) (t : obj.Tcb) (n : U64) : Result (S × A) := do
  let i1 ← obj.Tcb.sc st t s3
  let b2 ← sporadic.sc_sporadic st s3 i1
  if b2
  then
    let i2 ← obj.Ntfn.sc st n s3
    if i1 = i2
    then
      let s4 ← sched.cur_sc st s3
      let b3 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc i1 s4
      if b3
      then
        let s5 ← sporadic.unblock_check st s3 i1
        ok (s5, a1)
      else ok (s3, a1)
    else ok (s3, a1)
  else ok (s3, a1)

/-- The IPC line's `rustCompleteTail`. -/
def rustCompleteTailA (s : S) (a : A) (t : obj.Tcb) (n : U64) : Result (S × A) := do
  let (s3, a1) ← notification.maybe_donate_sched_context st ar s a t n
  completeBodyA st s3 a1 t n

end Defs

section Spec
open Fl4SpecA64

/-- The IPC line's `specRecvTail` (`receive_signal`'s active branch after the badge). -/
def specRecvTailA (tptr ntfnptr : ObjRef) : SMonad Unit Unit := do
  maybeDonateSc tptr ntfnptr
  let scPtr ← getTcbObjRef Tcb.tcbSchedContext tptr
  ifSporadicCurScTestRefillUnblockCheck scPtr

/-- The spec's complete body after the donation. -/
def completeSpecBodyA (scOpt : Option ObjRef) (ntfnptr : ObjRef) : SMonad Unit Unit :=
  Fl4Spec.NonDet.maybeM (fun scp => do
      let sc ← getSchedContext scp
      Fl4Spec.NonDet.when sc.scSporadic <| do
        let ntfnScp ← getNtfnObjRef Notification.ntfnSc ntfnptr
        let curScPtr ← Fl4Spec.NonDet.gets fun s : State Unit => s.curSc
        Fl4Spec.NonDet.when (scOpt = ntfnScp ∧ scp ≠ curScPtr) <| refillUnblockCheck scp)
    scOpt

/-- The IPC line's `specCompleteTail`. -/
def specCompleteTailA (tptr ntfnptr : ObjRef) : SMonad Unit Unit := do
  maybeDonateSc tptr ntfnptr
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext tptr
  completeSpecBodyA scOpt ntfnptr

/-- **The spec's complete body** (module docstring). -/
theorem complete_spec_eqA {σ : State Unit} {n : ObjRef} {z : Notification}
    (hkn : σ.kheap n = some (.notification z)) (scOpt : Option ObjRef)
    (hsc : ∀ p, scOpt = some p → ∃ y k, σ.kheap p = some (.schedContext y k)) :
    completeSpecBodyA scOpt n σ =
      if scOpt = z.ntfnSc then ifCondRefillUnblockCheck (Z := Unit) scOpt (some false) (some false) σ
      else ({((), σ)}, False) := by
  unfold completeSpecBodyA
  cases scOpt with
  | none =>
    unfold ifCondRefillUnblockCheck
    simp only [Fl4Spec.NonDet.maybeM]
    split_ifs <;> rfl
  | some p =>
    obtain ⟨y, k, hy⟩ := hsc p rfl
    rw [ifCond_eqA hy false]
    simp only [Fl4Spec.NonDet.maybeM]
    rw [nd_bind_oneSc (getSchedContext_eqA hy)]
    by_cases e1 : y.scSporadic = true
    · simp only [Fl4Spec.NonDet.when, e1, if_true]
      rw [nd_bind_oneSc (getNtfnSc_eqSc hkn), nd_gets_bindSc]
      by_cases e2 : some p = z.ntfnSc <;> by_cases e3 : p = σ.curSc <;>
        simp [Fl4Spec.NonDet.pure, e1, e2, e3]
    · simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure, e1]

end Spec

/-- **Renamed SC words are injective off `idle_sc_ptr`** (module docstring). -/
theorem optScA_eq_of {m : Fl4SpecA64.McState} {w1 w2 : U64} (h : optScA m w1 = optScA m w2)
    (hi : optScA m w2 ≠ some Fl4SpecA64.idleScPtr) : w1 = w2 := by
  unfold optScA at h hi
  by_cases e2 : w2 = 0#u64
  · rw [if_pos e2] at h
    by_cases e1 : w1 = 0#u64
    · rw [e1, e2]
    · rw [if_neg e1] at h; cases h
  · rw [if_neg e2] at h hi
    by_cases e1 : w1 = 0#u64
    · rw [if_pos e1] at h; cases h
    · rw [if_neg e1] at h
      exact scRenA_eq_of (Option.some.inj h) (by rw [Option.some.inj h]; exact fun e => hi (by rw [e]))

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The receive body is the sporadic unblock** (module docstring). -/
theorem recv_body_eqA (s3 : S) (a1 : A) (t : obj.Tcb) :
    recvBodyA st s3 a1 t = (do let s5 ← notification.unblock_sporadic st s3 t; ok (s5, a1)) := by
  unfold recvBodyA notification.unblock_sporadic
  rw [eq_of_spec_fd (obj.Tcb.sc.spec s3 t), eq_of_spec_fd (sched.cur_sc.spec s3)]
  simp only [bind_ok, sc_ne_eqA, sc_sporadic_eq]
  split_ifs <;> simp_all

/-- **The complete body is the guarded sporadic unblock** (module docstring). -/
theorem complete_body_eqA (s3 : S) (a1 : A) (t n : U64) :
    completeBodyA st s3 a1 t n = if L.mem s3 (scA t) = L.mem s3 (nScSc n) then
      (do let s5 ← notification.unblock_sporadic st s3 t; ok (s5, a1)) else ok (s3, a1) := by
  unfold completeBodyA notification.unblock_sporadic
  rw [eq_of_spec_fd (obj.Tcb.sc.spec s3 t), eq_of_spec_fd (ntfn_sc_specSc s3 n),
    eq_of_spec_fd (sched.cur_sc.spec s3)]
  simp only [bind_ok, sc_ne_eqA, sc_sporadic_eq]
  split_ifs <;> simp_all

/-- **A word off the TCBs, the block and the SC footprint is off the donation's write set** (module docstring). -/
theorem SchedSRN.offW {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hnS : ¬ ScFootA Z.C m σ b) (hnT : ∀ u ∈ Z.T, b.val < u.val ∨ u.val + 4096 ≤ b.val)
    (hnK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val) :
    ¬ (b = scTcbA sc ∨ b = scA t ∨ L.QFoot s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨
        b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcp : (L.cpu s).val < 128 := by have := (hcs _).1 H.sch.cpuCs; omega
  have hf := H.ksFit
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → b ≠ wa u K := by
    intro u hu K hK e
    have hT := H.core.tcbs u hu
    have hfit := hT.fits
    have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; omega
    have := hnT u hu
    rw [e, hv] at this; omega
  have nw : ∀ o : U64, o.val < 4288 → b ≠ L.nodeAt s (L.cpu s) o := by
    intro o ho e
    have hv := nodeAt_valSc (s := s) hf hcp ho
    unfold ksSizeA at hf hnK
    rw [e, hv] at hnK; omega
  have hW : ∀ w ∈ t :: Z.R (L.cpu s), w ∈ Z.T := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact (H.relAct w hw).1
  rintro (e | e | (⟨w, hw, e | e⟩ | ⟨o, -, ho, -, e⟩ | e | ⟨o, -, ho, -, e⟩) | e)
  · obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hsc
    have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
    exact hnS (by rw [e, scTcbA_eqSc]; exact ⟨sc, hsc, x, n, hk, hx.in_obj h24.2⟩)
  · exact tw t ht 3464#u64 (by simp) e
  · exact tw w (hW w hw) 3480#u64 (by simp) e
  · exact tw w (hW w hw) 3488#u64 (by simp) e
  · exact nw o ho e
  · exact tw t ht 3592#u64 (by simp) e
  · exact nw o ho e
  · exact nw _ (by simp [layout.node.REPROGRAM]) e

/-- **The receive tail, local case** (module docstring; gen 10: with the frame `MFrA`). -/
theorem recv_tail_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hd : ∀ sc, L.mem s (nScSc n) = sc → sc ≠ 0#u64 → sc ∈ Z.C ∧ L.mem s (scCoreA sc) = L.cpu s) :
    rustRecvTailA st ar s a t n ⦃ r => r.2 = a ∧ ∃ σ' R',
      specRecvTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  have tail : ∀ s3 a3 (σ3 : Fl4SpecA64.State Unit) R3, SchedSRA st { Z with R := R3 } m κ s3 σ3 →
      MFrA (st := st) Z m s s3 σ σ3 →
      (specPtr t ∈ σ3.releaseQueue → ∀ y k, σ3.kheap (scNameA m (L.mem s3 (scA t))) = some (.schedContext y k) →
        Fl4SpecA64.refillReady σ3.curTime (Fl4SpecA64.refillHd y) = false) →
      Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n) σ = ({((), σ3)}, False) → a3 = a →
      recvBodyA st s3 a3 t ⦃ r => r.2 = a ∧ ∃ σ' R',
        specRecvTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
    intro s3 a3 σ3 R3 H3 F3 hrq3 hd3 ha3
    obtain ⟨x3, hkt3, hsc3⟩ := H3.sch.tcb t ht
    rw [recv_body_eqA]
    refine WP.spec_bind (unblock_sporadic_SRA H3 ht false hrq3) ?_
    rintro s5 ⟨σ', h3, H', F⟩
    rw [WP.spec_ok]
    refine ⟨ha3, σ', R3, ?_, H', F3.trans (F.mfr H3.toSchedSRN) rfl rfl⟩
    have h3' : Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (optScA m (L.mem s3 (scA t))) σ3 =
        ({((), σ')}, False) := h3
    unfold specRecvTailA Fl4SpecA64.getTcbObjRef
    rw [nd_bind_oneSc hd3, nd_bind_oneSc (threadGet_eqSc _ hkt3), hsc3]
    exact h3'
  unfold rustRecvTailA
  have nodon : (L.mem s (scA t) ≠ 0#u64 ∨ L.mem s (nScSc n) = 0#u64 ∨
      (L.mem s (nScSc n) ∈ Z.C ∧ L.mem s (scTcbA (L.mem s (nScSc n))) ≠ 0#u64)) →
      (do
        let (s3, a1) ← notification.maybe_donate_sched_context st ar s a t n
        recvBodyA st s3 a1 t) ⦃ r => r.2 = a ∧ ∃ σ' R',
        specRecvTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
    intro hno
    refine WP.spec_bind (maybe_donate_nodonateA H a t n ht hN hno) ?_
    rintro r ⟨rfl, hd0⟩
    exact let_pairSc s a (fun s3 a1 => recvBodyA st s3 a1 t) _ (tail s a σ Z.R H (MFrA.refl Z m s σ) (fun h => absurd h hnq) hd0 rfl)
  by_cases h0 : L.mem s (scA t) = 0#u64
  · by_cases h1 : L.mem s (nScSc n) = 0#u64
    · exact nodon (Or.inr (Or.inl h1))
    · obtain ⟨hC, hc⟩ := hd _ rfl h1
      by_cases h2 : L.mem s (scTcbA (L.mem s (nScSc n))) = 0#u64
      · refine WP.spec_bind (maybe_donate_localA H a hmb ht hon hN hst hnqs hnq hrunt h0 rfl h1 hC h2 hc) ?_
        rintro r ⟨hra, σ3, R', hd3, -, hrel3, -, hTsc3, -, -, -, hK3, hwM, H3⟩
        obtain ⟨s3, a3⟩ := r
        dsimp only at hra H3 hwM
        refine let_pairSc s3 a3 (fun s3 a1 => recvBodyA st s3 a1 t) _
          (tail s3 a3 σ3 R' H3 (H.toSchedSRN.don_mfr hC ht hwM hK3) ?_ hd3 hra)
        intro hm y k hy
        obtain ⟨x3, hkt3, hsc3⟩ := H3.sch.tcb t ht
        rw [scNameA_of_optSc (hsc3.symm.trans (hTsc3 x3 hkt3))] at hy
        exact hrel3 hm y k hy
      · exact nodon (Or.inr (Or.inr ⟨hC, h2⟩))
  · exact nodon (Or.inl h0)

/-- **The receive tail, local case** (module docstring). -/
theorem recv_tail_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hd : ∀ sc, L.mem s (nScSc n) = sc → sc ≠ 0#u64 → sc ∈ Z.C ∧ L.mem s (scCoreA sc) = L.cpu s) :
    rustRecvTailA st ar s a t n ⦃ r => r.2 = a ∧ ∃ σ' R',
      specRecvTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ⦄ :=
  WP.spec_mono (recv_tail_frameA H a hmb ht hon hN hst hnqs hnq hrunt hd)
    fun _ ⟨e1, σ', R', e2, H', _⟩ => ⟨e1, σ', R', e2, H'⟩

/-- **The complete tail, local case** (module docstring; gen 10: with the frame `MFrA`). -/
theorem complete_tail_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hd : ∀ sc, L.mem s (nScSc n) = sc → sc ≠ 0#u64 → sc ∈ Z.C ∧ L.mem s (scCoreA sc) = L.cpu s)
    (hnA : Aligned (nScSc n)) (hnS : ¬ ScFootA Z.C m σ (nScSc n))
    (hnT : ∀ u ∈ Z.T, (nScSc n).val < u.val ∨ u.val + 4096 ≤ (nScSc n).val)
    (hnK : (nScSc n).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (nScSc n).val) :
    rustCompleteTailA st ar s a t n ⦃ r => r.2 = a ∧ ∃ σ' R',
      specCompleteTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  have tail : ∀ s3 a3 (σ3 : Fl4SpecA64.State Unit) R3, SchedSRA st { Z with R := R3 } m κ s3 σ3 →
      MFrA (st := st) Z m s s3 σ σ3 →
      (specPtr t ∈ σ3.releaseQueue → ∀ y k, σ3.kheap (scNameA m (L.mem s3 (scA t))) = some (.schedContext y k) →
        Fl4SpecA64.refillReady σ3.curTime (Fl4SpecA64.refillHd y) = false) →
      Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n) σ = ({((), σ3)}, False) → a3 = a →
      NtfnScEqA m n (L.mem s3) σ3 →
      completeBodyA st s3 a3 t n ⦃ r => r.2 = a ∧ ∃ σ' R',
        specCompleteTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
    intro s3 a3 σ3 R3 H3 F3 hrq3 hd3 ha3 hN3
    obtain ⟨x3, hkt3, hsc3⟩ := H3.sch.tcb t ht
    obtain ⟨z3, hkn3, hz3⟩ := hN3
    have hscx : ∀ p, optScA m (L.mem s3 (scA t)) = some p → ∃ y k, σ3.kheap p = some (.schedContext y k) :=
      fun p hp => let ⟨y, k, hy, _⟩ := H3.inv.back _ x3 p hkt3 (hsc3.trans hp); ⟨y, k, hy⟩
    have hsp : specCompleteTailA (specPtr t) (specPtr n) σ =
        (if optScA m (L.mem s3 (scA t)) = z3.ntfnSc then Fl4SpecA64.ifCondRefillUnblockCheck (Z := Unit)
          (optScA m (L.mem s3 (scA t))) (some false) (some false) σ3 else ({((), σ3)}, False)) := by
      unfold specCompleteTailA Fl4SpecA64.getTcbObjRef
      rw [nd_bind_oneSc hd3, nd_bind_oneSc (threadGet_eqSc _ hkt3), hsc3, complete_spec_eqA hkn3 _ hscx]
    rw [complete_body_eqA]
    by_cases ew : L.mem s3 (scA t) = L.mem s3 (nScSc n)
    · rw [if_pos ew]
      refine WP.spec_bind (unblock_sporadic_SRA H3 ht false hrq3) ?_
      rintro s5 ⟨σ', h3, H', F⟩
      rw [WP.spec_ok]
      refine ⟨ha3, σ', R3, ?_, H', F3.trans (F.mfr H3.toSchedSRN) rfl rfl⟩
      rw [hsp, if_pos (by rw [hz3, ew])]
      exact h3
    · rw [if_neg ew, WP.spec_ok]
      refine ⟨ha3, σ3, R3, ?_, H3, F3⟩
      rw [hsp, if_neg (fun h => ew (optScA_eq_of (h.trans hz3)
        (by rw [← hz3]; exact H3.inv.ntfnIdle _ z3 hkn3)))]
  unfold rustCompleteTailA
  have nodon : (L.mem s (scA t) ≠ 0#u64 ∨ L.mem s (nScSc n) = 0#u64 ∨
      (L.mem s (nScSc n) ∈ Z.C ∧ L.mem s (scTcbA (L.mem s (nScSc n))) ≠ 0#u64)) →
      (do
        let (s3, a1) ← notification.maybe_donate_sched_context st ar s a t n
        completeBodyA st s3 a1 t n) ⦃ r => r.2 = a ∧ ∃ σ' R',
        specCompleteTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
    intro hno
    refine WP.spec_bind (maybe_donate_nodonateA H a t n ht hN hno) ?_
    rintro r ⟨rfl, hd0⟩
    exact let_pairSc s a (fun s3 a1 => completeBodyA st s3 a1 t n) _
      (tail s a σ Z.R H (MFrA.refl Z m s σ) (fun h => absurd h hnq) hd0 rfl hN)
  by_cases h0 : L.mem s (scA t) = 0#u64
  · by_cases h1 : L.mem s (nScSc n) = 0#u64
    · exact nodon (Or.inr (Or.inl h1))
    · obtain ⟨hC, hc⟩ := hd _ rfl h1
      by_cases h2 : L.mem s (scTcbA (L.mem s (nScSc n))) = 0#u64
      · obtain ⟨z, hkn, hzs⟩ := hN
        refine WP.spec_bind (maybe_donate_localA H a hmb ht hon ⟨z, hkn, hzs⟩ hst hnqs hnq hrunt h0 rfl h1 hC h2 hc) ?_
        rintro r ⟨hra, σ3, R', hd3, -, hrel3, -, hTsc3, -, hkO, -, hK3, hwM, H3⟩
        obtain ⟨s3, a3⟩ := r
        dsimp only at hra H3 hwM
        have hnw : L.mem s3 (nScSc n) = L.mem s (nScSc n) :=
          hwM.2.2 _ hnA (H.toSchedSRN.offW hC ht hnS hnT hnK)
        have hN3 : NtfnScEqA m n (L.mem s3) σ3 := by
          refine ⟨z, ?_, by rw [hnw]; exact hzs⟩
          rw [hkO _ (fun e => by
              obtain ⟨xt, hkt, -⟩ := H.sch.tcb t ht
              rw [← e, hkn] at hkt; cases hkt)
            (fun e => by
              obtain ⟨xs, ns, hks, -⟩ := H.scr.sc _ hC
              rw [← e, hkn] at hks; cases hks)]
          exact hkn
        refine let_pairSc s3 a3 (fun s3 a1 => completeBodyA st s3 a1 t n) _
          (tail s3 a3 σ3 R' H3 (H.toSchedSRN.don_mfr hC ht hwM hK3) ?_ hd3 hra hN3)
        intro hm y k hy
        obtain ⟨x3, hkt3, hsc3⟩ := H3.sch.tcb t ht
        rw [scNameA_of_optSc (hsc3.symm.trans (hTsc3 x3 hkt3))] at hy
        exact hrel3 hm y k hy
      · exact nodon (Or.inr (Or.inr ⟨hC, h2⟩))
  · exact nodon (Or.inl h0)

/-- **The complete tail, local case** (module docstring). -/
theorem complete_tail_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hd : ∀ sc, L.mem s (nScSc n) = sc → sc ≠ 0#u64 → sc ∈ Z.C ∧ L.mem s (scCoreA sc) = L.cpu s)
    (hnA : Aligned (nScSc n)) (hnS : ¬ ScFootA Z.C m σ (nScSc n))
    (hnT : ∀ u ∈ Z.T, (nScSc n).val < u.val ∨ u.val + 4096 ≤ (nScSc n).val)
    (hnK : (nScSc n).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (nScSc n).val) :
    rustCompleteTailA st ar s a t n ⦃ r => r.2 = a ∧ ∃ σ' R',
      specCompleteTailA (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ⦄ :=
  WP.spec_mono (complete_tail_frameA H a hmb ht hon hN hst hnqs hnq hrunt hd hnA hnS hnT hnK)
    fun _ ⟨e1, σ', R', e2, H', _⟩ => ⟨e1, σ', R', e2, H'⟩

end

end

end Fl4ProofsA64.P3.Sched
