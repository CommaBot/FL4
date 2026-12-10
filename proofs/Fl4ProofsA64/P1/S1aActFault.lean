import Fl4ProofsA64.P1.S1aActIpcR2
import Fl4ProofsA64.P1.S1aActIpcS2
import Fl4ProofsA64.P1.QueueEntryGaps

/-!
P1 (aarch64, A64-P1 Wave-28 slot 5): **`SchedAct` through the fault IPC** (`send_fault_ipc`, `handle_fault`) and the scheduling tail of
`do_reply_transfer` (`replyTailProg`), composed from the W27 step lemmas; no existing file is changed.

* **`faults.set_fault.inv`**: `set_fault` as a walk over a step-closed predicate (its writes are the words `3376 ≤ K < 3432` of one TCB).
  **`faults.set_fault.schedAct`**: `SchedAct` and the action / current / idle words are kept.
* **`faults.send_fault_ipc.schedAct`**: the fault IPC keeps `SchedAct` (`set_fault`, then `send_ipc.schedAct` of S1aActIpcS2). The sender is
  the current thread at the resume action (`hcur`, the entry paths of a fault); `b = false` leaves the state unchanged.
* **`faults.handle_fault.schedAct`**: `send_fault_ipc` with donation of the thread's SC, or the thread made inactive
  (`sched.set_thread_state.schedAct`).

Named premises: **[S] `hDonS`** (of `faults.send_fault_ipc.schedAct`, `faults.handle_fault.schedAct`): the `rcvAP` donation hook of
`send_ipc.schedAct` for the fault's endpoint (`DonHook`: `donate.schedActP` asks `BlkOK`, which does not hold at `s3` while the receiver is
still in the exception set), the same premise as `endpoint.send_ipc.schedAct`'s; vacuous when `can_donate = false`. No new [J] / [P] / [W].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {P3Ok : S → Prop}

/-- **`set_fault` as a walk over a step-closed predicate**: `set_fault` writes only the words `3376 ≤ K < 3432` of `t`; a predicate kept by
each such write is kept by the whole. -/
theorem faults.set_fault.inv {P : S → Prop} (s : S) (t : obj.Tcb) (f : error.Fault) (hP : P s)
    (W : ∀ (s₁ : S) (K v : U64), P s₁ → 3376 ≤ K.val → K.val < 3432 → K.val % 8 = 0 →
      P (L.wr s₁ (core.num.U64.wrapping_add t K) v)) :
    faults.set_fault st s t f ⦃ s' => P s' ⦄ := by
  unfold faults.set_fault
  refine WP.spec_bind (Pₘ := fun r : S × U64 × U64 × U64 × U64 => P r.1) ?_ ?_
  · split
    all_goals first | exact (WP.spec_ok _).2 hP | skip
    · refine WP.spec_bind (P0.error.LookupFault.encode.p0 _) ?_
      rintro ⟨lt, l0, l1⟩ -
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (obj.Tcb.set_lf_type.wr s t lt) fun s2 e2 => ?_
      subst e2
      have h2 := W s 3408#u64 lt hP (by simp) (by simp) (by simp)
      refine WP.spec_bind (obj.Tcb.set_lf_w0.wr _ t l0) fun s3 e3 => ?_
      subst e3
      have h3 := W _ 3416#u64 l0 h2 (by simp) (by simp) (by simp)
      refine WP.spec_bind (obj.Tcb.set_lf_w1.wr _ t l1) fun s4 e4 => ?_
      subst e4
      have h4 := W _ 3424#u64 l1 h3 (by simp) (by simp) (by simp)
      refine WP.spec_bind (Pₘ := fun _ : U64 => True) ?_ fun i _ => (WP.spec_ok _).2 h4
      split <;> exact (WP.spec_ok _).2 trivial
    · refine WP.spec_bind (Pₘ := fun _ : U64 => True) ?_ fun i _ => (WP.spec_ok _).2 hP
      split <;> exact (WP.spec_ok _).2 trivial
    · refine WP.spec_bind (Pₘ := fun _ : U64 => True) ?_ fun i _ => (WP.spec_ok _).2 hP
      split <;> exact (WP.spec_ok _).2 trivial
  · rintro ⟨s1, ty, w0, w1, w2⟩ hh
    try simp only [uncurry_apply_pair]
    simp only at hh
    refine WP.spec_bind (obj.Tcb.set_fault_type.spec s1 t ty) fun s2 e2 => ?_
    subst e2
    have h2 := W s1 3376#u64 ty hh (by simp) (by simp) (by simp)
    refine WP.spec_bind (obj.Tcb.set_fault_w0.wr _ t w0) fun s3 e3 => ?_
    subst e3
    have h3 := W _ 3384#u64 w0 h2 (by simp) (by simp) (by simp)
    refine WP.spec_bind (obj.Tcb.set_fault_w1.wr _ t w1) fun s4 e4 => ?_
    subst e4
    have h4 := W _ 3392#u64 w1 h3 (by simp) (by simp) (by simp)
    exact WP.spec_mono (obj.Tcb.set_fault_w2.wr _ t w2) fun s5 e5 => by
      subst e5; exact W _ 3400#u64 w2 h4 (by simp) (by simp) (by simp)

/-- **`set_fault` keeps `SchedAct`** and the action, current and idle words (the words it writes are TCB fields off `STATE` / `IN_QUEUES`). -/
theorem faults.set_fault.schedAct (s : S) (t : obj.Tcb) (f : error.Fault) (hT : TcbPlaced T) (ht : t ∈ T)
    (hcT : L.curW s ∈ T) (hN : NodePlaced st T s (L.cpu s)) (hs : SchedAct st s) :
    faults.set_fault st s t f ⦃ s' => SchedAct st s' ∧ L.actionW s' = L.actionW s ∧ L.curW s' = L.curW s ∧
      L.idleW s' = L.idleW s ⦄ := by
  refine WP.spec_mono (faults.set_fault.inv (P := fun s' => SchedAct st s' ∧ L.actionW s' = L.actionW s ∧
    L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ∧ NodePlaced st T s' (L.cpu s')) s t f
    ⟨hs, rfl, rfl, rfl, hN⟩ ?_) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  rintro s1 K v ⟨hs1, ea, ec, ei, hN1⟩ h1 h2 h3
  have hcT1 : L.curW s1 ∈ T := ec ▸ hcT
  obtain ⟨ea', ec', ei', -⟩ := wr_tcb_keys (K := K) (v := v) hT ht hN1 (by omega) h3 (by omega) (by omega)
  refine ⟨hs1.wrTcb hT hcT1 ht hN1 (by omega) h3 (by omega) (by omega), ea'.trans ea, ec'.trans ec, ei'.trans ei, ?_⟩
  rw [LawfulStore.cpu_wr]
  exact hN1.ksb (L.ksb_wr _ _ _)

/-- The donation hook of `endpoint.send_ipc.schedAct` (its `hDonS`), for the sender `t` and the endpoint `e`, as a predicate. -/
abbrev DonHook {A : Type _} (ar : machine.Arch A) (s : S) (a : A) (t e : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) : Prop :=
  ∀ (s3 : S) (i : U64) (r : S × A),
    SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
    (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
    (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
        if i2 = 0#u64 then do
            let i3 ← obj.Tcb.sc st t s3
            schedcontext.donate st ar s3 a i3 (L.epQ s e).head
          else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → SAK st s r.1

/-- **The fault IPC keeps `SchedAct`** (module docstring). **[S] `hDonS`**: `DonHook` at the state after `set_fault`, when the SC is donated. -/
theorem faults.send_fault_ipc.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (t : obj.Tcb)
    (handler : capability.Cap) (can_donate : Bool) (f : error.Fault)
    (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hct : CapTyped H Rp Nt handler) (hRV : RunVcpuInv st T s)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t)
    (hDonS : can_donate = true → ∀ (s1 : S) (e : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      faults.set_fault st s t f = ok s1 → H e = some .ep → DonHook (st := st) (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg)
        (Rp := Rp) (Scs := Scs) (Nt := Nt) (Ac := Ac) (Z := Z) ar s1 a t e Q R) :
    faults.send_fault_ipc st ar s a t handler can_donate f ⦃ r => SchedAct st r.2.1 ∧ (r.1 = false → r.2.1 = s) ⦄ := by
  have ht := hc.mem
  have q0 := h.1.choose_spec.choose_spec
  have hT := q0.tcbs
  unfold faults.send_fault_ipc
  split
  all_goals first | exact (WP.spec_ok _).2 ⟨hs, fun _ => rfl⟩ | skip
  rename_i p b x y g gr
  have hpH := hct.1 p b x y g gr rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (WP.spec_and
    (faults.set_fault.blk s t f h ht hU hc) (faults.set_fault.rv s t f hT ht)) (faults.set_fault.sc s t f hT ht))
    (faults.set_fault.schedAct s t f hT ht q0.curT (q0.nodes _ q0.cur) hs))) ?_
  rintro s1 ⟨eq1, ⟨⟨⟨h1, hU1, hc1⟩, rv1⟩, sc1⟩, hs1, ea1, ec1, -⟩
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
  refine WP.spec_bind (endpoint.send_ipc.schedAct hA hxf s1 a true false b g gr can_donate t p Q1 R1
    (fun s2 hH' hst e2 => (XG.faultG hG h hU hc) s1 p s2 eq1 hH' hst e2) q1 hB1 hX1 hS1 hSg1 hU1 hc1
    (fun e => by rw [sc1]; exact hdon e) hpH (hRV.rvSt rv1) hs1 (fun h0 => by rw [ec1]; exact hcur (by rw [← ea1]; exact h0))
    (fun hd s3 i r => hDonS hd s1 p Q1 R1 eq1 hpH s3 i r)) ?_
  rintro ⟨s2, a1⟩ h2
  exact (WP.spec_ok _).2 ⟨by simpa using h2, fun e => by cases e⟩

/-- **`handle_fault` keeps `SchedAct`**: the fault IPC to the thread's fault handler (donating its SC), else the thread made inactive.
**[S] `hDonS`**: as for `faults.send_fault_ipc.schedAct`, when the thread has an SC. -/
theorem faults.handle_fault.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (t : obj.Tcb)
    (f : error.Fault) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hU : UserOK st T Cs Ω H U s) (hc : CanBlock st T Ac s t)
    (hcap : obj.Tcb.slot t layout.tcb.SLOT_FAULT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t)
    (hDonS : L.mem s (scA t) ≠ 0#u64 → ∀ (s1 : S) (e : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      faults.set_fault st s t f = ok s1 → H e = some .ep → DonHook (st := st) (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg)
        (Rp := Rp) (Scs := Scs) (Nt := Nt) (Ac := Ac) (Z := Z) ar s1 a t e Q R) :
    faults.handle_fault st ar s a t f ⦃ r => SchedAct st r.1 ⦄ := by
  have ht := hc.mem
  have q0 := h.1.choose_spec.choose_spec
  unfold faults.handle_fault
  refine WP.spec_bind hcap fun sl hsl => ?_
  refine WP.spec_bind hsl fun c hct => ?_
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  have hdon : (i != 0#u64) = true → L.mem s (scA t) ≠ 0#u64 := fun e => by
    rw [← ei]; simpa using e
  refine WP.spec_bind (faults.send_fault_ipc.schedAct hA hxf s a t c (i != 0#u64) f hG h hU hc hct hRV hdon hs hcur
    (fun hd => hDonS (hdon hd))) ?_
  rintro ⟨b, s2, a2⟩ ⟨h2, e2⟩
  try simp only [WP.uncurry'_pair] at h2 e2
  simp only [uncurry_apply_pair]
  split
  · exact (WP.spec_ok _).2 h2
  · rename_i hb
    have e2' : s2 = s := e2 (by simpa using hb)
    subst e2'
    exact WP.spec_bind (sched.set_thread_state.schedAct s2 t sched.TS_INACTIVE q0 ht hs) fun s3 h3 => (WP.spec_ok _).2 h3

/-! ## The timeout fault of a thread that is not current -/

/-- **The fault IPC of a thread that is not current** (W28): `faults.send_fault_ipc.schedAct` with the sender not the current thread at the resume
action (`send_ipc.schedActN`); post: `SchedAct`, `b = false` leaves the state, and a sender that was not current at the resume action still
is not. **[S] `hDonS`** as for `send_fault_ipc.schedAct`, only when the SC is donated. -/
theorem faults.send_fault_ipc.schedActN {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (t : obj.Tcb)
    (handler : capability.Cap) (can_donate : Bool) (f : error.Fault)
    (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hct : CapTyped H Rp Nt handler) (hRV : RunVcpuInv st T s)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hs : SchedAct st s)
    (hDonS : can_donate = true → ∀ (s1 : S) (e : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      faults.set_fault st s t f = ok s1 → H e = some .ep → DonHook (st := st) (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg)
        (Rp := Rp) (Scs := Scs) (Nt := Nt) (Ac := Ac) (Z := Z) ar s1 a t e Q R) :
    faults.send_fault_ipc st ar s a t handler can_donate f ⦃ r => SchedAct st r.2.1 ∧ (r.1 = false → r.2.1 = s) ∧
      ((L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t) →
        (L.actionW r.2.1 = 0#u64 → L.idleW r.2.1 ≠ L.curW r.2.1 → L.curW r.2.1 ≠ t)) ⦄ := by
  have ht := hc.mem
  have q0 := h.1.choose_spec.choose_spec
  have hT := q0.tcbs
  unfold faults.send_fault_ipc
  split
  all_goals first | exact (WP.spec_ok _).2 ⟨hs, fun _ => rfl, fun hn => hn⟩ | skip
  rename_i p b x y g gr
  have hpH := hct.1 p b x y g gr rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (WP.spec_and
    (faults.set_fault.blk s t f h ht hU hc) (faults.set_fault.rv s t f hT ht)) (faults.set_fault.sc s t f hT ht))
    (faults.set_fault.schedAct s t f hT ht q0.curT (q0.nodes _ q0.cur) hs))) ?_
  rintro s1 ⟨eq1, ⟨⟨⟨h1, hU1, hc1⟩, rv1⟩, sc1⟩, hs1, ea1, ec1, ei1⟩
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
  refine WP.spec_bind (endpoint.send_ipc.schedActN hA hxf s1 a true false b g gr can_donate t p Q1 R1
    (fun s2 hH' hst e2 => (XG.faultG hG h hU hc) s1 p s2 eq1 hH' hst e2) q1 hB1 hX1 hS1 hSg1 hU1 hc1
    (fun e => by rw [sc1]; exact hdon e) hpH (hRV.rvSt rv1) hs1
    (fun hd s3 i r => hDonS hd s1 p Q1 R1 eq1 hpH s3 i r)) ?_
  rintro ⟨s2, a1⟩ h2
  refine (WP.spec_ok _).2 ⟨h2.1, (fun e => by cases e), fun hCN => h2.2 rfl (fun h0 hn => ?_)⟩
  rw [ea1] at h0; rw [ei1, ec1] at hn; rw [ec1]
  exact hCN h0 hn

/-- **`handle_timeout` of a thread that is not current keeps `PC`** (`SchedAct` and the thread not current at the resume action; the timeout fault does
not donate, so no `[S]`). -/
theorem faults.handle_timeout.pc {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (t : obj.Tcb)
    (f : error.Fault) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hU : UserOK st T Cs Ω H U s) (hc : CanBlock st T Ac s t)
    (hcap : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (hRV : RunVcpuInv st T s) (hP : PC st t s) :
    faults.handle_timeout st ar s a t f ⦃ r => PC st t r.1 ⦄ := by
  unfold faults.handle_timeout
  refine WP.spec_bind hcap fun sl hsl => ?_
  refine WP.spec_bind hsl fun c hct => ?_
  refine WP.spec_bind (faults.send_fault_ipc.schedActN hA hxf s a t c false f hG h hU hc hct hRV (fun e => by cases e) hP.1
    (fun e => by cases e)) ?_
  rintro ⟨b, s2, a2⟩ hh
  exact (WP.spec_ok _).2 ⟨hh.1, hh.2.2 hP.2⟩

/-- **The timeout fault of the replied-to thread keeps `PC`** (`RTail.timeout` for `PC`). -/
theorem RTail.timeoutPC {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (E : XferHyps st T Cs Ω H Sg Rp Scs Nt Z U P3Ok)
    {s : S} {a : A} {i : U64} {f : error.Fault} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (r : RTail st T Ac s i)
    (hU : UserOK st T Cs Ω H U s)
    (hcap : obj.Tcb.slot i layout.tcb.SLOT_TIMEOUT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (hRV : RunVcpuInv st T s) (hP : PC st i s) :
    faults.handle_timeout st ar s a i f ⦃ r' => PC st i r'.1 ⦄ :=
  faults.handle_timeout.pc hA (xferOK_ofA hA E) s a i f hG h.blk hU r.cb hcap hRV hP

/-! ## The scheduling tail of `do_reply_transfer` -/

variable {U : Set U64}

/-- **`reply_tail` keeps `PC`** (`PC st i` = `SchedAct` and the replied-to thread `i` is not current at the resume action): the
`possible_switch_to` and `postpone` arms are proved here (`PC.possible_switch_to`; `sched.postpone.all` and `.schedAct`, the thread `i`
not being current at the resume action). **`hTO`** (discharged below in `ipc.do_reply_transfer.schedAct'` by
`RTail.timeoutPC`): the timeout fault (`handle_timeout` goes through `send_fault_ipc`, whose sender `i`
is not current) keeps `PC`. -/
theorem replyTailProg.pc {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {s3 : S} {a2 : A} {i ft : U64}
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s3) (r : RTail st T Ac s3 i) (hP : PC st i s3)
    (hTO : ∀ badge : U64, faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge) ⦃ r' => PC st i r'.1 ⦄) :
    replyTailProg ar st s3 a2 i ft ⦃ r' => PC st i r'.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold replyTailProg
  step with obj.Tcb.sc.spec as ⟨i3, ei3⟩
  step with obj.Sc.is_null.spec as ⟨b2, eb2⟩
  split
  · exact (WP.spec_ok _).2 hP
  rename_i hb2
  have hi0 : L.mem s3 (scA i) ≠ 0#u64 := fun e => hb2 (by rw [eb2, ei3, e]; rfl)
  subst ei3
  refine WP.spec_bind (sched.is_runnable.spec' s3 i) fun b3 hb3 => ?_
  split
  swap
  · exact (WP.spec_ok _).2 hP
  rename_i hb3t
  have hrun := hb3 hb3t
  have PP : (do
      let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
      ok (s4, a2)) ⦃ r' => PC st i r'.1 ⦄ := by
    obtain ⟨⟨Q, R, h0⟩, hB, hX, hSg, -⟩ := h
    obtain ⟨hcS, htc, hcc⟩ := hX.2.2.bound i r.mem hi0
    have hm : scCoreA (L.mem s3 (scA i)) ∈ Ω := hSg.sub _ (hX.1.fixW _ hcS).2
    have hcore := h0.omega _ hm
    have hcur : L.curW s3 = L.mem s3 (scTcbA (L.mem s3 (scA i))) → L.actionW s3 ≠ 0#u64 := fun e h0a => by
      rw [htc] at e
      exact hP.2 h0a (fun hid => r.ni (hid.trans e)) e
    refine WP.spec_bind (WP.spec_and
      (sched.postpone.all s3 _ Q R h0 (by rw [htc]; exact r.mem) hB hX hSg (by rw [htc]; exact r.nr) hcore hcc
        (by rw [htc]; exact hrun) (by rw [htc]; exact r.na) (by rw [htc]; exact hi0) (by rw [htc]; exact r.ac hi0))
      (sched.postpone.schedAct s3 _ Q R h0 hSg (by rw [htc]; exact r.mem) (by rw [htc]; exact r.nr) hcore hcc hP.1 hcur)) ?_
    rintro s4 ⟨⟨Q4, R4, h4, hB4, hX4, hSg4, fr4, ea4, ec4⟩, hs4⟩
    exact (WP.spec_ok _).2 ⟨hs4, CurNeW.of_frames hP.2 (Or.inl ea4) ec4 fr4.idle⟩
  have VT : (do
      let b6 ← faults.valid_timeout_handler st s3 i
      if b6 then
        if ft != fl4_abi.consts.fault.Timeout then
          let badge ← obj.Sc.badge st (L.mem s3 (scA i)) s3
          faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge)
        else
          let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
          ok (s4, a2)
      else
        let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
        ok (s4, a2)) ⦃ r' => PC st i r'.1 ⦄ := by
    refine WP.spec_bind (P0.faults.valid_timeout_handler.p0 st s3 i hS) fun b6 _ => ?_
    split
    · split
      · exact WP.spec_bind (P0.obj.Sc.badge.p0 st _ s3 hS) fun badge _ => hTO badge
      · exact PP
    · exact PP
  refine WP.spec_bind (sporadic.ready.spec s3 _) fun b4 _ => ?_
  split
  · refine WP.spec_bind (sporadic.sufficient.ok hA s3 a2 _ 0#u64) fun b5 _ => ?_
    split
    · obtain ⟨⟨Q, R, h0⟩, hB, hX, hSg, -⟩ := id h
      refine WP.spec_bind (PC.possible_switch_to s3 i Q R h0 hB hSg r.mem hrun r.ac rfl hP (fun _ => True)
        (WP.spec_mono (r.switch h hrun) fun _ _ => trivial)) fun s4 hh => ?_
      exact (WP.spec_ok _).2 hh.2
    · exact VT
  · exact VT

/-- **`do_reply_transfer` keeps `SchedAct`, `hTL` discharged** (`ipc.do_reply_transfer.schedAct` of S1aActIpcR2 with its `[S] hTL` proved by
`replyTailProg.pc` and `RTail.timeoutPC`; the other `[S]`, `hRR`, is unchanged). -/
theorem ipc.do_reply_transfer.schedAct' {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (E : XferHyps st T Cs Ω H Sg Rp Scs Nt Z U P3Ok)
    (tmoAny : ∀ (Ac : Set U64) (s : S) (t : U64), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s → t ∈ T →
      obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (userOK : ∀ (Ac : Set U64) (s : S), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s → UserOK st T Cs Ω H U s)
    (rvAt : ∀ (Ac : Set U64) (s : S), XG st T Cs Ω H Sg Scs Z P3Ok s → BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s →
      RunVcpuInv st T s)
    (s : S) (a : A) (ct r : U64) (grant : Bool) (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hr : r ∈ Rp)
    (hct : ct ∈ T) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (hs : SchedAct st s)
    (hRR : ∀ (s1 : S) (a1 : A) (r1 i1 : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 → r1 ∈ Rp → i1 ∈ T →
      L.mem s1 (rTcbA r1) = i1 → L.mem s1 (stA i1) = sched.TS_BLOCKED_ON_REPLY → RunVcpuInv st T s1 →
      PC st (L.mem s (rTcbA r)) s1 → Pres (PC st (L.mem s (rTcbA r))) Prod.fst (ipc.reply_remove st ar s1 a1 r1 i1)) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ :=
  ipc.do_reply_transfer.schedAct hA E tmoAny userOK rvAt s a ct r grant h hr hct hG hs hRR
    (fun s1 a1 i1 ft h1 r1 hU1 hG1 hi1 hP1 => by
      subst hi1
      exact fun Qp hq => WP.spec_and hq (replyTailProg.pc hA h1 r1 hP1
        fun badge => RTail.timeoutPC hA E h1 r1 hU1 (tmoAny Ac s1 _ h1 r1.mem) hG1 (rvAt Ac s1 hG1 h1) hP1))

end

end Fl4ProofsA64.P1
