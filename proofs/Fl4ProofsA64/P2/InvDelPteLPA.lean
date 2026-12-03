/-
# P2 (line P2-A64I, generation 10): the Delete PTE-arm local path for `ownP` on AArch64 (`inv_localPathPA`)

AArch64 only (hand-written), the counterpart of x86_64's `P2/InvDelPteOnceP.lean` (invj gen 8, `inv_localPathPP`) at
the start fact `PrePA` (`P2/InvDelPteAccPA.lean`), read set `InvRSPA`, write set `InvWSPA`, decline set `IoDS`,
program `R.invBodyG`:

* **`inv_isProgOnPA`** (`inv_isProgOnR` on the pruned body's tree, `Alt.anti` by `ioRSR_inv`), **`invOblPA`** (`PathObl`: gen 10's
  `invAccPA`, `invDecPA`, `invRSPA_read_own`, `invWSPA_write_own`, `invWSPA_aligned`, `invMovePA`), **`invRaPA`**
  (`read_aligned`: accepted runs by `invAccPA` + `interp_agree`, declines by `inv_ra_decR`);
* `invBlkPLA` / `invAccPLA`: an accepted run with `InvLen` runs on `guard st (IoRSPV s) (IoWSPA s)` (no user word:
  `delAccPA` / `delFinR`);
* **`invRoPA`** (`ReadOnce`): declines by `inv_dec_guardRSR`; accepted runs with `InvLen` by `invAccPLA`; truncated
  accepted runs by the generated `invU_entOnce` + `invU_decOnceP` (`P2/InvURoTrA.lean`, `P2/InvDelPteDecOnceA.lean`:
  `Once` over the wide `InvCMRS` at the entry) moved to `InvRSPA` along the run on `guard st (InvRSPA s) (InvWSPA s)`
  by `once_meetG` (`P2/OnceMeet.lean`); every case carried to the alternative by `once_agree`;
* `DelPteHufA` (the shape of the [J] `huf`: a user-word write keeps `PrePA`, the locks and the three sets; x86_64
  proves it from P3's `SlJAt` fields with [P] `hlk`);
* **`inv_localPathPA`**: the `LocalPath (ownP K) …`.

Named premises of `inv_localPathPA`: `hA`; [J] `hK : RegionOKP K`, [J] `hU : UserOKP K`; [P] `hm` (`MasksWr`);
[J] `hcdt` (`InvCdtJ` at `PrePA`), [J] `hbuf` (`InvBufJ8` at `PrePA`), [J] `huf` (`DelPteHufA`; x86_64's [P] `hlk`
is inside it); inside `PrePA`: [J] `InvJA` (with `hz : 0 ∉ K.slots`), [J] `PmVs`, `GateEp` ([P] `CurUnbound`, the
convention), and (gen 12) [J] `VcKsA`, [J] `VcTabA`. No [W]. Nothing takes or reads `K.vcpus = ∅` (gen 12, Architect
05:53Z: `GateEp` / `PrePA` / `InvRSPA` changed in place, module docstring of `P2/InvDelPteAccPA.lean`). Changed
statements (gen 12): `inv_isProgOnPA` gains [J] `hK`; `invBlkPLA` / `invAccPLA` run on `guard st (IoRSPV s) (IoWSPA s)`
(was `IoRSPA`); `ioRSR_inv` moved to `P2/InvDelPteAccPA.lean` (with `hK`); `inv_localPathPA`'s statement is unchanged.
-/
import Fl4ProofsA64.P2.InvDelPteAccPA
import Fl4ProofsA64.P2.InvDelPteDecOnceA
import Fl4ProofsA64.P2.InvDelPteRaR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.E2EV
open Fl4ProofsA64.P2.OwnMap (KLayout fld)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

section lp
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP}
  {m : U64 → U64}

include hA in
/-- (P2-Sync gen 5) **`IsProgOn` of the AArch64 PTE-arm path** over the alternatives of any `P` inside `PrePAL`.
Hypothesis: [J] `hK`. -/
theorem inv_isProgOnPAG {P : S → Prop} (hP : ∀ s, P s → PrePAL st Cs Ω Sg Ac Locks p K m s) (hK : RegionOKP K) :
    IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st P (InvRSPA st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user)) (R.invBodyG number p) := by
  have hSC : InvSlotCN st K.toKLayout p P := fun s hE => by
    obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcs, hsK, -⟩ := del_coreP (hP s hE).2.1
    exact ⟨hsK, cp, cr, cg, cgb, hcs⟩
  exact (inv_isProgOnR (Locks := Locks) (m0 := m) hA (P := P)
    (fun _ h => (hP _ h).2.1.1.1.1) hSC (inv_isProg S number p)).mono
    (fun _ ⟨s, hE, Al⟩ => ⟨s, hE, Al.anti (fun _ hx => ioRSR_invL hK (hP s hE) hx)⟩)

include hA in
/-- (P2-A64I gen 10) **`IsProgOn` of the AArch64 PTE-arm path over `InvRSPA`'s alternatives.** Hypothesis (gen 12):
[J] `hK` (`ioRSR_inv`). -/
theorem inv_isProgOnPA (hK : RegionOKP K) :
    IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st (PrePA st Cs Ω Sg Ac Locks p K m) (InvRSPA st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user)) (R.invBodyG number p) :=
  inv_isProgOnPAG hA (fun _ h => h.toL) hK

include hA in
/-- (P2-Sync gen 5) **`PathObl` of the AArch64 PTE-arm path** at any `P` inside `PrePAL`. Hypotheses: [J] `hK`,
[J] `hU`. -/
theorem invOblPAG {P : S → Prop} (hP : ∀ s, P s → PrePAL st Cs Ω Sg Ac Locks p K m s) (hK : RegionOKP K)
    (hU : UserOKP K) :
    PathObl st (fun m s a => syscall.handle_invocation_local m ar s a number p) (fun b => b = true)
      (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) Locks
      P (InvRSPA st K Locks) (InvWSPA st K Locks) (IoDS (st := st)) := by
  have hp := inv_isProgOnPAG (st := st) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (Locks := Locks)
    (number := number) (p := p) (K := K) (m := m) hA hP hK
  refine ⟨?_, ?_, fun s x hE => invRSPA_read_ownL s x (hP s hE), fun s x hE => invWSPA_write_ownL hK s x (hP s hE),
    fun s x hE => invWSPA_alignedL s x (hP s hE), ?_⟩
  · rintro s a ⟨b, s1, a1⟩ hE h rfl
    exact invAccPAL hA hK hU (hP s hE) h
  · intro s a r hE h hn s' r' Al h'
    exact invDecPAG hA hK hP hp hE h hn Al h'
  · rintro s a ⟨b, s1, a1⟩ hE h
    cases b
    · exact (invDecPAG hA hK hP hp hE h Bool.false_ne_true (Alt.refl s) h).2.2
    · exact invMovePAG hA hK hU hP hp hE h

include hA in
/-- (P2-A64I gen 10) **`PathObl` of the AArch64 PTE-arm path.** Hypotheses: [J] `hK`, [J] `hU`, [J] `hcdt`,
[J] `hbuf`. -/
theorem invOblPA (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    (hbuf : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s) :
    PathObl st (fun m s a => syscall.handle_invocation_local m ar s a number p) (fun b => b = true)
      (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) Locks
      (PrePA st Cs Ω Sg Ac Locks p K m) (InvRSPA st K Locks) (InvWSPA st K Locks) (IoDS (st := st)) :=
  invOblPAG hA (fun _ h => h.toL) hK hU

include hA in
/-- (P2-A64I gen 10) **`read_aligned` of the AArch64 PTE-arm path.** Hypotheses as `invOblPAG`, [P] `hm`; P2-Sync gen 5: at any `P` inside `PrePAL`. -/
theorem invRaPAG {P : S → Prop} (hP : ∀ s, P s → PrePAL st Cs Ω Sg Ac Locks p K m s) (hK : RegionOKP K)
    (hU : UserOKP K) (hm : E2E.MasksWr st) :
    ∀ s s' a r, P s →
      Alt st (InvRSPA st K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) s s' →
      syscall.handle_invocation_local st ar s' a number p = ok r →
      syscall.handle_invocation_local (guard st (fun b => Aligned b) (fun _ => True)) ar s' a number p = ok r := by
  intro s s' a r hE0 Al h
  have hE := hP s hE0
  have hp := inv_isProgOnPAG (st := st) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (Locks := Locks)
    (number := number) (p := p) (K := K) (m := m) hA hP hK
  have hz := inv_noZero number p
  by_cases hac : ∃ s1 a1, syscall.handle_invocation_local st ar s a number p = ok (true, s1, a1)
  · obtain ⟨s1, a1, h0⟩ := hac
    have hg := invAccPAL hA hK hU hE h0
    rw [inv_hp hp (Narrow.guard _ _ _) (AltOf.pre hE0) a] at hg
    obtain ⟨s1', hg'⟩ := interp_agree hm (fun w hw => hw.1) (fun w hw => hw.1) _ hz s s' a true s1 a1
      Al.ksb Al.cpu Al.masks Al.read hg
    have hs := interp_to (st := st) (st' := st) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      rfl rfl rfl _ hz s' a _ hg'
    show syscall.handle_invocation_local _ ar s' a number p = ok r
    rw [inv_hp hp (Narrow.self st) ⟨s, hE0, Al⟩ a] at h
    rw [inv_hp hp (Narrow.guard _ _ _) ⟨s, hE0, Al⟩ a, ← h, hs]
    exact interp_mono (fun _ hw => hw.1) (fun _ _ => trivial) _ hz s' a _ hg'
  · obtain ⟨⟨b, z, c⟩, h0⟩ := inv_total (st := st) hA number p s a
    have hr0 : b ≠ true := fun e => hac ⟨z, c, by rw [← e]; exact h0⟩
    exact inv_ra_decR hA hE.2.1.1.1.1 (invSeenR_ofAL hE) (Al.anti (fun _ hx => ioRSR_invL hK hE hx)) h0 hr0 h

include hA in
/-- (P2-A64I gen 10) **`read_aligned` of the AArch64 PTE-arm path.** Hypotheses as `invOblPA`, [P] `hm`. -/
theorem invRaPA (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    (hbuf : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s) (hm : E2E.MasksWr st) :
    ∀ s s' a r, PrePA st Cs Ω Sg Ac Locks p K m s →
      Alt st (InvRSPA st K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) s s' →
      syscall.handle_invocation_local st ar s' a number p = ok r →
      syscall.handle_invocation_local (guard st (fun b => Aligned b) (fun _ => True)) ar s' a number p = ok r :=
  invRaPAG hA (fun _ h => h.toL) hK hU hm

variable (st) in
/-- [J] (shape) **A user-word write keeps the AArch64 PTE-arm start fact and the path's sets** (the `huf` of
`inv_localPathPA`; x86_64's `invUfPP` proves it from P3's `SlJAt` fields and [P] `hlk`). -/
def DelPteHufA (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64) :
    Prop :=
  ∀ s b v, PrePA st Cs Ω Sg Ac Locks p K m s → b ∈ K.user → Aligned b →
    PrePA st Cs Ω Sg Ac Locks p K m (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      InvRSPA st K Locks (L.wr s b v) = InvRSPA st K Locks s ∧ InvWSPA st K Locks (L.wr s b v) = InvWSPA st K Locks s ∧
      IoDS (st := st) (L.wr s b v) = IoDS (st := st) s

variable (st) in
/-- [J] (shape; P2-Sync gen 5) **`DelPteHufA` at `PrePAL`** (the `huf` of `inv_localPathPAL`). -/
def DelPteHufAL (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64) :
    Prop :=
  ∀ s b v, PrePAL st Cs Ω Sg Ac Locks p K m s → b ∈ K.user → Aligned b →
    PrePAL st Cs Ω Sg Ac Locks p K m (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      InvRSPA st K Locks (L.wr s b v) = InvRSPA st K Locks s ∧ InvWSPA st K Locks (L.wr s b v) = InvWSPA st K Locks s ∧
      IoDS (st := st) (L.wr s b v) = IoDS (st := st) s

end lp

/-! ## `ReadOnce` -/

section ro
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (P2-A64I gen 10) **The `length ≥ 2` arm of the PTE-arm decode block on `guard st (IoRSPV s) (IoWSPA s)`** (no
user word read or written; gen 12: `IoRSPV`, no VCPU word; P2-Sync gen 5: at `PrePAL`). -/
theorem invBlkPLAL {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    {s : S} (hE : PrePAL st Cs Ω Sg Ac Locks p K m s) (hL : InvLen st s)
    {a : A} {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64}
    {cap : capability.Cap} (emi : msg.msg_info st s (L.curW s) = ok info)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hl : (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length)
      else ok info.length) = ok length)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap) (y : (core.result.Result Unit error.Exc) × S × A)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y) :
    syscall.decode_invocation (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) ar s2 a1
        info.label length p.slot cap true true true false buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      invRep (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
      z.2.2 = core.result.Result.Ok () ∧
      FinOK (L := L) (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s))
        (IoRSR st K.toKLayout Locks s) (IoWSPA st K Locks s) ar s z.1 z.2.1 := by
  have hq := hE.2.1
  have hG := hE.2.2.1
  have PE := hq.1.1.1
  obtain ⟨Pp, Tb, Lv, m1, hV, h0T, hc, hag⟩ := hE.agT
  obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcs, hsK, -⟩ := del_coreP hq
  rw [(hq.1.2.2.1 (L.curW s) info (cur_thread_ok s) emi).1] at hy ⊢
  have hlen : ¬ length < 2#u64 := len_ge2 (hL (L.curW s) info (cur_thread_ok s) emi) hl
  have E := delEntP_ofL hE
  obtain ⟨hdec, hrep⟩ := delAccPA (gS := guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) hA hV h0T hag hc
    hE.2.2.2.2.1 hE.2.2.2.2.2.1 hG.ub hK hU PE E hsK hlen C hcap hy
  refine ⟨hdec, fun z hz' => ⟨hrep z hz', ?_⟩⟩
  haveI : GRd (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) st (IoRSR st K.toKLayout Locks s) :=
    grd_sub (fun _ h => ioRSR_PV hc hK.base hE.2.2.2.2.1 h)
  exact delFinR (gS := guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) hA PE (PE.ioWrDN (nsK_of hK.base) hG.ub)
    (Or.inl ⟨(PE.stw (Locks := Locks)).2, PE.st_nsN (K := K.toKLayoutV) (nsK_of hK.base) hG.ub⟩) E hsK hlen
    (fun _ _ _ asid va _ _ _ => ⟨spe_ne0T hV hag h0T asid va, vsRdT hV hag hc asid va⟩)
    (fun _ _ _ he => leafVsWT hV hag he) C hcap hy hz'

/-- (P2-A64I gen 10) **The `length ≥ 2` arm of the PTE-arm decode block on `guard st (IoRSPV s) (IoWSPA s)`** (no
user word read or written; gen 12: `IoRSPV`, no VCPU word). Hypothesis: [J] `hcdt`. -/
theorem invBlkPLA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    {s : S} (hE : PrePA st Cs Ω Sg Ac Locks p K m s) (hL : InvLen st s)
    {a : A} {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64}
    {cap : capability.Cap} (emi : msg.msg_info st s (L.curW s) = ok info)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hl : (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length)
      else ok info.length) = ok length)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap) (y : (core.result.Result Unit error.Exc) × S × A)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y) :
    syscall.decode_invocation (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) ar s2 a1
        info.label length p.slot cap true true true false buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      invRep (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
      z.2.2 = core.result.Result.Ok () ∧
      FinOK (L := L) (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s))
        (IoRSR st K.toKLayout Locks s) (IoWSPA st K Locks s) ar s z.1 z.2.1 :=
  invBlkPLAL hA hK hU hE.toL hL emi C hl hcap y hy

/-- (P2-A64I gen 10) **An accepted PTE-arm run with `InvLen` runs on `guard st (IoRSPV s) (IoWSPA s)`.**
P2-Sync gen 5: at `PrePAL`. -/
theorem invAccPLAL {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    {s s' : S} {a a' : A} (hE : PrePAL st Cs Ω Sg Ac Locks p K m s) (hL : InvLen st s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    syscall.handle_invocation_local (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) ar s a number p =
      ok (true, s', a') := by
  have PE := hE.2.1.1.1.1
  haveI : GRd (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) st (IoRSR st K.toKLayout Locks s) :=
    grd_sub (fun _ h => ioRSR_PV hE.2.2.1.2.choose_spec.1 hK.base hE.2.2.2.2.1 h)
  exact inv_acc_genR (W := IoWSPA st K Locks s) hA PE (PE.ioWrDN (nsK_of hK.base) hE.2.2.1.ub) (invSeenR_ofAL hE)
    (invPsR_ofAL hE)
    (fun info nx s1 s2 a1 buf length cap emi hc' hl hk y hy => invBlkPLAL hA hK hU hE hL emi hc' hl hk y hy) h

/-- (P2-A64I gen 10) **An accepted PTE-arm run with `InvLen` runs on `guard st (IoRSPV s) (IoWSPA s)`.**
Hypothesis: [J] `hcdt`. -/
theorem invAccPLA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m)) {s s' : S} {a a' : A}
    (hE : PrePA st Cs Ω Sg Ac Locks p K m s) (hL : InvLen st s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    syscall.handle_invocation_local (guard st (IoRSPV st K Locks s) (IoWSPA st K Locks s)) ar s a number p =
      ok (true, s', a') :=
  invAccPLAL hA hK hU hE.toL hL h

/-- (P2-A64I gen 10) **`ReadOnce` of the AArch64 PTE-arm path** (module docstring). Hypotheses: [P] `hm`, [J] `hK`,
[J] `hU`; P2-Sync gen 5: at any `P` inside `PrePAL`. -/
theorem invRoPAG {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)
    {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} (hK : RegionOKP K) (hU : UserOKP K)
    {P : S → Prop} (hP : ∀ s, P s → PrePAL st Cs Ω Sg Ac Locks p K m s) :
    ReadOnce st ar (R.invBodyG number p) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)
      P (InvRSPA st K Locks) := by
  intro s s' a r hE0 Al h
  have hE := hP s hE0
  have hp := inv_isProgOnPAG (st := st) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (Locks := Locks)
    (number := number) (p := p) (K := K) (m := m) hA hP hK
  have hz := inv_noZero number p
  by_cases hac : ∃ s1 a1, syscall.handle_invocation_local st ar s a number p = ok (true, s1, a1)
  · obtain ⟨s1, a1, h0⟩ := hac
    have hg := invAccPAL hA hK hU hE h0
    rw [inv_hp hp (Narrow.guard _ _ _) (AltOf.pre hE0) a] at hg
    have o : Once st ar (InvRSPA st K Locks s) (· ∈ K.user) ∅ ∅ (R.invBodyG number p) s a := by
      by_cases hL : InvLen st s
      · have hg2 := invAccPLAL hA hK hU hE hL h0
        rw [inv_hp hp (Narrow.guard _ _ _) (AltOf.pre hE0) a] at hg2
        exact onceU_monoR (fun _ h => ioRSPV_inv h) _ ∅ ∅ ∅ s a
          (once_of_guardG (fun w hw => hw.1.1.2.1) _ hz ∅ ∅ s a _ hg2) subset_rfl
      · have h0' : interp st ar (R.invBodyG number p) s a = ok (true, s1, a1) := by
          rw [← inv_hp hp (Narrow.self st) (AltOf.pre hE0) a]; exact h0
        have hent := invU_entOnce (Locks := Locks) hA
          (P := fun s => P s ∧ ¬ InvLen st s)
          (fun _ h => (hP _ h.1).2.1.1.1.1) (fun s h x hx => (invSeenR_ofAL (hP _ h.1) x hx).1)
          (fun s h => ⟨(invPsR_ofAL (hP _ h.1)).1.1, (invPsR_ofAL (hP _ h.1)).2.1⟩)
          (invU_decOnceP (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (m0 := m) hA
            (P := P) (fun _ h => ⟨(hP _ h).1, (hP _ h).2.1⟩) fun s h => (hP s h).2.2.2.2.2.2.2)
          s a _ ⟨hE0, hL⟩ ⟨s1, a1, h0⟩ h0'
        exact once_meetG (G := InvRSPA st K Locks s) (W := InvWSPA st K Locks s) (R' := InvRSPA st K Locks s)
          (fun _ hg _ => hg) _ hz ∅ ∅ ∅ s a _ hg hent subset_rfl
    exact once_agree hm (fun w hw => hw.1) (fun w hw => hw.1) _ hz s s' a _ ∅ ∅ Al.ksb Al.cpu Al.masks Al.read hg o
  · obtain ⟨⟨b, z, c⟩, h0⟩ := inv_total (st := st) hA number p s a
    have hr0 : b ≠ true := fun e => hac ⟨z, c, by rw [← e]; exact h0⟩
    have h' : syscall.handle_invocation_local st ar s' a number p = ok r := by
      rw [inv_hp hp (Narrow.self st) ⟨s, hE0, Al⟩ a]; exact h
    have hg := inv_dec_guardRSR hA hE.2.1.1.1.1 (invSeenR_ofAL hE) (Al.anti (fun _ hx => ioRSR_invL hK hE hx)) h0 hr0
      h'
    rw [inv_hp hp (Narrow.guard _ _ _) ⟨s, hE0, Al⟩ a] at hg
    exact onceU_monoR (fun _ h => ioRSR_invL hK hE h) _ ∅ ∅ ∅ s' a
      (once_of_guardG (fun w hw => hw.1.2.1) _ hz ∅ ∅ s' a _ hg) subset_rfl

/-- (P2-A64I gen 10) **`ReadOnce` of the AArch64 PTE-arm path** (module docstring). Hypotheses: [P] `hm`, [J] `hK`,
[J] `hU`, [J] `hcdt`, [J] `hbuf`. -/
theorem invRoPA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)
    {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    (hbuf : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s) :
    ReadOnce st ar (R.invBodyG number p) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)
      (PrePA st Cs Ω Sg Ac Locks p K m) (InvRSPA st K Locks) :=
  invRoPAG hA hm hK hU fun _ h => h.toL

end ro

/-! ## The path -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type}

/-- (P2-A64I gen 10) **The AArch64 Delete PTE-arm local path for `ownP`** (module docstring). Premises: `hA`,
[P] `hm`, [J] `hK`, [J] `hU`, [J] `hcdt`, [J] `hbuf`, [J] `huf`. -/
noncomputable def inv_localPathPA (ar : machine.Arch A) (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (K : KLayoutP) (m : U64 → U64) (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    (hbuf : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s)
    (huf : DelPteHufA st Cs Ω Sg Ac Locks p K m) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := invBody S number p
  p := R.invBodyG number p
  Acc := fun b => b = true
  Locks := Locks
  Pre := PrePA st Cs Ω Sg Ac Locks p K m
  RS := InvRSPA st K Locks
  WS := InvWSPA st K Locks
  DS := IoDS (st := st)
  isProg := inv_isProgOnPA hA hK
  obl := invOblPA hA hK hU hcdt hbuf
  side := ⟨invRaPA hA hK hU hcdt hbuf hm, fun _ _ _ hx => hx.1,
    fun x hx => Fl4ProofsA64.P2.ko_aligned hK.base.base hU.base.base x hx, huf⟩
  once := invRoPA hA hm hK hU hcdt hbuf
  total := fun s a => inv_total hA number p s a
  masks := hm

/-- (P2-Sync gen 5) **The AArch64 Delete PTE-arm local path at `PrePAL`** (`inv_localPathPA` with the start fact
`PrePAL`: `CdtAt` at the locked slots only; a parallel path, `inv_localPathPA` is unchanged). Premises: `hA`, [P] `hm`,
[J] `hK`, [J] `hU`, [J] `huf`. -/
noncomputable def inv_localPathPAL (ar : machine.Arch A) (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (K : KLayoutP) (m : U64 → U64) (hK : RegionOKP K) (hU : UserOKP K)
    (huf : DelPteHufAL st Cs Ω Sg Ac Locks p K m) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := invBody S number p
  p := R.invBodyG number p
  Acc := fun b => b = true
  Locks := Locks
  Pre := PrePAL st Cs Ω Sg Ac Locks p K m
  RS := InvRSPA st K Locks
  WS := InvWSPA st K Locks
  DS := IoDS (st := st)
  isProg := inv_isProgOnPAG hA (fun _ h => h) hK
  obl := invOblPAG hA (fun _ h => h) hK hU
  side := ⟨invRaPAG hA (fun _ h => h) hK hU hm, fun _ _ _ hx => hx.1,
    fun x hx => Fl4ProofsA64.P2.ko_aligned hK.base.base hU.base.base x hx, huf⟩
  once := invRoPAG hA hm hK hU fun _ h => h
  total := fun s a => inv_total hA number p s a
  masks := hm

end path

end Fl4ProofsA64.P2.E2EP
