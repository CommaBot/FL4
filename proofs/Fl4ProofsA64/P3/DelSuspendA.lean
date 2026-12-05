/-
P3 (AArch64, delete hooks, slice "record-level `sched.suspend`"): **`sched.suspend` at the Stage-3 record**, for a
thread running no VCPU (`RUN_VCPU = 0`). Shared by `finHookThreadA` and the `TCB_Suspend` arm.

* `JStage3TA.bufXOffA`: the buffer words are extra words off the footprint (`JStage3A.bufXOffA` over the per-step
  record).
* `suspend_stepA`: `suspend_refinesA` and `suspend_footA` at one outcome.
* `JStage3TA.suspend_recA`: the record rebuilt after `suspend` (every field). The spec-side facts come from
  `DelSuspendSpecA`; `BufCover`, `BlkQueuedA`, `RBlk` on the stacks, J5 and J7 are proved here. `suspend` writes no
  buffer word (`suspend_footA` at `Bf = ∅`).
* `JStage3TA.susX_keepA`: the `DelXA` fields besides the record, across `suspend`.
* `JStage3TA.notIdle_of_capA`: the caller premises `hti` / `hidles` from a thread cap (`NoIdleCapA`).

Caller premises: `hQ7` (J7 does not read the ghost queues; `rfl` for the concrete slots), `hti`, `hidles` (a thread that is no core's idle thread) and `X.runW` (`RUN_VCPU = 0`; the live
`cancel_run` arm is not handled). The scheduler action word is not `t` by the
record's `noSwitch`. [S] and [P] platform premises are `suspend_refinesA`'s.
-/
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.DelSuspendSpecA
import Fl4ProofsA64.P3.IpcScReplyA
import Fl4ProofsA64.P1.MdbIpcAl
import Fl4ProofsA64.P1.MdbRegRL
import Fl4ProofsA64.P1.QueueFoot8T
import Fl4ProofsA64.P3.Stage3TcbSuspFrA
import Fl4ProofsA64.P3.TcbRegsContA
import Fl4ProofsA64.P3.DelNtfnRecA
import Fl4ProofsA64.P3.DelRecA
import Fl4ProofsA64.P3.DelCtOffA
import Fl4ProofsA64.P3.Stage3SchedWrSTA
import Fl4ProofsA64.P3.Stage3BufWrA
import Fl4ProofsA64.P3.Stage3SchedWrNTA
import Fl4ProofsA64.P3.DelNtfnLoopFrA
import Fl4ProofsA64.P3.DelNtfnEntA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P1.QueueFinRvSt
import Fl4ProofsA64.P1.QueueFinal
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A buffer word is not a word of a typed slot. -/
theorem JStage3TA.buf_slot_offA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {y b : U64}
    (hy : IsSlotA Z.th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) : ¬ BufW Bf b := by
  intro hw
  have P := J.sr.place
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer b hw
  obtain ⟨p, k, hk, p1, p2, hkind⟩ : ∃ p k, Z.th p = some k ∧ p.val ≤ y.val ∧ y.val + 32 ≤ p.val + k.size ∧
      k ≠ .other len := by
    obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of P hr (j := i) (by rw [cnode_size]; omega)
      exact ⟨p, k, hk, by omega, by omega, fun e' => by rw [e', hr] at hk; cases hk⟩
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV P ht hi
      have : i < 7 := hi
      exact ⟨p, k, hk, by omega, by omega, fun e' => by rw [e', ht] at hk; cases hk⟩
  have hne : p ≠ e := fun h => hkind (by subst h; exact Option.some.inj (hk.symm.trans he))
  have := P.apart p e k (.other len) hk he hne
  have hsz : ObjKindA.size (.other len) = len := rfl
  omega

/-- A buffer word is no VCPU-link word of a TCB. -/
theorem JStage3TA.buf_link_offA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {t K : U64} (ht : t ∈ Z.T)
    (hK : K = 3664#u64 ∨ K = 3672#u64) : ¬ BufW Bf (wa t K) := by
  intro hw
  have P := J.sr.place
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer _ hw
  have hth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  have hfit := (J.sr.core.tcbs t ht).fits
  have hKv : K.val = 3664 ∨ K.val = 3672 := by rcases hK with rfl | rfl <;> simp
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hne : t ≠ e := fun h => by
    subst h
    rw [hth] at he
    cases he
  have := P.apart t e .tcb (.other len) hth he hne
  have hsz : ObjKindA.size (.other len) = len := rfl
  have hsz' : ObjKindA.size .tcb = 4096 := rfl
  omega

/-- A buffer word is off the kernel-state block. -/
theorem JStage3TA.buf_ksA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64} (h : BufW Bf b) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer b h
  have P := J.sr.place
  have := P.ks e (.other len) he (fun hn => by have := P.irqK he hn; cases this)
  have hsz : ObjKindA.size (.other len) = len := rfl
  omega

/-- The buffer words are extra words off the footprint. -/
theorem JStage3TA.bufXOffA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    : XOffA (st := st) Z H OS s (BufW Bf) where
  os := J.bufOff.os
  slot := fun _ _ hy h1 h2 => J.buf_slot_offA hy h1 h2
  link := fun _ ht _ hK => J.buf_link_offA ht hK
  irq := fun i hi h => by
    have hv := irqWordA_val J.sr.ksFit hi
    have hksz : ksSizeA = 788736 := rfl
    have := J.buf_ksA h
    omega
  vs := fun b h hw => J.bufOff.vs b hw h
  page := fun p hp o o1 o2 hw => J.bufOff.page _ hw p hp o o1 o2 rfl
  vcw := fun v hv o ho hw => J.bufOff.vcw _ hw v hv o (by rcases ho with h | h <;> omega)
    (by rcases ho with h | h <;> omega) rfl
  dom := fun b hd hw => by
    have hksz : ksSizeA = 788736 := rfl
    have := J.buf_ksA hw
    unfold DomW at hd
    omega
  ipi := fun o ho hw => by
    have hksz : ksSizeA = 788736 := rfl
    obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
    have := J.buf_ksA hw
    omega

/-- **(D12) J10 across a step changing user memory only inside typed `other` objects**: such an object is off every
free untyped part (`ObjAllocA`). -/
theorem JStage3TA.specZero_of_bufA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {σ' : Fl4SpecA64.State Unit}
    (hum : ∀ x, σ'.machineState.underlyingMemory x ≠ σ.machineState.underlyingMemory x →
      ∃ p len, Z.th p = some (.other len) ∧ p.val ≤ (fl4Ptr x).val ∧ (fl4Ptr x).val < p.val + len) :
    ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x := by
  intro x hf
  by_contra hne
  obtain ⟨p, len, hp, h1, h2⟩ := hum x hne
  obtain ⟨u, hu, q, b, fi, d, hc, -, f1, f2⟩ := hf
  have hsz : ObjKindA.size (.other len) = len := rfl
  have hO := J.objAlloc p len (Or.inr (Or.inr (Or.inl ⟨.other len, hp, hsz.symm⟩))) u hu q b fi d hc
  omega

end

/-- **`sched.suspend`: refinement, write set and spec frame at one outcome** (`suspend_refinesA` and
`suspend_footA`; the spec outcome is a singleton). -/
theorem suspend_stepA {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (s : S) (a : A) (σ : State Unit) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (RN : NtfnStateRel N Z.T (L.mem s) σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (X : TcbSuspendReadyA st Z m N E R s σ t x) :
    sched.suspend st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
        ({((), σ')}, False) ∧
      WritesIn st s out.1 (SchedStepNWA (st := st) N E R Z m σ s) ∧
      SchedFrameA σ σ' ∧
      NtfnStateRel N Z.T (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      McpRelA Z.T m (L.mem out.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem out.1) σ' ∧
      ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive ⦄ := by
  have PE0 : EPlaced Z.T E R (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    { hP.e with
      balign := fun _ ⟨_, h, _⟩ => h.elim
      bt := fun _ ⟨_, h, _⟩ => h.elim
      be := fun _ ⟨_, h, _⟩ => h.elim
      br := fun _ ⟨_, h, _⟩ => h.elim
      binj := fun _ h => h.elim }
  have hP0 : IPlacedA N Z.T E R (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    ⟨hP.n, PE0, hP.ne, hP.nr, fun _ _ _ ⟨_, h, _⟩ => h.elim⟩
  have P0' : IpcSchedPlacementA Z.th N E R (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    ⟨P.notification, P.endpoint, P.reply, fun _ ⟨_, h, _⟩ => h.elim⟩
  have HE0 : EpStateRel Z.T E R (∅ : Set (U64 × Fl4SpecA64.Word)) (L.mem s) σ :=
    ⟨HE.ep, HE.reply, HE.tcb, fun _ h => h.elim⟩
  refine WP.spec_mono (WP.spec_and
    (suspend_refinesA (st := st) (ar := ar) hP P hc hmb hmax htu s a σ H RN HE HS M Y hC0 ht X.tcb X.reply X.ep
      X.ntfn X.rep X.runW X.runS X.on)
    (suspend_footA (st := st) (ar := ar) hP0 P0' hc hmb hmax htu s a σ H RN HE0 HS M Y hC0 ht X.tcb X.reply X.ep
      X.ntfn X.rep X.runW X.runS X.on)) ?_
  rintro out ⟨⟨ha, σ1, stk, h1, rn, rel, ep, rs, mcp, yr, -, hy⟩, σ2, h2, w, F⟩
  have e : σ2 = σ1 :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h2.symm.trans h1)))
  subst e
  exact ⟨ha, σ2, stk, h1, w.mono fun _ h => h.resolve_right fun ⟨_, h, _⟩ => h.elim, F, rn, rel, ep, rs, mcp, yr, hy⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- A thread a slot names by a thread cap is no core's idle thread (`NoIdleCapA`, F6): `suspend_recA`'s `hti` and
`hidles`. -/
theorem JStage3TA.notIdle_of_capA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hcur : m.curCore < n) {t : U64} {sl : Fl4SpecA64.CslotPtr}
    (h : specCapAtA σ sl = some (.threadCap (specPtr t))) :
    specPtr t ≠ σ.idleThread ∧ ∀ c < n, m.idleThreadOf c ≠ specPtr t := by
  have hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => (J.sidle.f6 sl).1 c hc (e ▸ h)
  refine ⟨fun e => hidles m.curCore hcur ?_, hidles⟩
  rw [e, J.sr.sch.idle, J.sr.sch.core, J.sr.sch.idleOf _ J.sr.sch.cpuCs]
  rfl

/-- **The deletion loop's other record fields across `suspend`** (`DelXA`'s `ParentAdjA`, `ZombieTcbNoVcpuA`,
`BufHold`, `CtOff`, `DelCapFxA`; `blkQ` is a record field), from `suspend_recA`'s write set and `OSKeep`. `lk` is the
loop state's `DStateA.lk`. -/
theorem JStage3TA.susX_keepA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {G : MdbGhostA} (lk : MdbLk st OS G.chains s)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (osk : OSKeep st OS s s')
    (hPA : ParentAdjA st G.chains G.par s) (hZT : ZombieTcbNoVcpuA st OS s)
    (hBH : Fl4ProofsA64.P1.W7.R.ST.BufHold st H OS s)
    (hCT : Fl4ProofsA64.P1.W7.R.ST.CtOff st (L.ksb s) OS s) (hFx : DelCapFxA st Z H s) :
    ParentAdjA st G.chains G.par s' ∧ ZombieTcbNoVcpuA st OS s' ∧ Fl4ProofsA64.P1.W7.R.ST.BufHold st H OS s' ∧
      Fl4ProofsA64.P1.W7.R.ST.CtOff st (L.ksb s') OS s' ∧ DelCapFxA st Z H s' := by
  have caps : ∀ y ∈ OS, Fl4ProofsA64.P1.W7.R.ST.capA st s' y = Fl4ProofsA64.P1.W7.R.ST.capA st s y :=
    fun y hy => osk.capA hy
  refine ⟨ParentAdjA.keepOS lk osk hPA, ZombieTcbNoVcpuA.keepA caps J.zombieTcb (fun u hu => ?_) hZT,
    bufHold_sameA st hBH caps, ctOff_sameA st hCT w.1 caps, hFx.keepA st J.j5.2.1 caps⟩
  have huT : u ∈ Z.T := J.tcbs ▸ hu
  have hfit := (J.sr.core.tcbs u huT).fits
  have hv : (wa u 3664#u64).val = u.val + 3664 := by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
  refine w.mem_eq (field_aligned (J.sr.core.tcbs u huT) (by simp) (by simp)) (fun h => ?_)
  rcases h with (hm | ⟨v, hv', h1, h2, h3, -⟩) | hipc
  · exact J.tcbWord_offMA huT (by simp) (by simp) hm
  · by_cases e : v = u
    · subst e; exact h3 rfl
    · have := J.sr.place.apart v u .tcb .tcb ((J.sr.thT v).2 hv') ((J.sr.thT u).2 huT) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  · exact J.ipc_off_hobjA (v := u) (kv := .tcb) hu (by simp)
      ⟨by omega, by simp only [HKind.bits]; omega⟩ hipc

/-- **`BufCover` across `suspend`**: the slot words by the scheduler write set, the `IPC_BUFFER` words by A64 P1's
footprint. -/
theorem JStage3BA.bufCover_susA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
    (f : Fl4ProofsA64.P1.K8.FootD st H.tcbs Z.Cs H.frame H.scs H.scBits (EH H) s s')
    (K : SStepA σ σ') : BufCover st Z.T Bf s' σ' := by
  refine J.bufCover_wA (w.and f) (fun u hu K0 hK h => ?_) (fun p x hx => ?_)
  swap
  · obtain ⟨y, hy, e, -⟩ := K.tcb p x hx
    exact ⟨y, hy, e.2, e.1⟩
  have htH : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
  rcases hK with hK | hK
  swap
  · have eK : K0 = 3512#u64 := UScalar.eq_of_val_eq (by rw [hK]; rfl)
    subst eK
    exact Fl4ProofsA64.P1.ib_not_blk J.blkA htH h.2
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u K0).val = u.val + K0.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  rcases h.1 with (hm | ⟨v, hv', h1, h2, -⟩) | hipc
  · exact J.tcbWord_offMA hu (by omega) (by omega) hm
  · by_cases e : v = u
    · subst e; omega
    · have := J.sr.place.apart v u .tcb .tcb ((J.sr.thT v).2 hv') ((J.sr.thT u).2 hu) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  · exact J.ipc_off_hobjA (v := u) (kv := .tcb) htH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩ hipc

/-- **`vr` after `suspend`**: a reply left on a stack is not `t`'s (it was unlinked), and every other thread keeps
its state and `TCB.REPLY` word. -/
theorem JStage3BA.vr_susA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    {t : U64} {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (K : BlkOthA (specPtr t) σ σ') (oth : Fl4ProofsA64.P1.OthF st H.tcbs t s s')
    {stack' : U64 → List U64} (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c)
    (hnt : ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, x.tcbState = .blockedOnReply (specPtr r) → False)
    (rs : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') :
    ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st s' r := by
  intro sc hc r h
  have hr := hsub sc r h
  have mR : r ∈ Rp := (J.reply.stackRel sc hc).2.1 r hr
  have old := J.vr sc hc r hr
  have back := J.blkA.2.2.1.2.1.back r (J.utIpc.reply r mR) old.tcb
  obtain ⟨c, ec⟩ : ∃ c, L.mem s (Fl4ProofsA64.P1.rTcbA r) = c := ⟨_, rfl⟩
  have hcH : c ∈ H.tcbs := ec ▸ back.2.1
  have cT : c ∈ Z.T := J.tcbs ▸ hcH
  have h5 : (L.mem s (Fl4ProofsA64.P1.stA c)).val = 5 := by
    have e := old.blk
    rw [ec] at e
    rw [e]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
  obtain ⟨y, hy, rel⟩ := J.ep.tcb c cT
  have h5x : Notif.tsCode y.tcbState = 5 := by rw [← rel.st]; exact h5
  obtain ⟨q, hq⟩ := tsCode_five h5x
  have eA : Fl4ProofsA64.P1.replyA c = tReplyA c := by
    unfold Fl4ProofsA64.P1.replyA tReplyA; rfl
  have er0 : L.mem s (tReplyA c) = r := by rw [← eA, ← ec]; exact back.2.2.1
  have eq : q = specPtr r := by rw [← rel.reply q hq, er0]
  have ne : c ≠ t := by
    intro e
    rw [e] at hy
    rw [hk] at hy
    cases hy
    rw [eq] at hq
    exact hnt sc hc r h hq
  obtain ⟨y1, hy1, ey⟩ := K.tcb _ _ (fun h => ne (specPtr_inj h)) hy
  obtain ⟨y', hy', rel'⟩ := E'.tcb c cT
  rw [hy1] at hy'
  cases hy'
  have e5 : L.mem s' (Fl4ProofsA64.P1.stA c) = sched.TS_BLOCKED_ON_REPLY := by
    apply UScalar.eq_of_val_eq
    have : (L.mem s' (Fl4ProofsA64.P1.stA c)).val = 5 := by
      have := rel'.st
      rw [ey, h5x] at this
      exact this
    rw [this]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
  have R' := blk'.2.2.1.2.1.reply c hcH e5
  have er : L.mem s' (Fl4ProofsA64.P1.replyA c) = r := by
    rw [eA, show tReplyA c = wa c 3360#u64 from rfl,
      oth c hcH ne 3360#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact er0
  have et : L.mem s' (Fl4ProofsA64.P1.rTcbA r) = c := by
    have := R'.2
    rwa [er] at this
  exact ⟨by rw [et, ← ec]; exact old.tcb, by rw [et]; exact e5⟩

/-- **`BlkQueuedA` after `suspend`**. -/
theorem JStage3BA.blkQ_susA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (hy : ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive)
    (K : BlkOthA (specPtr t) σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (rn : NtfnStateRel N Z.T (L.mem s') σ') : BlkQueuedA Z.T E N (L.mem s') σ' where
  ep := fun u hu x' hk e hb => by
    have ne : specPtr u ≠ specPtr t := fun h => by
      obtain ⟨y, h1, h2⟩ := hy
      rw [h, h1] at hk; cases hk
      rw [h2] at hb; cases hb
    obtain ⟨x, hx, rel⟩ := J.ep.tcb u hu
    obtain ⟨z, hz, es⟩ := K.tcb _ _ ne hx
    rw [hk] at hz; cases hz
    have hb0 : Fl4SpecA64.epBlocked x.tcbState = some e := es ▸ hb
    obtain ⟨mE, y, h1, h2⟩ := J.blkQ.ep u hu x hx e hb0
    obtain ⟨y', h1', h2'⟩ := K.ep _ _ _ ne h1 h2
    obtain ⟨x2, hx2, rel'⟩ := E'.tcb u hu
    rw [hk] at hx2; cases hx2
    have em : L.mem s' (tBlockA u) = L.mem s (tBlockA u) :=
      specPtr_inj ((rel'.blk e hb).trans (rel.blk e hb0).symm)
    refine ⟨?_, y', h1', h2'⟩
    show L.mem s' (tBlockA u) ∈ E
    rw [em]; exact mE
  ntfn := fun u hu x' hk p hb => by
    have ne : specPtr u ≠ specPtr t := fun h => by
      obtain ⟨y, h1, h2⟩ := hy
      rw [h, h1] at hk; cases hk
      rw [h2] at hb; cases hb
    obtain ⟨x, hx, rel⟩ := J.ntfn.tcb u hu
    obtain ⟨z, hz, es⟩ := K.tcb _ _ ne hx
    rw [hk] at hz; cases hz
    have hb0 : x.tcbState = .blockedOnNotification p := es.symm.trans hb
    obtain ⟨mN, y, q, h1, h2, h3⟩ := J.blkQ.ntfn u hu x hx p hb0
    obtain ⟨y', q', h1', h2', h3'⟩ := K.ntfn _ _ _ _ ne h1 h2 h3
    obtain ⟨x2, hx2, rel'⟩ := rn.tcb u hu
    rw [hk] at hx2; cases hx2
    have em : L.mem s' (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) :=
      specPtr_inj ((rel'.blk p hb).trans (rel.blk p hb0).symm)
    exact ⟨by rw [em]; exact mN, y', q', h1', h2', h3'⟩

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`sched.suspend` at the Stage-3 record** (module docstring). -/
theorem JStage3TA.suspend_recA [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (X : TcbSuspendReadyA st Z m N E Rp s σ t x)
    (hQ7 : ∀ Q Rl, J7 { Z with Q := Q, R := Rl } = J7 Z)
    (hti : specPtr t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) :
    sched.suspend st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack' Q Rl,
      (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
        ({((), σ')}, False) ∧
      WritesIn st s out.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
      SchedFrameA σ σ' ∧ OSKeep st OS s out.1 ∧
      (∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive) ∧
      JStage3TA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st) J7
        out.1 out.2 σ' m ∧ BlkOthA (specPtr t) σ σ' ⦄ := by
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hna : L.actionW s ≠ t := by
    intro e
    have h01 := tcb_ne01Sc (J.sr.core.tcbs t ht)
    refine J.noSwitch (specPtr t) ?_
    rw [J.sr.sch.act, e]
    unfold actOfA
    rw [if_neg h01.1, if_neg h01.2]
  refine WP.spec_mono (WP.spec_and
    (suspend_stepA (st := st) (ar := ar) (κ := κ) J.iplaced J.ipcPlace hc hmb hmax htu s a σ ⟨Z.Q, Z.R, J.sr⟩
      J.ntfn J.ep J.reply J.mcp J.yieldRel J.scNZ ht X)
    (WP.spec_and
      (Fl4ProofsA64.P1.K8.sched.suspend.blk (st := st) (ar := ar) s a t J.blkA htH hna X.runW)
      (WP.spec_and
        (Fl4ProofsA64.P1.sched.suspend.rvi (st := st) (ar := ar) s a t J.blkA htH X.runW
          (by rw [J.tcbs]; exact J.runVcpu))
        (Fl4ProofsA64.P1.sched.suspend.othF (st := st) (ar := ar) s a t J.blkA htH X.runW)))) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha, σ', stk', hspec, w, F, rn, rel, ep, rs, mcp, yr, hy⟩, ⟨blk, foot⟩, rv, oth⟩
  simp only at ha
  subst a'
  rw [J.tcbs] at rv
  have kb : L.ksb s' = L.ksb s := w.1
  have osk : OSKeep st OS s s' := J.sigW_osKeepA w
  obtain ⟨Q, Rl, sr⟩ := rel
  have ent := J.ent_stepNWA w blk
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl := by
    obtain ⟨Q0, R0, h0⟩ := blk.1
    exact SchedQueuesInv.reQA h0 (by rw [J.tcbs]; exact sr.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have j := J.j57_stepNWA w σ'
  obtain ⟨HS, SSz, hum⟩ := F
  classical
  -- the stacks off `C` are unconstrained by the relation; take them empty
  obtain ⟨stk, estk⟩ : ∃ f : U64 → List U64, f = fun c => if c ∈ Z.C then stk' c else [] := ⟨_, rfl⟩
  have eC : ∀ c ∈ Z.C, stk c = stk' c := fun c hc => by rw [estk]; exact if_pos hc
  have rs : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stk :=
    { stackRel := fun c hc => by rw [eC c hc]; exact rs.stackRel c hc
      unique := fun c hc c' hc' r h h' => by
        rw [eC c hc] at h; rw [eC c' hc'] at h'; exact rs.unique c hc c' hc' r h h'
      owner := fun r hr x hx p => (rs.owner r hr x hx p).trans
        (exists_congr fun c => and_congr_right fun hc => by rw [eC c hc])
      detached := fun r hr h => by
        have h' : ∀ c ∈ Z.C, r ∉ stk' c := fun c hc => by rw [← eC c hc]; exact h c hc
        obtain ⟨a, b, d⟩ := rs.detached r hr h'
        refine ⟨a, fun ne => ?_, fun ne => ?_⟩
        · obtain ⟨m1, m2, m3⟩ := b ne
          exact ⟨m1, fun c hc => by rw [eC c hc]; exact m2 c hc, m3⟩
        · obtain ⟨m1, m2, m3⟩ := d ne
          exact ⟨m1, fun c hc => by rw [eC c hc]; exact m2 c hc, m3⟩ }
  have hsus : ((), σ') ∈ (Fl4SpecA64.suspend (Z := Unit) (specPtr t) σ).1 := by
    have h0 : ((), σ') ∈ ((fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ).1 := by
      rw [hspec]; exact rfl
    rwa [Fl4ProofsA64.P3.Notif.nd_bind_one (fl4CancelRun_quietA X.tcb X.runS)] at h0
  have K : SStepA σ σ' := suspend_sstepA (specPtr t) σ _ hsus
  have hnq : ∀ d p, specPtr t ∉ σ'.readyQueues d p := fun d p hm => by
    obtain ⟨z, hz, hr⟩ := sr.run.1 d p _ hm
    obtain ⟨y, hy1, hy2⟩ := hy
    rw [hy1] at hz
    cases hz
    rw [hy2] at hr
    cases hr
  have inv := suspend_invA (m := m) (n := n) ⟨J.sinv, J.sidle, J.sact⟩ J.noSwitch X.tcb
    (fun e' he => (X.ep e' he).2) (fun n' he => (X.ntfn n' he).2.imp fun _ h => h.1) X.rep hti hidles hsus hnq
  have hsub : ∀ c, ∀ r ∈ stk c, r ∈ stack c := fun c r hr => by
    by_cases hc : c ∈ Z.C
    · exact K.stackSubA J.reply rs c hc r hr
    · rw [estk] at hr
      simp only [if_neg hc] at hr
      cases hr
  have bufAl : UtBufAlA Z.T σ' := K.utBufAlA J.bufAl fun u hu => by
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
    exact ⟨x0, hx0⟩
  have idle : IdleNoFaultA m σ' := K.idleNoFaultA J.idleNoFault
  have sinv := inv.1.sinv
  have sidle := inv.1.sidle
  have sact := inv.1.sact
  have nsw := inv.2
  have KB : BlkOthA (specPtr t) σ σ' := suspend_blkOthA X.tcb (fun e' he => (X.ep e' he).2)
    (fun n' he => (X.ntfn n' he).2.imp fun _ h => h.1) hsus
  have buf : BufCover st Z.T Bf s' σ' := J.toBA.bufCover_susA w (Fl4ProofsA64.P1.K8.Foot.d foot) K
  have bq : BlkQueuedA Z.T E N (L.mem s') σ' := J.toBA.blkQ_susA hy KB ep rn
  have hvr : ∀ sc ∈ Z.C, ∀ r ∈ stk sc, RBlk st s' r :=
    J.toBA.vr_susA blk X.tcb KB oth hsub (fun sc hc r h hq => by
      obtain ⟨⟨z, k, hz, -⟩, -⟩ := J.reply.stackRel sc hc
      have hsw := J.reply.scWithReply_some hc (hsub sc r h) (J.scCov.reply _)
      obtain ⟨⟨z', k', hz', hl⟩, -⟩ := rs.stackRel sc hc
      exact suspend_unlinkedA X.tcb hq hz hsw hsus z' k' hz' (by rw [hl]; exact List.mem_map_of_mem h)) rs ep
  have scCov : ScCovA Z.C m σ' := fun r y k h => by
    obtain ⟨y', hy'⟩ := SSz r y k h
    exact J.scCov r y' k hy'
  have J' := JStage3TA.of_schedWrSN (blkQ := bq) J (stack' := stk) hsub (Ac' := Ac) (Q := Q) (Rl := Rl)
    (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s') (a' := a) (σ' := σ') w HS SSz (Sched.qk_of hsus) hum J.j.1.ar (fun _ _ => rfl)
    bufAl ent sq poolOff sr scCov ep rn rs buf idle mcp yr sinv sidle rv hvr nsw sact j.1 (by rw [hQ7]; exact j.2)
  exact ⟨rfl, σ', stk, Q, Rl, hspec, w, ⟨HS, SSz, hum⟩, osk, hy, J', KB⟩

end

end

end Fl4ProofsA64.P3
