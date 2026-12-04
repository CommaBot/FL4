/-
P3 (AArch64, delete hooks, slice "record-level `sched.suspend`"): **`sched.suspend` at the Stage-3 record**, for a
thread running no VCPU (`RUN_VCPU = 0`). Shared by `finHookThreadA` and the `TCB_Suspend` arm.

* `JStage3TA.bufXOffA`: the buffer words are extra words off the footprint (`JStage3A.bufXOffA` over the per-step
  record).
* `suspend_stepA`: `suspend_refinesA` and `suspend_footA` at one outcome.
* `JStage3TA.suspend_recA`: the record rebuilt after `suspend`. The relations, entry invariant, queue invariant,
  ASID pool words, J5 and `RunVcpuInv` are proved here. The conclusion is a function of the facts NOT proved here.

The spec-side post-state facts (`sinv`, `sidle`, `sact`, `noSwitch`, `bufAl`, `idleNoFault`, the new reply stacks
being sub-lists of the old) are proved from `DelSuspendSpecA`, for a thread that is not any core's idle thread
(`hti`, `hidles`, caller premises).

[P] (OPEN, not discharged anywhere yet; each is a premise of the record continuation): `bufCover`, `blkQ`, `vr`,
`j7` at the post-state. The `DelXA` fields are
not carried. The scheduler action word is not `t` by the record's `noSwitch`.
`hXvs` (the buffer words are off the VSpace words, as `of_schedWrX` takes it) and `X.runW` (`RUN_VCPU = 0`; the live `cancel_run` arm is not handled) are caller premises. [S] and [P]
platform premises are `suspend_refinesA`'s.
-/
import Fl4ProofsA64.P3.DelSuspendSpecA
import Fl4ProofsA64.P3.Stage3TcbSuspFrA
import Fl4ProofsA64.P3.TcbRegsContA
import Fl4ProofsA64.P3.DelNtfnRecA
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
  vcw := fun v hv o ho hw => J.bufOff.vcw _ hw v hv o ho rfl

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
    (M : McpRelA Z.T (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (X : TcbSuspendReadyA st Z m N E R s σ t x) :
    sched.suspend st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
        ({((), σ')}, False) ∧
      WritesIn st s out.1 (fun b => SchedStepNWA (st := st) N E R Z m σ s b ∨ BufW Bf b) ∧
      SchedFrameA σ σ' ∧
      NtfnStateRel N Z.T (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      McpRelA Z.T (L.mem out.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem out.1) σ' ∧
      ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive ⦄ := by
  refine WP.spec_mono (WP.spec_and
    (suspend_refinesA (st := st) (ar := ar) hP P hc hmb hmax htu s a σ H RN HE HS M Y hC0 ht X.tcb X.reply X.ep
      X.ntfn X.rep X.runW X.runS X.on)
    (suspend_footA (st := st) (ar := ar) hP P hc hmb hmax htu s a σ H RN HE HS M Y hC0 ht X.tcb X.reply X.ep
      X.ntfn X.rep X.runW X.runS X.on)) ?_
  rintro out ⟨⟨ha, σ1, stk, h1, rn, rel, ep, rs, mcp, yr, -, hy⟩, σ2, h2, w, F⟩
  have e : σ2 = σ1 :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h2.symm.trans h1)))
  subst e
  exact ⟨ha, σ2, stk, h1, w, F, rn, rel, ep, rs, mcp, yr, hy⟩

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`sched.suspend` at the Stage-3 record** (module docstring). -/
theorem JStage3TA.suspend_recA [J7PpA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (X : TcbSuspendReadyA st Z m N E Rp s σ t x)
    (hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ BufW Bf b)
    (hti : specPtr t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) :
    sched.suspend st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack' Q Rl,
      (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
        ({((), σ')}, False) ∧
      WritesIn st s out.1 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) ∧
      SchedFrameA σ σ' ∧ OSKeep st OS s out.1 ∧
      (∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive) ∧
      (BufCover st Z.T Bf out.1 σ' → BlkQueuedA Z.T E N (L.mem out.1) σ' →
        (∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st out.1 r) →
        J7 { Z with Q := Q, R := Rl } H OS out.1 σ' m →
        JStage3TA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st) J7
          out.1 out.2 σ' m) ⦄ := by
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
      (Fl4ProofsA64.P1.sched.suspend.blk (st := st) (ar := ar) s a t J.blkA htH hna X.runW)
      (Fl4ProofsA64.P1.sched.suspend.rvi (st := st) (ar := ar) s a t J.blkA htH X.runW
        (by rw [J.tcbs]; exact J.runVcpu)))) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha, σ', stk', hspec, w, F, rn, rel, ep, rs, mcp, yr, hy⟩, ⟨blk, -⟩, rv⟩
  simp only at ha
  subst a'
  rw [J.tcbs] at rv
  have XO := J.bufXOffA
  have kb : L.ksb s' = L.ksb s := w.1
  have osk : OSKeep st OS s s' := OSKeep.of_off J.ent.os w fun y hy o o1 o2 h => by
    have hv : (wa y o).val = y.val + o.val := by
      have := J.ent.os.fit y hy
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hin : InOS OS (wa y o) := ⟨y, hy, by omega, by omega⟩
    exact h.elim (J.os_offStepNA (J.ent.os.al hy o1 o2) hin) fun hx => XO.os _ hx hin
  have irqW : ∀ i : U64, i.val < 5376 →
      L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) := fun i hi => by
    have hv := irqWordA_val J.sr.ksFit hi
    have hkb := J.sr.toSchedSRN.ksb_al
    refine w.mem_eq ?_ (fun h => h.elim (J.irq_offStepNA hi) (XO.irq i hi))
    show (irqWordA (L.ksb s) i).val % 8 = 0
    unfold Aligned at hkb
    omega
  have vsW : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ b, VsR (L.ksb s) Pt b → ¬ BufW Bf b) → ∀ b, VsR (L.ksb s) Pt b → L.mem s' b = L.mem s b := by
    intro Pt Ub vr hX b hb
    refine w.mem_eq (vr.al _ hb) (fun hw => hw.elim ?_ (hX b hb))
    intro hw
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega) hw
    · exact J.vsr_offStepNA vr hb h hw
  obtain ⟨Q, Rl, sr⟩ := rel
  have ent : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' :=
    ppEntA3 J.ent blk kb (utVsPt_keepA J.ent.vs kb fun b hb =>
      vsW _ _ J.vsOk hXvs b hb).1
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
      have hksz : ksSizeA = 788736 := rfl
      refine w.mem_eq ?_ (fun hw => hw.elim (J.asid_offStepNA (by omega) (by omega)) fun hx => by
        have := J.buf_ksA hx
        omega)
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have j5 := J.j5_keepA osk kb irqW σ'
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
  refine ⟨rfl, σ', stk, Q, Rl, hspec, w, ⟨HS, SSz, hum⟩, osk, hy, ?_⟩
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
  intro buf bq hvr j7
  have scCov : ScCovA Z.C m σ' := fun r y k h => by
    obtain ⟨y', hy'⟩ := SSz r y k h
    exact J.scCov r y' k hy'
  exact JStage3TA.of_schedWrSX (blkQ := bq) J (stack' := stk) hsub (Ac' := Ac) (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf)
    (s' := s') (a' := a) (σ' := σ') (X := BufW Bf) XO hXvs bufAl w HS SSz
    (fun _ _ => by rw [hum]) J.j.1.ar (fun _ _ => rfl) ent sq poolOff sr scCov ep rn rs buf idle mcp yr sinv sidle
    rv hvr nsw sact j5 j7

end

end

end Fl4ProofsA64.P3
