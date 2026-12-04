/-
P3 (line mmuAD, gen 42b53, the ruling's items 2 and 3): **the spec side of the deletion loop's finalisation step at
the record** (P3/VmDelRec's `VmEptDelSt`): the three spec facts the record carries besides `VmEptState`, across the
extended spec's `finaliseCapVF` (Ext/VirtKernelF), spec only.

* `RelK R m`: every outcome of `m` is `R`-related to its start; `relk_bind`, `relk_pure`, `relk_when` for a reflexive,
  transitive `R`. **`relk_finaliseCapVF`**: `finaliseCapVF`'s one case split — an unhooked cap is `finaliseCap`
  (P3/VirtF13's `finaliseCapVF_eq`); the hooked ones are `finaliseCap`, `vcpuDetachF`, `getVcpu`, `guestUnmap` and
  `ioPortRevoke` steps. P3/SpecNoSwitch's `AK`, P3/SpecGlob's `NSK`, P3/SpecGlobFK's `GK` are `RelK` instances.
* The read-only lookups: `findGuestRoot`, `guestLookupSlot` (P3/VirtNoRunDel's `ik_guestLookupSlot`, generalised in
  place this gen, at `P = (· = σ0)`) and `getEpt` keep the state (`KeepSt`); so `guestUnmap` and `ioPortRevoke` keep
  any `Vs.FK f` their arch `setObject` keeps (`fk_guestUnmap`, `fk_ioPortRevoke`): at `archF`
  (P3/XTopJointFinVsSpec's `fa_setObject`) and at `gloF` (`gk_setObject`).
* **Item 2.** `ak_finaliseCapVF` / **`ak_finaliseCapVF_ns`** (`NoSwitch` kept, from `ak_finaliseCap`,
  `ak_vcpuDetachF`, `ak_of_archF`); `nsk_finaliseCapVF` (caps only emptied: `nsk_finaliseCap`, `NKC` for
  `vcpuDetachF` — `nkc_vcpuDetachF` from SpecFinFrames' `nkc_asUser` / `nkc_setMrs` / `nkc_lookupIpcBuffer` and
  `nkc_setThreadState` — and `SlotK.of_archF`), `gk_finaliseCapVF`, hence **`SpecGlob.finVF`**.
* **Item 3 (scoped: no new spec fact, no new premise).** **`ppr0_vcpuDetachF`**: `vcpuDetachF t` keeps `PPR0` from
  any state. `vcpuDetachF` reads `t`'s state itself and reports only from `runningVM`, so: the report
  `vmReportF t 0` writes `t`'s TCB (registers, MRs, `setThreadState t running`) and a VCPU; `TR False False`
  (P3/SpecPPR, `tk_auto`) gives the SC links kept for unblocked threads, `TR (· = t) True` (`TKN`) gives `Chg` for
  every thread but `t`, and for `t` (`runningVM` before, so not inactive and unblocked, its SC link kept) `Chg`
  before says `t` is the current thread or not on the current SC; `CtNQ` by P3/SpecPPRQ's `QK` (`NQ` of the current
  thread: the only enqueue, `reschedule_required`'s, is of a pending switch target, none by `NoSwitch`); the
  current thread by `DK`, the idle thread by `GK`, the action by `AK`. The VCPU write (`vcpuUpdate`) is an `archF`
  step (`ppk_of_archF`). So the record's `PPR0` needs neither `t ≠ curThread` nor an invariant.

* **Gen 42b54 (item 2).** `guestUnmap` and `ioPortRevoke` are `archF` steps (`fk_guestUnmap` / `fk_ioPortRevoke` at
  `fa_setObject`), so P3/XTopJointFinVsSpec's `ArFr.of_eq` gives an `ArFr` frame; **`PPK.of_arFr`** (an `ArFr` step
  keeps what `PPR0` reads: no SC or TCB object changes, the scheduler fields kept) and `PPR0.of_ppk` give
  **`ppr0_guestUnmap`** and **`ppr0_ioPortRevoke`**.

No named premise. New file (root import after P3/VmDelPP); the in-place change it uses is P3/VirtNoRunDel's
`ik_guestLookupSlot` (`ns_guestLookupSlot` its projection, statement unchanged).
-/
import Fl4Proofs.P3.EptFinThreadSpec
import Fl4Proofs.P3.SpecPPRQ
import Fl4Proofs.P3.SpecFinFrames
import Fl4Proofs.P3.VirtNoRunDel
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

noncomputable section

section
open Fl4Spec Fl4Proofs.P3.Vs

/-! ## Relation-kept steps and `finaliseCapVF`'s case split -/

/-- Every outcome of `m` is `R`-related to its start. -/
def RelK (R : State Unit → State Unit → Prop) {α : Type} (m : NonDet (State Unit) α) : Prop :=
  ∀ σ x, x ∈ (m σ).1 → R σ x.2

variable {R : State Unit → State Unit → Prop}

theorem relk_bind (ht : ∀ a b c, R a b → R b c → R a c) {α β : Type} {m : NonDet (State Unit) α}
    {f : α → NonDet (State Unit) β} (hm : RelK R m) (hf : ∀ a, RelK R (f a)) : RelK R (m >>= f) := by
  intro σ x ⟨y, hy, hx⟩
  exact ht _ _ _ (hm σ y hy) (hf y.1 y.2 x hx)

theorem relk_pure (hr : ∀ σ, R σ σ) {α : Type} (a : α) : RelK R (pure a : NonDet (State Unit) α) := by
  intro σ x hx; rw [Set.mem_singleton_iff.1 hx]; exact hr σ

theorem relk_when (hr : ∀ σ, R σ σ) (P : Prop) [Decidable P] {m : NonDet (State Unit) Unit} (h : RelK R m) :
    RelK R (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · intro σ x hx; rw [Set.mem_singleton_iff.1 hx]; exact hr σ

/-- **`finaliseCapVF`'s case split** (module docstring). -/
theorem relk_finaliseCapVF (hr : ∀ σ, R σ σ) (ht : ∀ a b c, R a b → R b c → R a c)
    (hfin : ∀ c b, RelK R (finaliseCap (Z := Unit) c b)) (hdet : ∀ t, RelK R (vcpuDetachF (Z := Unit) t))
    (hgv : ∀ v, RelK R (getVcpu (Z := Unit) v))
    (hgu : ∀ a g p l t, RelK R (guestUnmap (Z := Unit) a g p l t)) (hio : ∀ c, RelK R (ioPortRevoke (Z := Unit) c))
    (c : Cap) (b : Bool) : RelK R (finaliseCapVF (Z := Unit) c b) := by
  by_cases hh : FinaliseHooked c
  swap
  · rw [VirtF13.finaliseCapVF_eq c b hh]; exact hfin c b
  cases c with
  | threadCap t =>
    show RelK R (NonDet.when b (vcpuDetachF t) >>= fun _ => finaliseCap (.threadCap t) b)
    exact relk_bind ht (relk_when hr _ (hdet t)) fun _ => hfin _ _
  | archObjectCap a =>
    cases a with
    | vcpuCap v =>
      show RelK R (if b then (do
          let st ← getVcpu v
          match st.tcb with
          | some t => vcpuDetachF t
          | none => pure ()
          return (Cap.nullCap, Cap.nullCap)) else return (Cap.nullCap, Cap.nullCap))
      split
      · refine relk_bind ht (hgv v) fun st => ?_
        dsimp only
        split
        · exact relk_bind ht (hdet _) fun _ => relk_pure hr _
        · exact relk_pure hr _
      · exact relk_pure hr _
    | eptCap p l m =>
      rcases m with _ | ⟨a, g⟩
      · cases hh
      · show RelK R (if b ∧ l ≠ 0 then (do
            guestUnmap a g p l true
            return (Cap.nullCap, Cap.nullCap)) else finaliseCap (.archObjectCap (.eptCap p l (some (a, g)))) b)
        split
        · exact relk_bind ht (hgu _ _ _ _ _) fun _ => relk_pure hr _
        · exact hfin _ _
    | pageCap d p ri mt sz m =>
      rcases m with _ | ⟨a, g⟩ <;> cases mt <;> try cases hh
      show RelK R (do
        NonDet.when (a ≠ 0) <| guestUnmap a g p (pageBitsForSize sz) false
        return (Cap.nullCap, Cap.nullCap))
      exact relk_bind ht (relk_when hr _ (hgu _ _ _ _ _)) fun _ => relk_pure hr _
    | ioPortCap f l o =>
      show RelK R (ioPortRevoke (.ioPortCap f l o) >>= fun _ => finaliseCap (.archObjectCap (.ioPortCap f l o)) b)
      exact relk_bind ht (hio _) fun _ => hfin _ _
    | _ => cases hh
  | _ => cases hh

/-! ## The read-only lookups -/

theorem ik_of_keepSt {α : Type} {m : NonDet (State Unit) α} (h : KeepSt m) (P : State Unit → Prop) :
    SInv.IK P m := fun σ hP x hx => by rw [h σ x hx]; exact hP

theorem keepSt_of_ik {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ0, SInv.IK (· = σ0) m) : KeepSt m :=
  fun σ x hx => h σ σ rfl x hx

theorem fk_of_keepSt {β α : Type} {f : State Unit → β} {m : NonDet (State Unit) α} (h : KeepSt m) : Vs.FK f m :=
  fun σ x hx => by rw [h σ x hx]

theorem keepSt_getEpt (p : ObjRef) : KeepSt (getEpt (Z := Unit) p) :=
  keepSt_of_ik fun _ => by unfold getEpt; ns_auto

theorem keepSt_findGuestRoot (asid : Asid) : KeepSt (ExceptT.run (findGuestRoot (Z := Unit) asid)) :=
  keepSt_of_ik fun _ => by unfold findGuestRoot; ns_auto

theorem keepSt_guestLookupSlot (root : ObjRef) (gpa : Word) (level : Nat) :
    KeepSt (ExceptT.run (guestLookupSlot (Z := Unit) root gpa level)) :=
  keepSt_of_ik fun _ => VirtNoRunDel.ik_guestLookupSlot (fun t => ik_of_keepSt (keepSt_getEpt t) _) root gpa level

theorem keepSt_getVcpu (v : ObjRef) : KeepSt (getVcpu (Z := Unit) v) :=
  keepSt_of_ik fun _ => by unfold getVcpu; ns_auto

/-- `guestUnmap` keeps the fields preserved by writes to an EPT table. -/
theorem fk_guestUnmapEpt {β : Type} {f : State Unit → β}
    (hs : ∀ p l es, Vs.FK f (setObject (Z := Unit) p (.archObj (.ept l es))))
    (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    Vs.FK f (guestUnmap (Z := Unit) asid gpa ptr level table) := by
  unfold guestUnmap
  refine dk_bind (fk_of_keepSt (keepSt_findGuestRoot _)) fun r => ?_
  rcases r with _ | root
  · exact dk_pure _
  refine dk_bind (fk_of_keepSt (keepSt_guestLookupSlot _ _ _)) fun t => ?_
  rcases t with _ | tbl
  · exact dk_pure _
  refine dk_bind (fk_of_keepSt (keepSt_getEpt _)) fun e => ?_
  obtain ⟨_, es⟩ := e
  dsimp only
  apply dk_unless
  unfold storeGuestEntry
  exact dk_bind (fk_of_keepSt (keepSt_getEpt _)) fun ⟨l, _⟩ => hs _ l _

/-- `guestUnmap` keeps what its arch `set_object` keeps. -/
theorem fk_guestUnmap {β : Type} {f : State Unit → β}
    (hs : ∀ p (a : ArchKernelObj), Vs.FK f (setObject (Z := Unit) p (.archObj a)))
    (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    Vs.FK f (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  fk_guestUnmapEpt (fun p l es => hs p (.ept l es)) asid gpa ptr level table

/-- `vcpuUpdate` keeps what its arch `set_object` keeps. -/
theorem fk_vcpuUpdate {β : Type} {f : State Unit → β}
    (hs : ∀ p (a : ArchKernelObj), Vs.FK f (setObject (Z := Unit) p (.archObj a))) (v : ObjRef)
    (g : VcpuState → VcpuState) : Vs.FK f (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  exact dk_bind (fk_of_keepSt (keepSt_getVcpu _)) fun _ => hs _ _

/-- `ioPortRevoke` keeps what its arch `set_object` keeps. -/
theorem fk_ioPortRevoke {β : Type} {f : State Unit → β}
    (hs : ∀ p (a : ArchKernelObj), Vs.FK f (setObject (Z := Unit) p (.archObj a))) (c : ArchCap) :
    Vs.FK f (ioPortRevoke (Z := Unit) c) := by
  unfold ioPortRevoke
  split
  · exact dk_bind (dk_gets _) fun _ => dk_when _ (fk_vcpuUpdate hs _ _)
  · exact dk_pure _

/-! ## Item 2: `NoSwitch` and `SpecGlob` across `finaliseCapVF` -/

theorem ak_finaliseCapVF (c : Cap) (b : Bool) : AK (finaliseCapVF (Z := Unit) c b) :=
  relk_finaliseCapVF (R := ASt) ASt.refl (fun _ _ _ => ASt.trans) ak_finaliseCap ak_vcpuDetachF ak_getVcpuV
    (fun _ _ _ _ _ => ak_of_archF (fk_guestUnmap fa_setObject _ _ _ _ _))
    (fun _ => ak_of_archF (fk_ioPortRevoke fa_setObject _)) c b

/-- **`finaliseCapVF` keeps `NoSwitch`** (module docstring). -/
theorem ak_finaliseCapVF_ns {c : Cap} {b : Bool} {σ : State Unit} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (finaliseCapVF (Z := Unit) c b σ).1) (hN : NoSwitch σ) : NoSwitch x.2 :=
  (ak_finaliseCapVF c b).noSwitch hx hN

theorem nkc_getVcpuV (v : ObjRef) : NKC (getVcpu (Z := Unit) v) :=
  fun σ x hx => by rw [keepSt_getVcpu v σ x hx]; exact CKeep.refl σ

theorem nkc_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : NKC (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  exact nkc_bind (nkc_getVcpuV v) fun _ => nkc_setObject (fun _ _ h => by cases h) (fun _ h => by cases h)

/-- One step of the `NKC` proofs below (SpecCaps' `nkc_step` with the report's leaves). -/
macro "vd_nkc" : tactic => `(tactic| first
  | exact nkc_asUser _ _ | exact nkc_lookupIpcBuffer _ _ | exact nkc_setMrs _ _ _ | exact nkc_setThreadState _ _
  | exact nkc_getVcpuV _ | exact nkc_vcpuUpdateV _ _ | nkc_step)

theorem nkc_vmReportF (t : ObjRef) (badge : Word) : NKC (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  iterate 20 (iterate 20 (try vd_nkc))

theorem nkc_vcpuDetachF (t : ObjRef) : NKC (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  refine nkc_bind (nkc_gets _) fun vo => ?_
  cases vo with
  | none => exact nkc_pure _
  | some v =>
    exact nkc_bind (nkc_threadGet _ _) fun _ => nkc_bind (nkc_when (nkc_vmReportF _ _)) fun _ => nkc_vcpuUpdateV _ _

theorem nsk_finaliseCapVF (c : Cap) (b : Bool) : NSK (finaliseCapVF (Z := Unit) c b) :=
  relk_finaliseCapVF (R := SlotK) SlotK.refl (fun _ _ _ => SlotK.trans) nsk_finaliseCap (fun t => nsk_of_nkc (nkc_vcpuDetachF t))
    (fun v => nsk_of_nkc (nkc_getVcpuV v))
    (fun _ _ _ _ _ σ x hx => SlotK.of_archF (fk_guestUnmap fa_setObject _ _ _ _ _ σ x hx))
    (fun _ σ x hx => SlotK.of_archF (fk_ioPortRevoke fa_setObject _ σ x hx)) c b

theorem gk_finaliseCapVF (c : Cap) (b : Bool) : GK (finaliseCapVF (Z := Unit) c b) :=
  relk_finaliseCapVF (R := fun σ σ' => gloF σ' = gloF σ) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    gk_finaliseCap gk_vcpuDetachF gk_getVcpuV (fun _ _ _ _ _ => fk_guestUnmap (fun p _ => gk_setObject p _) _ _ _ _ _)
    (fun _ => fk_ioPortRevoke (fun p _ => gk_setObject p _) _) c b

/-- **`finaliseCapVF` keeps `SpecGlob`** (module docstring; `SpecGlob.fin`'s twin). -/
theorem SpecGlob.finVF {c : Cap} {b : Bool} {σ : State Unit} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (finaliseCapVF (Z := Unit) c b σ).1) (h : SpecGlob σ) : SpecGlob x.2 :=
  h.of_slotK (nsk_finaliseCapVF c b σ x hx) ((gk_finaliseCapVF c b).inode hx) ((gk_finaliseCapVF c b).idle hx)


/-! ## Item 3: `PPR0` across `vcpuDetachF` -/

section PP
open Fl4Proofs.P3.PPS Fl4Proofs.P3.PPNQ
variable {E : ObjRef → Prop} {W : Prop} {c : ObjRef}

/-- One step of the `TK` proofs below (SpecPPR's `tk_auto` with the VCPU's arch `set_object`). -/
macro "vd_tk" : tactic => `(tactic| first
  | (exact tk_setObject _ _ (fun _ _ h => by cases h) (fun _ h => by cases h)) | tk_leaf | tk_step0)

theorem tk_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : TK E W c (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  refine tk_bind (fun σ _ x hx => by rw [keepSt_getVcpu v σ x hx]; exact TR.refl _) fun _ => ?_
  exact tk_setObject _ _ (fun _ _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)

theorem tk_vmReportF (t : ObjRef) (badge : Word) : TK E False c (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext getVcpu
  iterate 20 (iterate 20 (try first | exact tk_vcpuUpdateV _ _ | vd_tk))

/-- `set_thread_state t` with `t` outside the `TR` frame (any state written). -/
theorem tkn_setThreadState (t : ObjRef) (ts : ThreadState) : TKN E W c t (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  exact tkn_bind (tkn_threadSet _ _) fun _ => tkn_of (by unfold setThreadStateAct setSchedulerAction; tk_auto)

theorem tkn_vmReportF (t : ObjRef) (badge : Word) : TKN E W c t (vmReportF (Z := Unit) t badge) := by
  unfold TKN vmReportF getTcbVcpu vmFullReply vmFaultIpNext getVcpu
  iterate 20 (iterate 20 (try first | exact tkn_setThreadState _ _ | exact tk_vcpuUpdateV _ _ | vd_tk))

theorem dk_vmReportF (t : ObjRef) (badge : Word) : DK (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext vcpuUpdate setVcpu getVcpu
  dk_auto

theorem qk_vmReportF (t : ObjRef) (badge : Word) : QK c (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext vcpuUpdate setVcpu getVcpu
  qk_auto

theorem qk_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : QK c (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu getVcpu
  qk_auto

theorem dk_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : DK (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu getVcpu
  dk_auto

/-- **`Chg` across the report of a `runningVM` thread** (module docstring). -/
theorem chg_vmReportF {t : ObjRef} {σ : State Unit} {y : Unit × State Unit} {xt : Tcb}
    (hy : y ∈ (vmReportF (Z := Unit) t 0 σ).1) (hk : σ.kheap t = some (.tcb xt)) (hrun : xt.tcbState = .runningVM)
    (hC : Chg σ) : Chg y.2 := by
  have h0 : TR (fun _ => False) False σ y.2 := tk_vmReportF (c := σ.curSc) t 0 σ rfl y hy
  have h1 : TR (fun u => False ∨ u = t) True σ y.2 := tkn_vmReportF (E := fun _ => False) (c := σ.curSc) t 0 σ rfl y hy
  have hct := (dk_vmReportF t 0).ct hy
  intro u z hu hs
  by_cases hn : z.tcbState = .inactive
  · exact Or.inr hn
  rw [h1.csc] at hs
  left
  rw [hct]
  rcases h1.chg trivial u z hu hs hn with (h | rfl) | ⟨x, hx, hxs, hxn⟩
  · exact h.elim
  · rcases h0.tst u z hu with h | ⟨x, hx, hb⟩
    · exact h.elim
    · rw [hk] at hx
      cases hx
      have hnb : NotBlk xt.tcbState := by
        rw [hrun]
        simp [NotBlk, Notif.NotIpcBlk]
      rcases (hb hnb).2 with e | e
      · rw [e] at hs
        rcases hC u xt hk hs with e2 | e2
        · exact e2
        · rw [hrun] at e2; cases e2
      · rw [e] at hs; cases hs
  · rcases hC u x hx hxs with e | e
    · exact e
    · exact absurd e hxn

/-- **`vcpuDetachF` keeps `PPR0`** (module docstring; the ruling's item 3). -/
theorem ppr0_vcpuDetachF {t : ObjRef} {σ σ' : State Unit} (hx : ((), σ') ∈ (vcpuDetachF (Z := Unit) t σ).1)
    (hP : PPR0 σ) : PPR0 σ' := by
  unfold vcpuDetachF getTcbVcpu at hx
  obtain ⟨y0, hy0, hx⟩ := hx
  have e0 : y0 = (tcbVcpuOf σ t, σ) := hy0
  subst e0
  dsimp only at hx
  cases hvo : tcbVcpuOf σ t with
  | none =>
    rw [hvo] at hx
    obtain rfl : σ' = σ := congrArg Prod.snd (Set.mem_singleton_iff.1 hx)
    exact hP
  | some v =>
    rw [hvo] at hx
    obtain ⟨y1, hy1, hx⟩ := hx
    obtain ⟨e1, xt, hk, hst⟩ := getThreadState_mem hy1
    obtain ⟨y2, hy2, hx⟩ := hx
    rw [e1] at hy2
    -- the report (from `runningVM` only), then the VCPU write
    have hP2 : PPR0 y2.2 := by
      unfold NonDet.when at hy2
      split at hy2
      · rename_i hr
        have hrun : xt.tcbState = .runningVM := hst.trans hr
        have h0 : TR (fun _ => False) False σ y2.2 := tk_vmReportF (c := σ.curSc) t 0 σ rfl y2 hy2
        have hct := (dk_vmReportF t 0).ct hy2
        have hQ := qk_vmReportF (c := σ.curThread) t 0 σ y2 hy2 ⟨hP.1.2.2.2.2, hP.1.2.1 _⟩
        refine PPR0.of_tr hP h0 hct ((gk_vmReportF t 0).idle hy2) (fun hn => (ak_vmReportF t 0).noSwitch hy2 hn)
          (chg_vmReportF hy2 hk hrun hP.1.2.2.2.1) fun d p => ?_
        rw [hct]; exact hQ.1 d p
      · obtain rfl : y2 = ((), σ) := Set.mem_singleton_iff.1 hy2
        exact hP
    have h0 : TR (fun _ => False) True y2.2 σ' := tk_vcpuUpdateV (c := y2.2.curSc) v _ y2.2 rfl _ hx
    have hct := (dk_vcpuUpdateV v _).ct hx
    have hQ := qk_vcpuUpdateV (c := y2.2.curThread) v _ y2.2 _ hx ⟨hP2.1.2.2.2.2, hP2.1.2.1 _⟩
    refine PPR0.of_tr hP2 h0 hct ((gk_vcpuUpdateV v _).idle hx) (fun hn => (ak_vcpuUpdateV v _).noSwitch hx hn)
      (Chg.of_tr hP2.1.2.2.2.1 h0 hct) fun d p => ?_
    rw [hct]; exact hQ.1 d p

end PP

/-! ## Gen 42b54 (item 2): `PPR0` across `guestUnmap` / `ioPortRevoke` -/

/-- **An arch-frame step keeps what `PPR0` reads** (module docstring). -/
theorem PPK.of_arFr {σ σ' : State Unit} (h : ArFr σ σ') : PPK σ σ' := by
  refine ⟨h.cons, h.time, h.csc, fun u hu => by rw [h.rel] at hu; exact hu, fun p y n hp => ?_, fun p y hp => ?_,
    h.ct, h.idle, fun hn => by rw [h.act]; exact hn, fun p x y hx hp hi => ?_,
    fun hq => by unfold CtNQ; rw [h.rq, h.ct]; exact hq⟩
  · rcases h.kh p with e | ⟨a, a', -, e, -⟩
    · rw [e] at hp; exact hp
    · rw [e] at hp; cases hp
  · rcases h.kh p with e | ⟨a, a', -, e, -⟩
    · rw [e] at hp; exact ⟨y, hp, rfl, id⟩
    · rw [e] at hp; cases hp
  · rcases h.kh p with e | ⟨a, a', -, e, -⟩
    · rw [e, hx] at hp; cases hp; exact Or.inl hi
    · rw [e] at hp; cases hp

/-- **`guestUnmap` keeps `PPR0`** (an `archF` step; module docstring). -/
theorem ppr0_guestUnmap {asid : Asid} {gpa : Word} {ptr : ObjRef} {level : Nat} {table : Bool} {σ : State Unit}
    {x : Unit × State Unit} (hx : x ∈ (guestUnmap (Z := Unit) asid gpa ptr level table σ).1) (hP : PPR0 σ) :
    PPR0 x.2 :=
  hP.of_ppk (PPK.of_arFr (ArFr.of_eq (fk_guestUnmap fa_setObject asid gpa ptr level table σ x hx)))

/-- **`ioPortRevoke` keeps `PPR0`** (an `archF` step; module docstring). -/
theorem ppr0_ioPortRevoke {c : ArchCap} {σ : State Unit} {x : Unit × State Unit}
    (hx : x ∈ (ioPortRevoke (Z := Unit) c σ).1) (hP : PPR0 σ) : PPR0 x.2 :=
  hP.of_ppk (PPK.of_arFr (ArFr.of_eq (fk_ioPortRevoke fa_setObject c σ x hx)))


end

end

end Fl4Proofs.P3
