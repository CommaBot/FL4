/-
P3 (aarch64, A64-P3 S3 gen 10, ruling 13:44Z item 1): **the caller's restart keeps `JEntA`** — the A64 form of x86's
`P3/Restart` (`setThreadState_eq`, `restart_rel`). The CNode invocations set the caller to `Restart` before they
change slots (FL4 `decode_copy` / `decode_rotate`, the spec in `handle_invocation`); the A64 leaves take a whole
`JEntA`, so this proves once that the restart keeps it (x86 carried only the CSpace part, with `SlotsSame` explicit).

* Spec side, **`setThreadState_eqA`**: for a TCB of the heap whose restart leaves it schedulable (or that is not the
  current thread under `resume_cur_thread`), l4v's `set_thread_state` has the single outcome `setObjA σ t (tcb …)`:
  the TCB's `tcb_state` replaced, nothing else (no scheduler action change). `schedulable_ofA`: a runnable TCB bound
  to an active SC, outside the release queue, is schedulable.
* FL4 side, **`restart_wrA`**: `set_thread_state t TS_RESTART` of a bound thread with an active SC, out of the release
  queue, is the one `STATE` write (`schedule_tcb` does nothing: `is_schedA`, A64 P1's `schedule_tcb_sch`).
* **`JEntA.jxRestartA`**: `JAtZAX` across that write and that spec update — the footprint words other than the
  thread's `STATE` word keep their values (each kind apart from `stA t`: node words by `NodePlaced`, TCB fields by
  `TcbAddr`, SC / IRQ / global words as `Ω` words, slot words by `PlaceA`, VCPU words by `hvc`), the thread's state
  code becomes `Restart`'s.
* **`SInvXA.restartA`**: `SInvXA` across the spec update (the caller is not the idle thread, `Restart` is runnable,
  the IRQ node untouched: `SpecIrqA.updTcbA`).
* **`JEntA.restartA`**: the whole step: FL4's restart is the `STATE` write, the spec's has the single outcome, and
  `JEntA` holds afterwards (A64 P1's `SysL` / `SymL` across the restart by `sched.set_thread_state.dfR` and
  `SysL.df`, `BXI` and the queue ghosts by `sts_all`, `EntryInvA`'s `UserOK` / `VsTy` by the frame), with `SInvXA`
  carried and every slot word kept.

Case hypotheses of `JEntA.restartA` (decode-site facts, not premises; P1's own decode lemmas take the first four):
`SysPlace` and `SymL` at the decode (`P`, `Y`, as A64 P1's `restartS`), the caller runnable (`hrun`, `DecPre.run`),
bound to an active SC out of the release queue (`hcur`, P1's `restart_hB` shape); and two placement facts the entry
relation does not carry: the VSpace words `VsTy` reads are aligned and not the caller's `STATE` word (`hvs`; x86
`TopPlaced.disj`), the VCPU words of `Z.V` are not the caller's `STATE` word (`hvc`; x86 `TopPlaced.vo`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeCapsA
import Fl4ProofsA64.P1.FastRR
import Fl4ProofsA64.P1.MdbIrqC
import Fl4ProofsA64.P1.MdbArmTab
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec's `set_thread_state` -/

theorem nd_bind_oneA {σ α β : Type} {m : NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False))
    (f : α → NonDet σ β) : (m >>= f) s = f a s' := by
  simp only [nd_bind_applyA, h, Set.mem_singleton_iff, exists_eq_left, false_or]
  ext <;> simp

/-- A runnable TCB bound to an active SC, outside the release queue, is schedulable (l4v `schedulable`). -/
theorem schedulable_ofA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hr : runnable x.tcbState = true) {sc : ObjRef} (hs : x.tcbSchedContext = some sc) {y : SchedContext} {n : Nat}
    (hy : σ.kheap sc = some (.schedContext y n)) (ha : 0 < y.scRefillMax) (hq : t ∉ σ.releaseQueue) :
    schedulable t σ = true := by
  simp [schedulable, optPred, optMap, tcbsOfKh, tcbOf, scsOfKh, scOf, hk, hr, hs, hy, activeSc, ha, hq]

/-- **l4v's `set_thread_state` of a TCB** (x86 `setThreadState_eq`): when the update leaves the thread schedulable
(or it is not the current thread under `resume_cur_thread`), the single outcome is the TCB with its state replaced. -/
theorem setThreadState_eqA (σ : State Unit) (t : ObjRef) (x : Tcb) (hk : σ.kheap t = some (.tcb x))
    (ts : ThreadState)
    (hs : t = σ.curThread → σ.schedulerAction = .resumeCurThread →
      schedulable t (setObjA σ t (.tcb { x with tcbState := ts })) = true) :
    setThreadState (Z := Unit) t ts σ = ({((), setObjA σ t (.tcb { x with tcbState := ts }))}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  have ha : (NonDet.assert (aType (.tcb x) = aType (.tcb { x with tcbState := ts })) :
      NonDet (State Unit) Unit) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, aType]
  have h1 : threadSet (Z := Unit) (fun tcb => { tcb with tcbState := ts }) t σ =
      ({((), setObjA σ t (.tcb { x with tcbState := ts }))}, False) := by
    unfold threadSet
    rw [nd_bind_singleA hg]
    unfold setObject
    rw [nd_bind_singleA ho, nd_bind_singleA ha, nd_bind_singleA (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    rfl
  unfold setThreadState
  rw [nd_bind_oneA h1]
  unfold setThreadStateAct
  rw [nd_bind_singleA (show NonDet.gets _ _ = _ from rfl), nd_bind_singleA (show NonDet.gets _ _ = _ from rfl),
    nd_bind_singleA (show NonDet.gets _ _ = _ from rfl)]
  unfold NonDet.when
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := h
    exact absurd (hs h1 h2) h3
  · rfl

/-! ## FL4's restart -/

section fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `is_schedulable` of a runnable thread bound to an active SC outside the release queue (A64 P2's `is_sched_of`;
the P2 timer files are outside this line's build). -/
theorem is_schedA {X : S} {t : U64} (h1 : Runnable (L.mem X (stA t))) (h2 : L.mem X (scA t) ≠ 0#u64)
    (h3 : (L.mem X (inqA t) &&& sched.Q_RELEASE) = 0#u64) (h4 : L.rmax X (L.mem X (scA t)) ≠ 0#u64) :
    sched.is_schedulable st X t = ok true := by
  unfold Runnable at h1
  unfold sched.is_schedulable
  rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) X t), decide_eq_true h1]
  simp only [bind_ok, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) X t)]
  simp only [bind_ok]
  rw [eq_of_spec_fd (obj.Sc.is_null.spec _), decide_eq_false h2]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  unfold sporadic.sc_active
  rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) X _)]
  have h4' : L.rmax X (L.mem X (scA t)) > 0#u64 := by
    have : (L.rmax X (L.mem X (scA t))).val ≠ 0 := fun e => h4 (UScalar.eq_of_val_eq (by simpa using e))
    scalar_tac
  simp only [bind_ok, h4', decide_true, ↓reduceIte]
  rw [eq_of_spec_fd (sched.in_release_queue.spec (L := L) X t)]
  simp [h3]

theorem maxA_eqA (c : U64) : maxA c = wa c 72#u64 := by unfold maxA layout.sc.REFILL_MAX; rfl

/-- **FL4's restart of a bound thread with an active SC, out of the release queue, is its `STATE` write.** -/
theorem restart_wrA {s : S} {t : U64} (hta : TcbAddr t)
    (hsc : L.mem s (scA t) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64)
    (hiq : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hma : Aligned (maxA (L.mem s (scA t)))) (hmx : stA t ≠ maxA (L.mem s (scA t))) :
    sched.set_thread_state st s t sched.TS_RESTART = ok (L.wr s (stA t) sched.TS_RESTART) := by
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have aS : Aligned (scA t) := field_aligned (K := 3464#u64) hta (by simp) (by simp)
  have aQ : Aligned (inqA t) := field_aligned (K := 3592#u64) hta (by simp) (by simp)
  have nsc : stA t ≠ scA t := by
    rw [stA_eq]; exact field_ne (K2 := 3464#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have niq : stA t ≠ inqA t := by
    rw [stA_eq]; exact field_ne (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have hs : sched.is_schedulable st (L.wr s (stA t) sched.TS_RESTART) t = ok true := by
    apply is_schedA
    · rw [L.mem_wr_same sA]; exact runnable_restart
    · rw [mem_wr_ne' sA aS nsc]; exact hsc
    · rw [mem_wr_ne' sA aQ niq]; exact hiq
    · rw [mem_wr_ne' sA aS nsc]
      show L.mem _ (maxA _) ≠ 0#u64
      rw [mem_wr_ne' sA hma hmx]; exact hrm
  unfold sched.set_thread_state
  rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s t _)]
  simp only [bind_ok]
  exact schedule_tcb_sch _ _ hs

end fl4

/-! ## The relation across the restart -/

section rel
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The spec update of the restart: the TCB at `t` with its state replaced. -/
abbrev stUpdA (σ : State Unit) (t : ObjRef) (x : Tcb) (ts : ThreadState) : State Unit :=
  setObjA σ t (.tcb { x with tcbState := ts })

theorem stUpd_keep {σ : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState} {p : ObjRef} {o : KernelObject}
    (hk : σ.kheap t = some (.tcb x)) (h : σ.kheap p = some o) (ho : ∀ y, o ≠ .tcb y) :
    (stUpdA σ t x ts).kheap p = some o := by
  have e : p ≠ t := fun e => by subst e; rw [hk] at h; exact ho x (Option.some.inj h).symm
  simp [setObjA, Function.update_of_ne e, h]

theorem stUpd_back {σ : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState} {p : ObjRef} {o : KernelObject}
    (h : (stUpdA σ t x ts).kheap p = some o) (ho : ∀ y, o ≠ .tcb y) : σ.kheap p = some o := by
  by_cases e : p = t
  · subst e; simp [setObjA] at h; exact absurd h.symm (ho _)
  · simpa [setObjA, Function.update_of_ne e] using h

/-- The footprint words other than the thread's `STATE` word are apart from it (module docstring). -/
structure StOffA (Z : XSetsA) (s : S) (t : U64) : Prop where
  node : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → L.nodeAt s c o ≠ stA t
  fld : ∀ y ∈ Z.T, ∀ K : U64, K.val < 4096 → (y = t → K.val ≠ 3328) → wa y K ≠ stA t
  om : ∀ b, (b = wa (L.ksb s) 8#u64 ∨ b = wa (L.ksb s) 16#u64 ∨ (∃ i : U64, i.val < 5376 ∧ b = irqWordA (L.ksb s) i) ∨
    ∃ c ∈ Z.C, b = wa c 24#u64 ∨ b = wa c 72#u64) → b ≠ stA t
  slot : ∀ y, SlotWA Z.th y → ∀ K : U64, K.val < 32 → wa y K ≠ stA t
  vc : ∀ v ∈ Z.V, v ≠ stA t ∧ wa v 24#u64 ≠ stA t
  /-- (gen 12) The VSpace relation's words. -/
  vs : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → b ≠ stA t
  /-- (S3 gen 18) The Stage-2 / high-window relation's words. -/
  ext : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → b ≠ stA t

/-- A slot word of a placed typed heap by value, with its object. -/
theorem slotW_valA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {y : U64} (hy : SlotWA th y) :
    ∃ q k j, th q = some k ∧ 32 * (j + 1) ≤ k.size ∧ y.val = q.val + 32 * j ∧ (k = .tcb → j < 7) := by
  rcases hy with ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ | ⟨p, r, hr, idx, hl, rfl⟩
  · obtain ⟨k, hk, h1, h2⟩ := slotVA_of hP hr (j := i) (by rw [cnode_size]; omega)
    exact ⟨p, k, i, hk, h1, h2, fun e => by rw [hr] at hk; cases hk; cases e⟩
  · obtain ⟨k, hk, h1, h2⟩ := tcb_slotV hP ht hi
    exact ⟨p, k, i, hk, h1, h2, fun _ => by unfold tcbSlotsA at hi; omega⟩
  · obtain ⟨-, -, k, hk, h1, h2⟩ := cn_slotV hP hr hl
    exact ⟨p, k, _, hk, h1, h2, fun e => by rw [hr] at hk; cases hk; cases e⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The footprint is apart from the current thread's `STATE` word** at an entry state, given the VCPU words' (`hvc`). -/
theorem JEntA.stOffA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64) : StOffA (L := L) Z s (L.curW s) := by
  have q := E.sq
  obtain ⟨-, -, hX, -, hS⟩ := E.sys.ent.bxi
  have hT : ∀ y, y ∈ Z.T → y ∈ H.tcbs := fun y hy => by rw [E.tcbs]; exact hy
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hta : TcbAddr (L.curW s) := q.tcbs _ hct
  have hst : stA (L.curW s) = wa (L.curW s) 3328#u64 := stA_eq _
  have hΩ : ∀ b ∈ H.omega, b ≠ stA (L.curW s) := fun b hb e => by
    have := out_ne_field (q.omega b hb) hct hta (K := 3328#u64) (by simp)
    rw [← hst, e] at this; exact this rfl
  have hks : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 → wa (L.ksb s) o ≠ stA (L.curW s) :=
    fun o h1 h2 => hΩ _ (hS.ksΩ o h1 h2)
  refine ⟨fun c hc o ho => ?_, fun y hy K hK hne => ?_, fun b hb => ?_, fun y hy K hK => ?_, fun v hv => ?_,
    fun b hb => ?_, fun b hb => ?_⟩
  · rw [hst]; exact node_ne_field (q.nodes c hc) ho hct hta (by simp)
  · rw [hst]; exact field_ne (q.tcbs _ (hT y hy)) hta hK (by simp) (fun e => hne e)
  · rcases hb with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨c, hc, rfl | rfl⟩
    · exact hks _ (by simp) (by simp)
    · exact hks _ (by simp) (by simp)
    · exact hks (irqOffA i) (by rw [irqOffA_val hi]; omega) (by rw [irqOffA_val hi]; omega)
    · rw [← E.scs] at hc
      have e : scTcbA c = wa c 24#u64 := by unfold scTcbA layout.sc.TCB; rfl
      rw [← e]; exact hΩ _ (hS.sub _ (hX.1.fixW _ hc).1)
    · rw [← E.scs] at hc; rw [← maxA_eqA]; exact hΩ _ (hS.sub _ (hS.all _ hc).2.1)
  · obtain ⟨p, k, j, hp, hj, hyv, hk7⟩ := slotW_valA E.j.1.place hy
    have hf := E.j.1.place.fit p k hp
    have ht : Z.th (L.curW s) = some .tcb := (E.j.1.thT _).2 (by rw [← E.tcbs]; exact hct)
    intro e
    have ev := congrArg UScalar.val e
    rw [hst, tcb_wadd_val hta (by simp), wa_valm] at ev
    have e1 : (y.val + K.val) % 2 ^ 64 = y.val + K.val := Nat.mod_eq_of_lt (by omega)
    rw [e1] at ev
    have h3328 : (3328#u64 : U64).val = 3328 := by simp
    rw [h3328] at ev
    by_cases ep : p = L.curW s
    · subst ep
      rw [ht] at hp; cases hp
      have := hk7 rfl; omega
    · have hsz : (ObjKindA.tcb).size = 4096 := rfl
      rcases E.j.1.place.apart p (L.curW s) k .tcb hp ht ep with h | h <;> omega
  · obtain ⟨h1, h2⟩ := hvc v hv; exact ⟨fun e => h1 e.symm, fun e => h2 e.symm⟩
  · intro e
    have ev := tcb_wadd_val hta (o := 3328#u64) (by simp)
    rw [← hst, ← e] at ev
    have h3328 : (3328#u64 : U64).val = 3328 := by simp
    rw [h3328] at ev
    rcases (E.ap.vs b hb).2 _ hct with h | h <;> omega
  · intro e
    have ev := tcb_wadd_val hta (o := 3328#u64) (by simp)
    rw [← hst, ← e] at ev
    have h3328 : (3328#u64 : U64).val = 3328 := by simp
    rw [h3328] at ev
    rcases (E.ap.ext b hb).2 _ hct with h | h <;> omega

/-- `JAtZAX` across the restart's `STATE` write and its spec update (module docstring). -/
theorem JAtZAX.of_stA {t : U64} (J : JAtZAX (L := L) AR Z s a σ m) (O : StOffA (L := L) Z s t) (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) {ts : ThreadState} {v : U64} (hv : v.val = tsCodeA ts)
    (hal : ∀ b, FootA (L := L) Z s b → Aligned b) (sA : Aligned (stA t)) :
    JAtZAX (L := L) AR Z (L.wr s (stA t) v) a (stUpdA σ (specPtr t) x ts) m := by
  obtain ⟨J, V, X, Y⟩ := J
  set s2 := L.wr s (stA t) v
  set σ1 := stUpdA σ (specPtr t) x ts
  have kb : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have kc : L.cpu s2 = L.cpu s := L.cpu_wr _ _ _
  have hm : ∀ w, FootA (L := L) Z s w → w ≠ stA t → L.mem s2 w = L.mem s w :=
    fun w hw hn => mem_wr_ne' sA (hal w hw) (fun e => hn e.symm)
  have hnA : ∀ c ∈ Z.Cs, ∀ o, FootNA (L := L) Z s (L.nodeAt s c o) → o.val < 4288 →
      L.mem s2 (L.nodeAt s2 c o) = L.mem s (L.nodeAt s c o) := fun c hc o hf ho => by
    rw [nodeAt_ksb kb]; exact hm _ (.nslot _ hf) (O.node c hc o ho)
  have hN : ∀ c ∈ Z.Cs, L.mem s2 (L.nodeAt s2 c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
      L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
      L.mem s2 (L.nodeAt s2 c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
      L.mem s2 (L.nodeAt s2 c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) := fun c hc =>
    ⟨hnA c hc _ (.node _ _ hc (Or.inl rfl)) (by simp [layout.node.CUR_THREAD]),
      hnA c hc _ (.node _ _ hc (Or.inr (Or.inl rfl))) (by simp [layout.node.IDLE_THREAD]),
      hnA c hc _ (.node _ _ hc (Or.inr (Or.inr (Or.inl rfl)))) (by simp [layout.node.CUR_SC]),
      hnA c hc _ (.node _ _ hc (Or.inr (Or.inr (Or.inr rfl)))) (by simp [layout.node.IDLE_SC])⟩
  have hcpu := J.sch.cpuCs
  have hcur : ∀ o, (o = layout.node.SCHED_ACTION ∨ o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED ∨
      o = layout.node.REPROGRAM) → L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho
    rw [kc]
    have hf : FootNA (L := L) Z s (L.nodeAt s (L.cpu s) o) := by
      rcases ho with rfl | rfl | rfl | rfl
      · exact .cur _ (Or.inl rfl)
      · exact .cur _ (Or.inr rfl)
      · exact .cur2 _ (Or.inl rfl)
      · exact .cur2 _ (Or.inr rfl)
    have ho' : o.val < 4288 := by
      rcases ho with rfl | rfl | rfl | rfl <;>
        simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME, layout.node.CONSUMED, layout.node.REPROGRAM]
    exact hnA _ hcpu o hf ho'
  have hF : ∀ y ∈ Z.T, ∀ K : U64, K.val < 4096 → (y = t → K.val ≠ 3328) → FootNA (L := L) Z s (wa y K) →
      L.mem s2 (wa y K) = L.mem s (wa y K) := fun y hy K hK hne hf => hm _ (.nslot _ hf) (O.fld y hy K hK hne)
  have hTW : ∀ y ∈ Z.T, L.mem s2 (scA y) = L.mem s (scA y) ∧ L.mem s2 (affA y) = L.mem s (affA y) ∧
      L.mem s2 (wa y 3664#u64) = L.mem s (wa y 3664#u64) ∧ L.mem s2 (runVcpuA y) = L.mem s (runVcpuA y) ∧
      L.mem s2 (prioA y) = L.mem s (prioA y) ∧ L.mem s2 (domA y) = L.mem s (domA y) := fun y hy =>
    ⟨hF y hy 3464#u64 (by simp) (fun _ => by simp) (.tcb _ _ hy (Or.inr (Or.inl rfl))),
      hF y hy 3520#u64 (by simp) (fun _ => by simp) (.tcb _ _ hy (Or.inr (Or.inr (Or.inl rfl)))),
      hF y hy 3664#u64 (by simp) (fun _ => by simp) (.tcb _ _ hy (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      hF y hy 3672#u64 (by simp) (fun _ => by simp) (.tcb _ _ hy (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      hF y hy 3448#u64 (by simp) (fun _ => by simp) (.tcb2 _ _ hy (Or.inl rfl)),
      hF y hy 3432#u64 (by simp) (fun _ => by simp) (.tcb2 _ _ hy (Or.inr rfl))⟩
  have hSt : ∀ y ∈ Z.T, y ≠ t → L.mem s2 (stA y) = L.mem s (stA y) := fun y hy hne => by
    rw [stA_eq]; exact hF y hy 3328#u64 (by simp) (fun e => absurd e hne) (by rw [← stA_eq]; exact .tcb _ _ hy (Or.inl rfl))
  have hst2 : L.mem s2 (stA t) = v := L.mem_wr_same sA
  have hOm : ∀ b, (b = wa (L.ksb s) 8#u64 ∨ b = wa (L.ksb s) 16#u64 ∨
      (∃ i : U64, i.val < 5376 ∧ b = irqWordA (L.ksb s) i) ∨ ∃ c ∈ Z.C, b = wa c 24#u64 ∨ b = wa c 72#u64) →
      FootNA (L := L) Z s b → L.mem s2 b = L.mem s b := fun b hb hf => hm _ (.nslot _ hf) (O.om b hb)
  have hSl : ∀ y, SlotWA Z.th y → L.mem s2 y = L.mem s y ∧ L.mem s2 (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s2 (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s2 (wa y 24#u64) = L.mem s (wa y 24#u64) := by
    intro y hy
    have e0 : wa y 0#u64 = y := by
      apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    refine ⟨?_, hm _ (.slot _ _ hy (Or.inr (Or.inl rfl))) (O.slot y hy 8#u64 (by simp)),
      hm _ (.slot _ _ hy (Or.inr (Or.inr (Or.inl rfl)))) (O.slot y hy 16#u64 (by simp)),
      hm _ (.slot _ _ hy (Or.inr (Or.inr (Or.inr rfl)))) (O.slot y hy 24#u64 (by simp))⟩
    exact hm _ (.slot _ _ hy (Or.inl rfl)) (by have := O.slot y hy 0#u64 (by simp); rwa [e0] at this)
  have hcap : ∀ y, SlotWA Z.th y → capAtA (L.mem s2) y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨e1, e2, -, -⟩ := hSl y hy; unfold capAtA; rw [e1, e2]
  have hkt : σ1.kheap (specPtr t) = some (.tcb { x with tcbState := ts }) := by simp [σ1, setObjA]
  have hkn : ∀ y, y ≠ t → σ1.kheap (specPtr y) = σ.kheap (specPtr y) := fun y hy => by
    simp [σ1, setObjA, Function.update_of_ne (bv_ne hy)]
  have hsc : ∀ c ∈ Z.C, σ1.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => by
    obtain ⟨y, n, e, -⟩ := J.sch.sc c hc
    rw [e]; exact stUpd_keep hk e (fun _ h => by cases h)
  have hTk : ∀ y ∈ Z.T, ∀ x', σ.kheap (specPtr y) = some (.tcb x') → ∃ x'', σ1.kheap (specPtr y) = some (.tcb x'') ∧
      x''.tcbSchedContext = x'.tcbSchedContext ∧ x''.tcbDomain = x'.tcbDomain ∧
      x''.tcbPriority = x'.tcbPriority ∧ x''.tcbArch = x'.tcbArch ∧ x''.tcbExt = x'.tcbExt ∧
      (y ≠ t → x'' = x') := fun y hy x' e => by
    by_cases ey : y = t
    · subst ey; rw [hk] at e; cases e
      exact ⟨_, hkt, rfl, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩
    · exact ⟨x', by rw [hkn y ey]; exact e, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have st' : StateRelA Z.th (L.mem s2) σ1 := by
    refine ⟨fun p r hp => ?_, fun y hy => ?_⟩
    · obtain ⟨cs, h1, h2, h3⟩ := J.st.cnode p r hp
      refine ⟨cs, stUpd_keep hk h1 (fun _ h => by cases h), h2, fun idx hl => ?_⟩
      obtain ⟨ac, e, hr⟩ := h3 idx hl
      exact ⟨ac, e, by rw [hcap _ (Or.inr ⟨p, r, hp, idx, hl, rfl⟩)]; exact hr⟩
    · obtain ⟨x', h1, h2⟩ := J.st.tcb y hy
      have hyT : y ∈ Z.T := (J.thT y).1 hy
      by_cases ey : y = t
      · subst ey; rw [hk] at h1; cases h1
        refine ⟨_, hkt, fun i hi => ?_⟩
        obtain ⟨ac, e, hr⟩ := h2 i hi
        exact ⟨ac, e, by rw [hcap _ (Or.inl ⟨y, Or.inr ⟨hy, i, hi, rfl⟩⟩)]; exact hr⟩
      · refine ⟨x', by rw [hkn y ey]; exact h1, fun i hi => ?_⟩
        obtain ⟨ac, e, hr⟩ := h2 i hi
        exact ⟨ac, e, by rw [hcap _ (Or.inl ⟨y, Or.inr ⟨hy, i, hi, rfl⟩⟩)]; exact hr⟩
  have cdt' : CdtRelA st Z.th s2 σ1 Z.G :=
    CdtRelA.mkA (treeA_of_mem J.cdt.tree fun y hy => hSl y (Or.inl hy)) J.cdt.cdt J.cdt.cdt_slot
      (fun sl hs => by
        have := J.cdt.orig sl hs
        unfold revA at this ⊢; rw [(hSl _ (absSlot_w hs)).2.2.2]; exact this)
      J.cdt.par_slot J.cdt.po
  have sch' : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s2 σ1 m :=
    { core := by rw [kc]; exact J.sch.core
      cpuCs := by rw [kc]; exact J.sch.cpuCs
      curOfW := fun c hc => by rw [(hN c hc).1]; exact J.sch.curOfW c hc
      curScOfW := fun c hc => by rw [(hN c hc).2.2.1]; exact J.sch.curScOfW c hc
      cur := J.sch.cur
      csc := J.sch.csc
      idle := by
        unfold LawfulStore.idleW; rw [kc, (hN _ hcpu).2.1]; exact J.sch.idle
      idleOf := fun c hc => by rw [(hN c hc).2.1]; exact J.sch.idleOf c hc
      idleScOf := fun c hc => by rw [(hN c hc).2.2.2]; exact J.sch.idleScOf c hc
      act := by unfold LawfulStore.actionW; rw [hcur _ (Or.inl rfl)]; exact J.sch.act
      time := by
        unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcur _ (Or.inr (Or.inl rfl))]; exact J.sch.time
      aff := fun y hy => by rw [(hTW y hy).2.1]; exact J.sch.aff y hy
      affT := J.sch.affT
      tcb := fun y hy => by
        obtain ⟨x', e, h1, h2⟩ := J.sch.tcb y hy
        obtain ⟨x'', e', f1, -, -, -, -, f6⟩ := hTk y hy x' e
        refine ⟨x'', e', ?_, by rw [(hTW y hy).1, f1]; exact h2⟩
        by_cases ey : y = t
        · subst ey; rw [hk] at e; cases e; rw [hkt] at e'; cases e'; rw [hst2]; exact hv
        · rw [hSt y hy ey, f6 ey]; exact h1
      sc := fun c hc => by
        rw [hsc c hc, hOm _ (Or.inr (Or.inr (Or.inr ⟨c, hc, Or.inl rfl⟩))) (.sc _ hc)]; exact J.sch.sc c hc
      scOff := J.sch.scOff }
  have irq' : IrqRelA (L.mem s2) (L.ksb s2) σ1 :=
    ⟨fun i hi => by
      rw [kb, hOm _ (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))) (.irq _ hi)]; exact J.irq.st i hi,
     fun i hi => by rw [kb]; exact J.irq.node i hi,
     fun i hi => by rw [kb]; exact J.irq.nodeHi i hi⟩
  have rest' : SchedRestA (L := L) Z s2 σ1 m :=
    { rq := by rw [kc]; exact J.rest.rq
      rqDom := J.rest.rqDom
      rel := by rw [kc]; exact J.rest.rel
      consumed := by rw [hcur _ (Or.inr (Or.inr (Or.inl rfl)))]; exact J.rest.consumed
      repr := by rw [hcur _ (Or.inr (Or.inr (Or.inr rfl)))]; exact J.rest.repr
      curDom := by
        rw [kb, hOm _ (Or.inl rfl) (.glob _ (Or.inl rfl))]; exact J.rest.curDom
      domTime := by
        rw [kb, hOm _ (Or.inr (Or.inl rfl)) (.glob _ (Or.inr rfl))]; exact J.rest.domTime
      prio := fun y hy => by
        obtain ⟨x', e, h1, h2, h3⟩ := J.rest.prio y hy
        obtain ⟨x'', e', -, f3, f4, -⟩ := hTk y hy x' e
        exact ⟨x'', e', by rw [f3]; exact h1, by rw [(hTW y hy).2.2.2.2.2]; exact h2,
          by rw [(hTW y hy).2.2.2.2.1, f4]; exact h3⟩
      scMem := fun y hy => by rw [(hTW y hy).1]; exact J.rest.scMem y hy
      refillMax := fun c hc => by
        rw [hsc c hc, hOm _ (Or.inr (Or.inr (Or.inr ⟨c, hc, Or.inr rfl⟩))) (.sc2 _ hc)]
        exact J.rest.refillMax c hc }
  have J' : JAtZA (L := L) AR Z s2 a σ1 m :=
    { st := st'
      cdt := cdt'
      sch := sch'
      ar := J.ar
      place := by rw [kb]; exact J.place
      irq := irq'
      rest := rest'
      thT := J.thT
      csN := J.csN
      idleT := fun c hc => by rw [(hN c hc).2.1]; exact J.idleT c hc
      idleC := fun c hc => by rw [(hN c hc).2.2.2]; exact J.idleC c hc
      curT := fun c hc => by rw [(hN c hc).1]; exact J.curT c hc
      cscC := fun c hc => by rw [(hN c hc).2.2.1]; exact J.cscC c hc
      ksFit := by rw [kb]; exact J.ksFit
      scOffD := J.scOffD
      cv := fun y hy => by rw [hcap y (Or.inl hy)]; exact J.cv y hy
      pml := fun y hy => by rw [hcap y (Or.inl hy)]; exact J.pml y hy
      vs := by
        rw [kb]
        refine (J.vs.of_mem fun b hb => hm b (.nslot _ (.vs b hb)) (O.vs b hb)).of_spec rfl fun p hp => ?_
        by_cases ep : p = specPtr t
        · subst ep; exact absurd hk (J.vs.not_tcb hp)
        · simp [σ1, setObjA, Function.update_of_ne ep]
      ext := by
        refine (J.ext.of_mem fun b hb => hm b (.nslot _ (.ext b hb)) (O.ext b hb)).of_spec rfl fun q hq => ?_
        by_cases ep : specPtr q = specPtr t
        · rcases hq with hq | hq
          · exact absurd (by rw [ep]; exact hk) (J.vs.not_tcb (Or.inl ⟨q, hq, rfl⟩))
          · exact absurd (by rw [ep]; exact hk) (J.ext.not_tcb hq x)
        · simp [σ1, setObjA, Function.update_of_ne ep]
      vsu := J.vsuOf kb (fun b hb => by
          rcases hb with hb | hb
          · exact hm b (.nslot _ (.ext b hb)) (O.ext b hb)
          · exact hm b (.nslot _ (.vs b hb)) (O.vs b hb))
        ⟨rfl, fun p hp => by
          by_cases ep : specPtr p = specPtr t
          · exact absurd (by rw [ep]; exact hk) (J.vs.not_tcb (Or.inl ⟨p, hp, rfl⟩))
          · simp [σ1, setObjA, Function.update_of_ne ep]⟩
        (PtClosedA.of_cap fun y hy => Or.inl (hcap y (Or.inl hy))) }
  have hVw : ∀ w ∈ Z.V, L.mem s2 w = L.mem s w ∧ L.mem s2 (wa w 24#u64) = L.mem s (wa w 24#u64) := fun w hw =>
    ⟨hm _ (.nslot _ (.vcpu _ _ hw (Or.inl rfl))) (O.vc w hw).1,
      hm _ (.nslot _ (.vcpu _ _ hw (Or.inr rfl))) (O.vc w hw).2⟩
  refine ⟨J', ⟨fun w hw => ?_, fun p y e => V.back p y (stUpd_back e (fun _ h => by cases h)), fun y hy => ?_,
    fun y hy p e => V.cap y (slotW_isSlot J.place (Or.inl hy)) p (by rw [← hcap y (Or.inl hy)]; exact e)⟩,
    ⟨fun r hr => ?_, fun p es e => X.back p es (stUpd_back e (fun _ h => by cases h)),
      fun y hy p l mp asid va e => X.cap y hy p l mp asid va (by rw [← hcap y (Or.inl hy)]; exact e)⟩,
    ⟨fun r hr => ?_, fun p l1 e => Y.back p l1 (stUpd_back e (fun _ h => by cases h)),
      fun y hy p mp asid e => Y.cap y hy p mp asid (by rw [← hcap y (Or.inl hy)]; exact e)⟩⟩
  · obtain ⟨x', e, h2⟩ := V.obj w hw
    rw [(hVw w hw).1, (hVw w hw).2]
    exact ⟨x', stUpd_keep hk e (fun _ h => by cases h), h2⟩
  · obtain ⟨x', e, h1, h2⟩ := V.tcb y hy
    obtain ⟨x'', e', -, -, -, f5, f6, -⟩ := hTk y hy x' e
    rw [(hTW y hy).2.2.1, (hTW y hy).2.2.2.1]
    exact ⟨x'', e', by rw [f5]; exact h1, by rw [f6]; exact h2⟩
  · obtain ⟨es, e⟩ := X.obj r hr
    exact ⟨es, stUpd_keep hk e (fun _ h => by cases h)⟩
  · obtain ⟨l1, e⟩ := Y.obj r hr
    exact ⟨l1, stUpd_keep hk e (fun _ h => by cases h)⟩

end rel

/-! ## `SInvXA` across the restart -/

/-- `SpecIrqA` across a TCB replaced by a TCB with the same caps. -/
theorem SpecIrqA.updTcbA {σ : State Unit} {t : ObjRef} {x x' : Tcb} (h : SpecIrqA σ)
    (hk : σ.kheap t = some (.tcb x)) (hc : tcbCnodeMap x' = tcbCnodeMap x) :
    SpecIrqA (setObjA σ t (.tcb x')) := by
  have hct : ∀ n p, capTableAt n p (setObjA σ t (.tcb x')) ↔ capTableAt n p σ := fun n p => by
    unfold capTableAt
    by_cases e : p = t
    · subst e; simp [setObjA, hk]
    · simp [setObjA, Function.update_of_ne e]
  obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := h
  refine ⟨⟨⟨hinj, fun irq hi => (hct _ _).2 (hcn irq hi)⟩, fun irq hi n hn => hdom irq hi n ((hct _ _).1 hn)⟩,
    fun irq hi o b c e hc' => ?_, fun p o b c e hc' => ?_⟩
  · by_cases ep : σ.interruptIrqNode irq = t
    · obtain ⟨cs, hcs, -⟩ := hcn irq hi
      rw [ep, hk] at hcs; cases hcs
    · exact hsl irq hi o b c (by simpa [setObjA, Function.update_of_ne ep] using e) hc'
  · by_cases ep : p = t
    · subst ep
      simp [setObjA] at e; subst e
      exact href p (.tcb x) b c hk (by simpa [capOf, hc] using hc')
    · exact href p o b c (by simpa [setObjA, Function.update_of_ne ep] using e) hc'

/-- **`SInvXA` across the restart's spec update** (module docstring): the thread is not the idle thread, the new state
is runnable and not `IdleThreadState`. -/
theorem SInvXA.restartA {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hti : t ≠ σ.idleThread) {ts : ThreadState} (hr : runnable ts = true)
    (hni : ts ≠ .idleThreadState) (hfn : x.tcbFault = none) : SInvXA (stUpdA σ t x ts) m n := by
  have hkt : (stUpdA σ t x ts).kheap t = some (.tcb { x with tcbState := ts }) := by simp [setObjA]
  have hkn : ∀ p, p ≠ t → (stUpdA σ t x ts).kheap p = σ.kheap p := fun p hp => by
    simp [setObjA, Function.update_of_ne hp]
  have tcbK : ∀ p y, σ.kheap p = some (.tcb y) → ∃ y', (stUpdA σ t x ts).kheap p = some (.tcb y') ∧
      y'.tcbSchedContext = y.tcbSchedContext ∧ (p ≠ t → y' = y) ∧ (p = t → y'.tcbState = ts) := fun p y e => by
    by_cases ep : p = t
    · subst ep; rw [hk] at e; cases e; exact ⟨_, hkt, rfl, fun h => absurd rfl h, fun _ => rfl⟩
    · exact ⟨y, by rw [hkn p ep]; exact e, rfl, fun _ => rfl, fun h => absurd h ep⟩
  have scK : ∀ p y k, (stUpdA σ t x ts).kheap p = some (.schedContext y k) ↔ σ.kheap p = some (.schedContext y k) :=
    fun p y k => ⟨fun e => stUpd_back e (fun _ h => by cases h), fun e => stUpd_keep hk e (fun _ h => by cases h)⟩
  have CF := CurFactsA.back (σ := σ) (σ' := stUpdA σ t x ts) ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun _ hq => hq) rfl rfl rfl
    (fun p x' e => by
      by_cases ep : p = t
      · subst ep; rw [hkt] at e; cases e; exact ⟨x, hk, rfl⟩
      · rw [hkn p ep] at e; exact ⟨x', e, rfl⟩)
    (fun p y e hm => by
      obtain ⟨y', e', -, f, g⟩ := tcbK p y e
      refine ⟨y', e', fun hy => ?_⟩
      by_cases ep : p = t
      · rw [g ep]; exact hr
      · rw [f ep]; exact hy)
    (fun y k e => ⟨y, (scK _ y k).1 (by exact e), fun a => ⟨a, id⟩⟩)
  refine
    { mc := h.mc
      view := h.view
      curTcb := ?_
      idleTcb := ?_
      onlyIdle := fun p y e e2 => ?_
      idleSc := ?_
      curSc := by obtain ⟨y, k, e⟩ := h.curSc; exact ⟨y, k, (scK _ y k).2 e⟩
      ctQ := h.ctQ
      idleQ := h.idleQ
      rq := fun d p y hy => ?_
      rls := fun y hy => ?_
      rpos := fun p y k e a => h.rpos p y k ((scK p y k).1 e) a
      zc := CF.1
      rlsRun := CF.2.1
      curScReady := CF.2.2
      faultSt := fun p y e f => by
        by_cases ep : p = t
        · subst ep; rw [hkt] at e; cases e; exact absurd hfn f
        · rw [hkn p ep] at e; exact h.faultSt p y e f
      irqN := h.irqN.updTcbA hk rfl }
  · obtain ⟨y, e⟩ := h.curTcb
    obtain ⟨y', e', -⟩ := tcbK _ y e
    exact ⟨y', e'⟩
  · obtain ⟨y, e, e2⟩ := h.idleTcb
    obtain ⟨y', e', -, f, -⟩ := tcbK _ y e
    exact ⟨y', e', by rw [f hti.symm]; exact e2⟩
  · by_cases ep : p = t
    · subst ep; rw [hkt] at e; cases e; exact absurd e2 hni
    · rw [hkn p ep] at e; exact h.onlyIdle p y e e2
  · obtain ⟨y, z, k, e1, e2, e3, e4⟩ := h.idleSc
    obtain ⟨y', e1', f1, -⟩ := tcbK _ y e1
    exact ⟨y', z, k, e1', by rw [f1]; exact e2, (scK _ z k).2 e3, e4⟩
  · obtain ⟨z, e, e2⟩ := h.rq d p y hy
    obtain ⟨y', e', -, f, g⟩ := tcbK y z e
    by_cases ep : y = t
    · exact ⟨y', e', by rw [g ep]; exact hr⟩
    · exact ⟨y', e', by rw [f ep]; exact e2⟩
  · obtain ⟨z, e⟩ := h.rls y hy
    obtain ⟨y', e', -⟩ := tcbK y z e
    exact ⟨y', e'⟩

/-! ## The whole restart -/

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- (record edit #8b-D (b)) A TCB whose state word is runnable has no fault (`SInvXA.faultSt`). -/
theorem faultNone_of_runA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (hI : SInvXA σ m n)
    {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} {v : Nat} (hk : σ.kheap p = some (.tcb x))
    (hst : v = tsCodeA x.tcbState) (hv : v = 1 ∨ v = 2 ∨ v = 8) : x.tcbFault = Option.none := by
  refine FaultStOkA.none hI.faultSt hk fun hF => ?_
  subst hst
  rcases hF with ⟨_, _, e⟩ | ⟨_, e⟩ | e <;> rw [e] at hv <;> simp only [tsCodeA] at hv <;> omega

/-- **The caller's restart keeps `JEntA`, over the two write facts** (`restartA`'s body): FL4's restart is the
`STATE` write and the spec's has the single outcome `stUpdA`, however they are known. -/
theorem JEntA.restartCoreA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (heq : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART))
    (hsetx : ∀ x, σ.kheap (specPtr (L.curW s)) = some (.tcb x) →
      setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ =
        ({((), stUpdA σ (specPtr (L.curW s)) x .restart)}, False)) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread x .restart) m ∧
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y) ∧
      (∀ n, SInvXA σ m n → SInvXA (stUpdA σ σ.curThread x .restart) m n) := by
  have q := E.sq
  obtain ⟨-, hB, hX, hSg, hS⟩ := E.sys.ent.bxi
  set t := L.curW s with ht_def
  have hct : t ∈ H.tcbs := q.curT
  have hta : TcbAddr t := q.tcbs t hct
  have htZ : t ∈ Z.T := by rw [← E.tcbs]; exact hct
  have hcT : σ.curThread = (specPtr t) := E.j.1.sch.curThread
  obtain ⟨x, hk, hst, hscx⟩ := E.j.1.sch.tcb t htZ
  have O := E.stOffA hvc
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have hset := hsetx x hk
  -- FL4 invariants
  have hnb := runnable_ok hrun
  have hall := sts_all (Sg := H.frame) s t sched.TS_RESTART Z.Q Z.R q hB hX hS hSg hct not_blocked_restart
    restart_ne (Or.inr hnb.1) (hX.noref hta hnb.2 (fun e => hnb.1 (Or.inr (Or.inl e))))
    ⟨fun _ _ _ _ _ => runnable_restart, fun _ _ _ => runnable_restart, fun _ => runnable_restart⟩
  rw [heq, WP.spec_ok] at hall
  obtain ⟨q2, hB2, hX2, hS2, hSg2, -, -⟩ := hall
  have q2' := q2.congrX empty_congr
  have hdf := sched.set_thread_state.dfR s t (BXI.blk E.sys.ent.bxi) hct hrun
  rw [heq, WP.spec_ok] at hdf
  obtain ⟨-, f1, l1⟩ := hdf
  have d : DF st H Z.Cs t ∅ s (L.wr s (stA t) sched.TS_RESTART) := DF.ofKL f1 l1 (tc_le _ _)
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  obtain ⟨B2, Y2⟩ := SysL.df P E.sys.ent.bxi hrun hKo E.sys.sysl Y d
  have kb : L.ksb (L.wr s (stA t) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hal := FootA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl
  have hJ := JAtZAX.of_stA E.j O htZ hk (ts := .restart) (v := sched.TS_RESTART) (by simp [sched.TS_RESTART, tsCodeA])
    hal sA
  have hcap : ∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA t) sched.TS_RESTART)) y = capAtA (L.mem s) y := by
    intro y hy
    have e0 : wa y 0#u64 = y := by
      apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    have n0 : stA t ≠ y := fun e => O.slot y hy 0#u64 (by simp) (by rw [e0]; exact e.symm)
    have n8 : stA t ≠ wa y 8#u64 := fun e => O.slot y hy 8#u64 (by simp) e.symm
    unfold capAtA
    rw [mem_wr_ne' sA (hal _ (.slot _ _ hy (Or.inl rfl))) n0,
      mem_wr_ne' sA (hal _ (.slot _ _ hy (Or.inr (Or.inl rfl)))) n8]
  have hOS := DF.osk P E.sys.ent.bxi hKo d
  have hTable (i : U64) :
      L.mem (L.wr s (stA t) sched.TS_RESTART) (wa (L.ksb s) (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
    have h := hvs _ (.inr (asW_at _ i))
    exact mem_wr_ne' sA h.1 (Ne.symm h.2)
  rw [hcT]
  refine ⟨x, hk, heq, hset, ?_, Y2, hOS, hcap, fun k hI => ?_⟩
  · refine ⟨⟨⟨E.sys.ent.heap, ⟨⟨Z.Q, Z.R, q2'⟩, hB2, hX2, hSg2, hS2⟩, E.sys.ent.os,
      E.sys.ent.user.ksb kb, ?_, by rw [kb]; exact E.sys.ent.ksw⟩, B2⟩, hJ, E.tcbs, E.scs, q2', ?_,
      E.pp, E.s1, (by rw [kb]; exact E.ko), E.ptH, E.tabInj, poolOff_keepTableA (Z := Z) E.poolOff kb hTable,
      E.objAlloc.keep hOS, E.idleAnchor.keep hOS, by rw [kb]; exact E.vsVc⟩
    · have k : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b →
          L.mem (L.wr s (stA t) sched.TS_RESTART) b = L.mem s b := fun b hb => by
        have h := hvs b hb
        exact mem_wr_ne' sA h.1 (fun e => h.2 e.symm)
      exact (utVsPt_keepA E.sys.ent.vs kb k).1
    · rw [kb]; exact E.ap
  · refine hI.restartA hk ?_ rfl (by intro h; cases h) (faultNone_of_runA hI hk hst (by
      rcases hrun with e | e | e <;> rw [e]
      · exact Or.inl Fl4ProofsA64.P0.Consts.sched.TS_RUNNING.val_eq
      · exact Or.inr (Or.inl Fl4ProofsA64.P0.Consts.sched.TS_RESTART.val_eq)
      · exact Or.inr (Or.inr Fl4ProofsA64.P0.Consts.sched.TS_RUNNING_VM.val_eq)))
    intro e
    obtain ⟨y, ey, ey2⟩ := hI.idleTcb
    rw [← e, hk] at ey
    cases ey
    rw [ey2] at hst
    rcases hrun with e1 | e1 | e1 <;> rw [e1] at hst <;>
      simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, tsCodeA] at hst

/-- **The caller's restart keeps `JEntA`** (module docstring; x86 `restart_rel`): FL4's restart is the caller's
`STATE` write, the spec's `set_thread_state Restart` has the single outcome `stUpdA`, and `JEntA` holds between them,
with `SymL`, every `OS` slot and every slot of the relation kept, and `SInvXA` carried. -/
theorem JEntA.restartA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread x .restart) m ∧
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y) ∧
      (∀ n, SInvXA σ m n → SInvXA (stUpdA σ σ.curThread x .restart) m n) := by
  have q := E.sq
  obtain ⟨-, hB, hX, hSg, hS⟩ := E.sys.ent.bxi
  set t := L.curW s with ht_def
  have hct : t ∈ H.tcbs := q.curT
  have hta : TcbAddr t := q.tcbs t hct
  have htZ : t ∈ Z.T := by rw [← E.tcbs]; exact hct
  have O := E.stOffA hvc
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  -- the SC
  set w := L.mem s (scA t)
  have hw0 : w ≠ 0#u64 := hcur.2.1
  have hwC : w ∈ Z.C := E.j.1.rest.scMem t htZ hw0
  have hwH : w ∈ H.scs := by rw [E.scs]; exact hwC
  have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 hcur.2.2
  have hmΩ : maxA w ∈ H.omega := hS.sub _ (hS.all _ hwH).2.1
  have hma : Aligned (maxA w) := (q.omega _ hmΩ).1
  have hmx : stA t ≠ maxA w := fun e => O.om _ (Or.inr (Or.inr (Or.inr ⟨w, hwC, Or.inr (maxA_eqA w)⟩))) e.symm
  have heq := restart_wrA (L := L) hta hw0 hrm hcur.1 hma hmx
  -- the spec
  obtain ⟨x, hk, -, hscx⟩ := E.j.1.sch.tcb t htZ
  have hq : (specPtr t) ∉ σ.releaseQueue := by
    rw [E.j.1.rest.rel]
    intro hm
    obtain ⟨r, hr, er⟩ := List.mem_map.1 hm
    have e : r = t := specPtr_inj er
    subst e
    have hcpu : L.cpu s ∈ Z.Cs := q.cur
    have haf := q.inR _ hcpu _ hr
    exact ((q.released _ hct).2 (by rw [haf]; exact hr)) hcur.1
  obtain ⟨y, n, ey, eyr⟩ := E.j.1.rest.refillMax w hwC
  have hsch : schedulable (specPtr t) (stUpdA σ (specPtr t) x .restart) = true := by
    refine schedulable_ofA (x := { x with tcbState := .restart }) (by simp [setObjA]) rfl
      (sc := scRenA m w)
      (by show x.tcbSchedContext = _; rw [hscx]; unfold optScA; simp [show L.mem s (scA t) = w from rfl, hw0])
      (stUpd_keep hk ey (fun _ h => by cases h)) ?_ hq
    rw [eyr]
    have e2 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e2] at hrm
    exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
  refine JEntA.restartCoreA E P Y hrun hvs hvc heq (fun x' hk' => ?_)
  rw [hk] at hk'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hk')
  exact setThreadState_eqA σ (specPtr t) x hk .restart (fun _ _ => hsch)

end top

end

end Fl4ProofsA64.P3
