/-
P3 (AArch64, delete hooks W3, contract §53): **the two unlinks of the Notification finaliser at the record**.

* `JStage3TA.ntfnScUnlinkA`: `maybe_unbind_ntfn` refines `schedContextMaybeUnbindNtfn`, keeping `SchedSRA`,
  `NtfnStateRel` and `EpStateRel`, with its two-word write set and the spec keeps.
* `NtfnStateRel.relinkA`: `NtfnStateRel` across a change of one notification's bound / SC links.
* `cancelAllSignals_presA`: the spec loop is a scheduler step (`SchedFrameA`).

No premise.
-/
import Fl4ProofsA64.P3.IrqInvokeUnbindA
import Fl4ProofsA64.P3.DelNtfnEntA
import Fl4ProofsA64.P3.DelNtfnUnbindA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.ScUnbInvokeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- The notification object relation reads the head, tail/state and badge words and its members. -/
theorem NtfnObjRel.frame3A {m m' : U64 → U64} {T : Set U64} {n : U64} {o : Ntfn} (h : Notif.NtfnObjRel m T n o)
    (hh : m' (epHeadA n) = m (epHeadA n)) (ht : m' (epTSA n) = m (epTSA n))
    (hb : m' (Notif.nBadgeA n) = m (Notif.nBadgeA n))
    (hy : ∀ y ∈ T, specPtr y ∈ o.ntfnQueue → Notif.MemberEq m m' y) : Notif.NtfnObjRel m' T n o := by
  have eq : Notif.qOf m' n = Notif.qOf m n := by simp only [Notif.qOf, hh, ht]
  have es : Notif.stOf m' n = Notif.stOf m n := by simp only [Notif.stOf, ht]
  cases o with
  | idleNtfn =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨es ▸ h1, eq ▸ Notif.queueRel_congr_links h2 (by simp)⟩
  | activeNtfn b =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨es ▸ h1, eq ▸ Notif.queueRel_congr_links h2 (by simp), hb ▸ h3⟩
  | waitingNtfn q =>
    obtain ⟨h1, xs, hne, rfl, h2, h3⟩ := h
    have hy' : ∀ y ∈ xs, Notif.MemberEq m m' y := fun y hyx =>
      hy y (h2.mem y hyx) (by simp only [Ntfn.ntfnQueue]; exact List.mem_map_of_mem hyx)
    refine ⟨es ▸ h1, xs, hne, rfl, eq ▸ Notif.queueRel_congr_links h2 (fun y hyx => (hy' y hyx).2.2),
      fun y hyx => ?_⟩
    obtain ⟨e1, e2⟩ := h3 y hyx
    exact ⟨(hy' y hyx).1 ▸ e1, (hy' y hyx).2.1 ▸ e2⟩

/-- **`NtfnStateRel` across a change of one notification's bound-TCB / SC links**: the words other than that
notification's two link words agree. -/
theorem NtfnStateRel.relinkA {Zx : Type} {N T : Set U64} {m m' : U64 → U64} {σ : State Zx}
    (hR : Notif.NtfnStateRel N T m σ) (hP : Notif.NPlaced T N) {n : U64} (hn : n ∈ N) {x x' : Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (ho : x'.ntfnObj = x.ntfnObj)
    (hm : ∀ a, Aligned a → Notif.NFoot N T a → a ≠ Notif.nBoundA n → a ≠ Notif.nScA n → m' a = m a)
    (hb : x'.ntfnBoundTcb = Notif.optRef (m' (Notif.nBoundA n)))
    (hbm : m' (Notif.nBoundA n) ≠ 0#u64 → m' (Notif.nBoundA n) ∈ T)
    (hs : x'.ntfnSc = Notif.optRef (m' (Notif.nScA n))) :
    Notif.NtfnStateRel N T m' { σ with kheap := Function.update σ.kheap (specPtr n) (some (.notification x')) } := by
  have hna := hP.ntfn n hn
  have vB : (Notif.nBoundA n).val = n.val + 24 := by
    rw [Notif.nBoundA_eq, Notif.nfield_val hna (by simp)]; simp
  have vS : (Notif.nScA n).val = n.val + 32 := by
    rw [Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  have nw : ∀ n' ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 → (n' ≠ n ∨ (K.val ≠ 24 ∧ K.val ≠ 32)) →
      m' (wa n' K) = m (wa n' K) := by
    intro n' hn' K k1 k2 k3
    have ha' := hP.ntfn n' hn'
    have w := Notif.nword hP hn' k1 k2
    have v : (wa n' K).val = n'.val + K.val := Notif.nfield_val ha' (by omega)
    have al := hna.align
    have al' := ha'.align
    have ne : ∀ k : Nat, k = 24 ∨ k = 32 → n'.val + K.val ≠ n.val + k := by
      intro k hk e
      rcases k3 with h | ⟨h1, h2⟩
      · exact h (UScalar.eq_of_val_eq (by omega))
      · omega
    refine hm _ w.1 w.2 (fun e => ?_) (fun e => ?_)
    · have := congrArg (fun w : U64 => w.val) e
      simp only [v, vB] at this
      exact ne 24 (Or.inl rfl) this
    · have := congrArg (fun w : U64 => w.val) e
      simp only [v, vS] at this
      exact ne 32 (Or.inr rfl) this
  have tw : ∀ t ∈ T, ∀ a : U64, t.val ≤ a.val → a.val < t.val + 4096 → Aligned a → Notif.NFoot N T a →
      m' a = m a := by
    intro t ht a h1 h2 al f
    have := hP.disj n hn t ht
    refine hm a al f (fun e => ?_) (fun e => ?_)
    · rw [e, vB] at h1 h2; omega
    · rw [e, vS] at h1 h2; omega
  have tf : ∀ t ∈ T, Notif.TFieldsEq m m' t := by
    intro t ht
    have hta := hP.tcb t ht
    have go : ∀ a : U64, Aligned a ∧ Notif.NFoot N T a → t.val ≤ a.val → a.val < t.val + 4096 → m' a = m a :=
      fun a h h1 h2 => tw t ht a h1 h2 h.1 h.2
    have v : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => Notif.tfield_val hta hK
    refine ⟨go _ (Notif.foot_st hP ht) ?_ ?_, go _ (Notif.foot_blk hP ht) ?_ ?_,
      go _ (Notif.foot_breg hP ht) ?_ ?_, go _ (Notif.foot_prio hP ht) ?_ ?_⟩ <;>
    first
    | (rw [stA_eq, v _ (by simp)]; simp)
    | (rw [Notif.tBlockA_eq, v _ (by simp)]; simp)
    | (rw [Notif.badgeRegA_eq, v _ (by simp)]; simp)
    | (rw [Notif.prioA_eq', v _ (by simp)]; simp)
  have tl : ∀ t ∈ T, Notif.TLinksEq m m' t := by
    intro t ht
    have hta := hP.tcb t ht
    have go : ∀ a : U64, Aligned a ∧ Notif.NFoot N T a → t.val ≤ a.val → a.val < t.val + 4096 → m' a = m a :=
      fun a h h1 h2 => tw t ht a h1 h2 h.1 h.2
    have v : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => Notif.tfield_val hta hK
    refine ⟨go _ (Notif.foot_prev hP ht) ?_ ?_, go _ (Notif.foot_next hP ht) ?_ ?_⟩ <;>
    first
    | (rw [Notif.prevEp_eq, v _ (by simp)]; simp)
    | (rw [Notif.nextEp_eq, v _ (by simp)]; simp)
  refine hR.upd_ntfn hn x' (fun n' hn' ne => ?_) tf (fun t ht _ => tl t ht) ?_
  · exact ⟨by rw [Notif.epHeadA_eq]; exact nw n' hn' _ (by simp) (by simp) (Or.inl ne),
      by rw [Notif.epTSA_eq]; exact nw n' hn' _ (by simp) (by simp) (Or.inl ne),
      by rw [Notif.nBadgeA_eq]; exact nw n' hn' _ (by simp) (by simp) (Or.inl ne),
      by rw [Notif.nBoundA_eq]; exact nw n' hn' _ (by simp) (by simp) (Or.inl ne),
      by rw [Notif.nScA_eq]; exact nw n' hn' _ (by simp) (by simp) (Or.inl ne)⟩
  · obtain ⟨y, hky, hy⟩ := hR.ntfn n hn
    rw [hk] at hky
    cases hky
    refine ⟨?_, hb, hbm, hs⟩
    rw [ho]
    refine NtfnObjRel.frame3A hy.obj ?_ ?_ ?_ (fun t ht _ => ⟨(tf t ht).st, (tf t ht).blk, tl t ht⟩)
    · rw [Notif.epHeadA_eq]; exact nw n hn _ (by simp) (by simp) (Or.inr (by simp))
    · rw [Notif.epTSA_eq]; exact nw n hn _ (by simp) (by simp) (Or.inr (by simp))
    · rw [Notif.nBadgeA_eq]; exact nw n hn _ (by simp) (by simp) (Or.inr (by simp))

/-- Replacing an object that is no endpoint, reply or TCB keeps the endpoint relation's spec view. -/
theorem endpKView_updA {σ : State Unit} {q : ObjRef} {o o' : KernelObject} (hq : σ.kheap q = some o)
    (h1 : ∀ x, o ≠ .endpoint x) (h2 : ∀ x, o ≠ .reply x) (h3 : ∀ x, o ≠ .tcb x) :
    Endp.KView σ (updKSc σ q o') := by
  have keep : ∀ p k, σ.kheap p = some k → k ≠ o → (updKSc σ q o').kheap p = some k := fun p k hp ne => by
    have : p ≠ q := fun e => ne (Option.some.inj (hp.symm.trans (e ▸ hq)))
    rw [updKSc_kheap, Function.update_of_ne this]; exact hp
  exact ⟨fun p x h => keep p _ h (fun e => h1 x e.symm), fun p x h => ⟨x, keep p _ h (fun e => h2 x e.symm), rfl⟩,
    fun p x h => ⟨x, keep p _ h (fun e => h3 x e.symm), rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Replacing an object that is no notification or TCB keeps the notification relation's spec view. -/
theorem ntfnKView_updA {σ : State Unit} {q : ObjRef} {o o' : KernelObject} (hq : σ.kheap q = some o)
    (h1 : ∀ x, o ≠ .notification x) (h3 : ∀ x, o ≠ .tcb x) :
    Notif.KView σ (updKSc σ q o') := by
  have keep : ∀ p k, σ.kheap p = some k → k ≠ o → (updKSc σ q o').kheap p = some k := fun p k hp ne => by
    have : p ≠ q := fun e => ne (Option.some.inj (hp.symm.trans (e ▸ hq)))
    rw [updKSc_kheap, Function.update_of_ne this]; exact hp
  exact ⟨fun p x h => keep p _ h (fun e => h1 x e.symm),
    fun p x h => ⟨x, keep p _ h (fun e => h3 x e.symm), rfl, rfl, rfl⟩⟩

instance (t n : ObjRef) : SPresInst (removeAndRestartNtfnQueuedThread (Z := Unit) t n) :=
  ⟨by unfold removeAndRestartNtfnQueuedThread; spres⟩

private theorem mapMx_presA {α β : Type} (f : α → SMonad Unit β) (hf : ∀ x, SPresA (f x)) :
    ∀ l : List α, SPresA (NonDet.mapMx f l)
  | [] => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x) fun _ => mapMx_presA f hf l

/-- **The spec's waiter loop is a scheduler step.** -/
theorem cancelAllSignals_presA (p : ObjRef) : SPresA (cancelAllSignals (Z := Unit) p) := by
  unfold cancelAllSignals
  refine PresR.bind SPresInst.pres fun ntfn => ?_
  split
  · refine PresR.bind (mapMx_presA _ (fun t => SPresInst.pres) _) fun _ => SPresInst.pres
  · exact PresR.pure _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A notification object's word is read by no scheduler relation. -/
theorem JStage3TA.ntfnWord_offReadA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p b : U64} (hp : p ∈ N) (b1 : p.val ≤ b.val) (b2 : b.val < p.val + 40) : ¬ SReadA st Z m s σ b := by
  have hw : IpcObjWA N E Rp b := Or.inl ⟨p, hp, b1, by omega⟩
  have hks := J.ipc_ksA hw
  have hth := J.ipcPlace.notification p hp
  have ksoff : ∀ o : U64, o.val < ksSizeA → b ≠ wa (L.ksb s) o := by
    intro o ho e
    have hfit := J.sr.ksFit
    have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rw [e, hv] at hks
    omega
  rintro (⟨c, hc, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h)
  · have := J.sr.node_in hc ho
    rw [← e] at this
    omega
  · exact ksoff 8#u64 (by decide) e
  · exact ksoff 16#u64 (by decide) e
  · have htH : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      exact this
    have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hfit := (J.sr.core.tcbs t ht).fits
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp)
      ⟨by rw [e, hv]; omega, by rw [e, hv]; simp only [HKind.bits]; omega⟩ hw
  · have := J.sr.scp.th_out h hth
    simp only [ObjKindA.size] at this
    omega

/-- A notification's `SC` word is read by no scheduler relation. -/
theorem JStage3TA.nScSc_offReadA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ N) : ¬ SReadA st Z m s σ (nScSc p) := by
  have hna := J.iplaced.n.ntfn p hp
  have v : (nScSc p).val = p.val + 32 := by
    have e : nScSc p = Notif.nScA p := rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  exact J.ntfnWord_offReadA hp (by omega) (by omega)

/-- A TCB word the scheduler relation does not read. -/
theorem JStage3TA.tcbWord_offReadA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h7 : K.val ≠ 3520 ∧ K.val ≠ 3448 ∧ K.val ≠ 3432 ∧ K.val ≠ 3464 ∧ K.val ≠ 3592 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488) :
    ¬ SReadA st Z m s σ (wa t K) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hth := (J.sr.thT t).2 ht
  have hks := J.sr.tcb_ks ht
  have hsz : ObjKindA.size .tcb = 4096 := rfl
  have ksoff : ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o := by
    intro o ho e
    have hfit := J.sr.ksFit
    have hw : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have := congrArg (fun w : U64 => w.val) e
    simp only [hv, hw] at this
    unfold ksSizeA at hks ho
    omega
  rintro (⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, K', hK', e⟩ | h)
  · have hn := J.sr.node_in hc ho
    rw [← e, hv] at hn
    unfold ksSizeA at hks hn
    omega
  · exact ksoff 8#u64 (by decide) e
  · exact ksoff 16#u64 (by decide) e
  · have k4 : K'.val < 4096 := by rcases hK' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ne : K.val ≠ K'.val := by
      rcases hK' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using h7.1
      · simpa using h7.2.1
      · simpa using h7.2.2.1
      · simpa using h7.2.2.2.1
      · simpa using h7.2.2.2.2.1
      · simpa using h7.2.2.2.2.2.1
      · simpa using h7.2.2.2.2.2.2
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) e
    simp only [hv, hv'] at h'
    by_cases eu : u = t
    · subst eu; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth eu
      omega
  · have := J.sr.scp.th_out h hth
    omega

/-- With both links in place, `maybe_unbind_ntfn`'s spec is the SC's unbind. -/
theorem schedContextMaybeUnbindNtfn_liveA {σ : State Unit} {p q : ObjRef} {x : Notification}
    {y : SchedContext} {k : Nat} (hn : σ.kheap p = some (.notification x))
    (hs : σ.kheap q = some (.schedContext y k)) (hns : x.ntfnSc = some q) (hsn : y.scNtfn = some p) :
    schedContextMaybeUnbindNtfn (Z := Unit) p σ = schedContextUnbindNtfn (Z := Unit) q σ := by
  unfold schedContextMaybeUnbindNtfn schedContextUnbindNtfn
  rw [nd_bind_oneSc (getNtfnSc_eqSc hn), nd_bind_oneSc (getScNtfn_eqA hs), hns, hsn]
  rfl

/-- The write set of the SC unlink: the notification's `SC` word and that SC's `NTFN` word. -/
def ScUnlW (st : machine.Store S) [L : LawfulStore st] (s : S) (p b : U64) : Prop :=
  b = nScSc p ∨ (L.mem s (nScSc p) ≠ 0#u64 ∧ b = scWA (L.mem s (nScSc p)) 40#u64)

/-- **The SC unlink at the record** (module docstring). -/
theorem JStage3TA.ntfnScUnlinkA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ N) (hH : H p = some .ntfn) (hp0 : p ≠ 0#u64)
    (hc : m.curCore < fl4A64Platform.numNodes) :
    schedcontext.maybe_unbind_ntfn st s p ⦃ s' => ∃ σ',
      schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧
      Notif.NtfnStateRel N Z.T (L.mem s') σ' ∧ EpStateRel Z.T E Rp Bf (L.mem s') σ' ∧
      WritesIn st s s' (ScUnlW st s p) ∧
      (∀ b, ScUnlW st s p b → b = nScSc p ∨ MWrA (st := st) Z m σ s b) ∧
      SchedFrameA σ σ' ∧ NtfnSpecKeepA σ σ' ∧ NtfnTcbKeepA σ σ' ∧
      (∀ x, σ.kheap (specPtr p) = some (.notification x) → ∃ x', σ'.kheap (specPtr p) = some (.notification x') ∧
        x'.ntfnObj = x.ntfnObj ∧ x'.ntfnBoundTcb = x.ntfnBoundTcb) ⦄ := by
  have hna := J.iplaced.n.ntfn p hp
  have eS : nScSc p = Notif.nScA p := rfl
  have al : Aligned (nScSc p) := by
    rw [eS, Notif.nScA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp)
  obtain ⟨xn, hkn, hrel⟩ := J.ntfn.ntfn p hp
  have hN : NtfnScEqA m p (L.mem s) σ := notifScWord hp J.ntfn J.sr.inv hc
  have hnH : p ∈ H.ntfns := hH
  have nsc := J.blkA.2.2.1.2.2.nsc p hnH
  have hsc : ∀ sc, L.mem s (nScSc p) = sc → sc ≠ 0#u64 → sc ∈ Z.C ∧ L.mem s (scWA sc 40#u64) = p := by
    intro sc e h0
    have e' : L.mem s (ntfnScA p) = sc := e
    have := nsc (by rw [e']; exact h0)
    rw [e', J.scs] at this
    have e40 : scNtfnA sc = scWA sc 40#u64 := by unfold scNtfnA scWA layout.sc.NTFN; rfl
    exact ⟨this.1, e40 ▸ this.2⟩
  have sr := irqUnbindNotificationScA J.sr p hp0 hN al (J.nScSc_offReadA hp) hsc
  by_cases h0 : L.mem s (nScSc p) = 0#u64
  · have ev : schedcontext.maybe_unbind_ntfn st s p ⦃ s' => s' = s ⦄ := by
      unfold schedcontext.maybe_unbind_ntfn
      have hword : obj.Ntfn.sc st p s = ok (L.mem s (nScSc p)) := eq_of_spec_fd (Notif.obj.Ntfn.sc.spec s p)
      rw [hword, bind_ok, eq_of_spec_fd (P1.obj.Sc.is_null.spec _), bind_ok, decide_eq_true h0, if_pos rfl,
        WP.spec_ok]
    have hn : xn.ntfnSc = none := by
      obtain ⟨z, hz, hzs⟩ := hN
      rw [hkn] at hz; cases hz
      rw [hzs]; change optScA m (L.mem s (nScSc p)) = none
      rw [optScA, if_pos h0]
    have sp : schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ = ({((), σ)}, False) := by
      unfold schedContextMaybeUnbindNtfn
      rw [nd_bind_oneSc (getNtfnSc_eqSc hkn), hn]
      rfl
    refine WP.spec_mono ev ?_
    rintro s' rfl
    refine ⟨σ, sp, J.sr, J.ntfn, J.ep, WritesIn.refl _ _, fun b hb => ?_, ⟨SpecSchedA.refl σ, SSzA.refl σ, rfl⟩,
      NtfnSpecKeepA.refl σ, NtfnTcbKeepA.refl σ, fun x hx => ⟨x, hx, rfl, rfl⟩⟩
    rcases hb with e | ⟨e, -⟩
    · exact Or.inl e
    · exact absurd h0 e
  · obtain ⟨hcC, hback⟩ := hsc _ rfl h0
    obtain ⟨xs, ns, hks, hxs⟩ := J.sr.scr.sc _ hcC
    have hxs' : xs.scNtfn = some (specPtr p) := by rw [hxs.ntfn, hback, optRefS_ne hp0]
    have hxn : xn.ntfnSc = some (scNameA m (L.mem s (nScSc p))) := by
      obtain ⟨z, hz, hzs⟩ := hN
      rw [hkn] at hz; cases hz
      rw [hzs]; change optScA m (L.mem s (nScSc p)) = _
      rw [optScA, if_neg h0]
      rfl
    have sp : schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ =
        ({((), scNtfnLinkStA σ (scNameA m (L.mem s (nScSc p))) (specPtr p) xs ns xn false)}, False) := by
      rw [schedContextMaybeUnbindNtfn_liveA hkn hks hxn hxs']
      exact schedContextUnbindNtfn_someA hks hkn hxs'
    have ev : schedcontext.maybe_unbind_ntfn st s p ⦃ s' =>
        s' = L.wr (L.wr s (ntfnScA p) 0#u64) (scNtfnA (L.mem s (nScSc p))) 0#u64 ⦄ := by
      unfold schedcontext.maybe_unbind_ntfn
      have hword : obj.Ntfn.sc st p s = ok (L.mem s (nScSc p)) := eq_of_spec_fd (Notif.obj.Ntfn.sc.spec s p)
      rw [hword, bind_ok, eq_of_spec_fd (P1.obj.Sc.is_null.spec _), bind_ok, decide_eq_false h0,
        if_neg Bool.false_ne_true]
      unfold schedcontext.unbind_ntfn
      refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
      rintro _ rfl
      simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (obj.Sc.ntfn.valA s _) ?_
      rintro _ rfl
      rw [hback, show (p != 0#u64) = true from bne_iff_ne.2 hp0]
      simp only [↓reduceIte]
      refine WP.spec_bind (obj.Ntfn.set_sc.wr (st := st) s p 0#u64) ?_
      rintro _ rfl
      refine WP.spec_mono (obj.Sc.set_ntfn.wr _ _ 0#u64) ?_
      rintro _ rfl
      rfl
    refine WP.spec_mono (WP.spec_and ev sr) ?_
    rintro s' ⟨es', σ', hsp, hsr, hsq, -⟩
    have eσ : σ' = scNtfnLinkStA σ (scNameA m (L.mem s (nScSc p))) (specPtr p) xs ns xn false := by
      have := hsp.symm.trans sp
      have h1 : ((), σ') ∈ ({((), scNtfnLinkStA σ (scNameA m (L.mem s (nScSc p))) (specPtr p) xs ns xn false)} :
          Set (Unit × State Unit)) := by
        rw [← (Prod.mk.inj this).1]; exact rfl
      exact (Prod.mk.inj h1).2
    have e40 : scNtfnA (L.mem s (nScSc p)) = scWA (L.mem s (nScSc p)) 40#u64 := by
      unfold scNtfnA scWA layout.sc.NTFN; rfl
    have h40 := hxs.hdr (K := 40#u64) (by simp) (by simp)
    have obj40 : ScObjA (L.mem s (nScSc p)) ns (scWA (L.mem s (nScSc p)) 40#u64) := hxs.in_obj h40.2
    have mw40 : MWrA (st := st) Z m σ s (scWA (L.mem s (nScSc p)) 40#u64) := mwr_scObj hcC hks obj40
    have wr : WritesIn st s s' (ScUnlW st s p) := by
      subst es'
      refine ⟨by rw [L.ksb_wr, L.ksb_wr], by rw [L.cpu_wr, L.cpu_wr], fun b hb hn => ?_⟩
      have a40 : Aligned (scNtfnA (L.mem s (nScSc p))) := e40 ▸ h40.1
      have aN : Aligned (ntfnScA p) := al
      rw [L.mem_wr_ne a40 hb (fun h => hn (Or.inr ⟨h0, (e40 ▸ UScalar.eq_of_val_eq h).symm⟩)),
        L.mem_wr_ne aN hb (fun h => hn (Or.inl (UScalar.eq_of_val_eq h).symm))]
    have z40 : L.mem s' (nScSc p) = 0#u64 := by
      subst es'
      have a40 : Aligned (scNtfnA (L.mem s (nScSc p))) := e40 ▸ h40.1
      have ne : (scNtfnA (L.mem s (nScSc p))).val ≠ (nScSc p).val := by
        intro h
        have e : scWA (L.mem s (nScSc p)) 40#u64 = nScSc p := e40 ▸ UScalar.eq_of_val_eq h
        exact J.nScSc_offReadA hp (e ▸ Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hcC, xs, ns, hks, obj40⟩))))
      rw [L.mem_wr_ne a40 al ne]
      exact L.mem_wr_same al
    have hna' := J.iplaced.n
    have offN : ∀ b, Notif.NFoot N Z.T b → b ≠ scWA (L.mem s (nScSc p)) 40#u64 := by
      intro b hb e
      have f : ScFootA Z.C m σ b := e ▸ ⟨_, hcC, xs, ns, hks, obj40⟩
      rcases hb with ⟨q, hq, h1, h2⟩ | ⟨t, ht, h⟩
      · have := J.sr.scp.th_out f (J.ipcPlace.notification q hq)
        simp only [ObjKindA.size] at this
        omega
      · have hth := (J.sr.thT t).2 ht
        have := J.sr.scp.th_out f hth
        have sz : ObjKindA.size .tcb = 4096 := rfl
        have hta := hna'.tcb t ht
        have v : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => Notif.tfield_val hta hK
        have rng : t.val ≤ b.val ∧ b.val < t.val + 4096 := by
          rcases h with h | h | h | h | h | h <;> rw [h]
          · rw [stA_eq, v _ (by simp)]; simp
          · rw [Notif.tBlockA_eq, v _ (by simp)]; simp
          · rw [Notif.badgeRegA_eq, v _ (by simp)]; simp
          · rw [Notif.prioA_eq', v _ (by simp)]; simp
          · rw [Notif.nextEp_eq, v _ (by simp)]; simp
          · rw [Notif.prevEp_eq, v _ (by simp)]; simp
        omega
    have hq : specPtr p ≠ scNameA m (L.mem s (nScSc p)) := by
      intro e; rw [e, hks] at hkn; cases hkn
    let x' : Notification := { xn with ntfnSc := none }
    let σm := updKSc σ (specPtr p) (.notification x')
    have eσ2 : σ' = updKSc σm (scNameA m (L.mem s (nScSc p))) (.schedContext { xs with scNtfn := none } ns) := by
      rw [eσ]; rfl
    have ksm : σm.kheap (scNameA m (L.mem s (nScSc p))) = some (.schedContext xs ns) := by
      show (updKSc σ _ _).kheap _ = _
      rw [updKSc_kheap, Function.update_of_ne hq.symm]; exact hks
    have bnd : L.mem s' (Notif.nBoundA p) = L.mem s (Notif.nBoundA p) := by
      have f := Notif.foot_bound hna' hp
      refine wr.mem_eq f.1 fun h => ?_
      rcases h with e | ⟨-, e⟩
      · have := congrArg (fun w : U64 => w.val) e
        simp only [eS, Notif.nBoundA_eq, Notif.nScA_eq] at this
        rw [Notif.nfield_val hna (by simp), Notif.nfield_val hna (by simp)] at this
        simp at this
      · exact offN _ f.2 e
    have R1 : Notif.NtfnStateRel N Z.T (L.mem s') σm := by
      refine NtfnStateRel.relinkA J.ntfn hna' hp (x' := x') hkn rfl (fun b hb f _ ne => wr.mem_eq hb ?_)
        (by rw [bnd]; exact hrel.bound) (by rw [bnd]; exact hrel.bound_mem) ?_
      · rintro (e | ⟨-, e⟩)
        · exact ne (e.trans eS)
        · exact offN _ f e
      · rw [← eS, z40, Notif.optRef_zero]
    have R2 : Notif.NtfnStateRel N Z.T (L.mem s') σ' := by
      rw [eσ2]
      exact R1.frame hna' (fun _ _ _ => rfl) (ntfnKView_updA ksm (fun _ e => by cases e) (fun _ e => by cases e))
    have EP : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
      have k1 : Endp.KView σ σm := endpKView_updA hkn (fun _ e => by cases e) (fun _ e => by cases e)
        (fun _ e => by cases e)
      have k2 : Endp.KView σm σ' := by
        rw [eσ2]
        exact endpKView_updA ksm (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
      have k : Endp.KView σ σ' := by
        refine ⟨fun q x h => k2.1 q x (k1.1 q x h), fun q x h => ?_, fun q x h => ?_, k2.2.2.2.trans k1.2.2.2⟩
        · obtain ⟨y, hy, e⟩ := k1.2.1 q x h
          obtain ⟨z, hz, f⟩ := k2.2.1 q y hy
          exact ⟨z, hz, f.trans e⟩
        · obtain ⟨y, hy, e1, e2, e3, e4, e5⟩ := k1.2.2.1 q x h
          obtain ⟨z, hz, f1, f2, f3, f4, f5⟩ := k2.2.2.1 q y hy
          exact ⟨z, hz, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5⟩
      refine J.ep.frameX J.iplaced.e (fun b hb f => wr.mem_eq hb ?_) k
      rintro (e | ⟨-, e⟩)
      · exact nw_not_efoot J.iplaced hp (a := b)
          (by rw [e, eS, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp)
          (by rw [e, eS, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp) f.1
      · exact endpFootOffWrite J.sr.toSchedSRN J.ipcPlace f.1 (e ▸ mw40)
    have F : SchedFrameA σ σ' := by
      have f1 : SchedFrameA σ σm := SchedFrameA.upd_simple hkn (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
        (fun _ _ e => by cases e)
      have f2 : SchedFrameA σm σ' := by rw [eσ2]; exact SchedFrameA.upd_sc ksm
      exact PreO.trans f1 f2
    refine ⟨σ', hsp, hsr, R2, EP, wr, fun b hb => ?_, F, eσ ▸ NtfnSpecKeepA.scNtfnLink hks hkn false,
      eσ ▸ NtfnTcbKeepA.scNtfnLink hks hkn false, fun x hx => ?_⟩
    · rcases hb with e | ⟨-, e⟩
      · exact Or.inl e
      · exact Or.inr (e ▸ mw40)
    · rw [hkn] at hx; cases hx
      refine ⟨x', ?_, rfl, rfl⟩
      rw [eσ2, updKSc_kheap, Function.update_of_ne hq]
      show (updKSc σ _ _).kheap _ = _
      rw [updKSc_kheap, Function.update_self]

end

end

end Fl4ProofsA64.P3
