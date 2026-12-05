/-
P3 (AArch64, delete hooks W3, contract §53): **the record across the final Notification finaliser**.

* `JStage3TA.ntfnFin_recA`: `finalise_cap_object` of a final Notification cap refines the spec's chain
  (`schedContextMaybeUnbindNtfn`, `unbindMaybeNotification`, `cancelAllSignals`) and `JStage3TA` holds again at the
  new queues (`of_schedWrN`); every `OS` slot word is kept.
* `SchedQueuesInv.reQA`: the scheduler invariant at the queue lists of `SchedCoreA`.
* `DStateA.keepOSA`: the deletion's state facts across a step keeping the `OS` slot words.

Premises: `H p = some .ntfn` (the cap's typing, taken as a hypothesis here); [P] `hCs` / `hmb` / `hmax` / `htu`;
[S] `hon` (the waiters are local, as in `P3/IrqInvokeSlotsA`).
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.DelRec6A
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.DelNtfnUnlinkA
import Fl4ProofsA64.P3.DelBlkKeepA
import Fl4ProofsA64.P3.DelRvVrA
import Fl4ProofsA64.P3.DelNtfnLoopFrA
import Fl4ProofsA64.P3.DelNtfnBoundA
import Fl4ProofsA64.P3.DelNtfnEpA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.DelZeroKeepA
import Fl4ProofsA64.P3.Stage3SchedOpsTA
import Fl4ProofsA64.P3.CnodeMdbBridgeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The scheduler invariant at `SchedCoreA`'s queue lists**: the lists of the cores and priorities are the ones
memory holds. -/
theorem SchedQueuesInv.reQA {T Cs Ω : Set U64} {H : Heap} {s : S} {Q Q' : U64 → U64 → List U64}
    {R R' : U64 → List U64} (h : SchedQueuesInv st T Cs Ω H s Q' R') (c : SchedCoreA st T Cs s Q R) :
    SchedQueuesInv st T Cs Ω H s Q R := by
  have eQ : ∀ k ∈ Cs, ∀ p : U64, p.val < 256 → Q k p = Q' k p := fun k hk p hp =>
    QueueRel.unique c.tcbs ((c.ready k hk).1.rel p hp) ((h.ready k hk).1.rel p hp)
  have eR : ∀ k ∈ Cs, R k = R' k := fun k hk => QueueRel.unique c.tcbs (c.release k hk) (h.release k hk)
  exact
    { tcbs := c.tcbs, nodes := c.nodes, cur := h.cur, aff := c.aff, prio := c.prio, ready := c.ready,
      release := c.release, inQ := c.inQ, inR := c.inR, queued := c.queued, released := c.released, excl := c.excl,
      action := h.action
      runQ := fun k hk p hp t ht => h.runQ k hk p hp t (eQ k hk p hp ▸ ht)
      runR := fun k hk t ht => h.runR k hk t (eR k hk ▸ ht)
      actOK := fun ha => ⟨(h.actOK ha).1, fun k hk => eR k hk ▸ (h.actOK ha).2 k hk⟩
      eps := h.eps, curT := h.curT, idleT := h.idleT, ksOut := h.ksOut, omega := h.omega }

/-- **`DStateA` across a step keeping the `OS` slot words**, from the new record. -/
theorem DStateA.keepOSA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {J7 : JSlotA S} {s s' : S} {a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (D : DStateA st Z.th OS s σ Z.G)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m)
    (k : OSKeep st OS s s') : DStateA st Z.th OS s' σ' Z.G := by
  have caps : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => k.capA hy
  refine DStateA.ofTA J.toJEntTA (D.mdbS.keep k) (zombiesFinal_keptA D.zf fun y hy => Or.inl (caps y hy))
    (D.tree.keepO k) D.sub (fun y hy hn => (caps y hy).trans (D.nul y hy hn)) ?_
  refine
    { cov := J.finCov
      fr := D.fr.of (fun y hy f => ⟨y, hy, by rw [← caps y hy]; exact f, by rw [caps y hy], by rw [caps y hy]⟩)
        (fun y hy f => ⟨y, hy, by rw [← caps y hy]; exact f, by rw [caps y hy]⟩)
      irq := IrqRunA.ofP1 J.j5.1.2.1
      zw := DelInvA.of D (fun y hy p zt n h => ?_) }
  have hyO := D.sub y hy
  rw [caps y hyO] at h
  exact ⟨y, hyO, h⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- A TCB word at an offset the scheduler and SC code do not write is off `MWrA`. -/
theorem JStage3BA.tcbWord_offMA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h3 : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ MWrA (st := st) Z m σ s (wa t K) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hth := (J.sr.thT t).2 ht
  have hsz : ObjKindA.size .tcb = 4096 := rfl
  have other : ∀ u ∈ Z.T, ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa t K ≠ wa u K' := by
    intro u hu K' k1 k2 h
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, hv'] at h'
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth e
      omega
  rintro (h | h | ⟨u, hu, e⟩)
  · obtain ⟨c, hc, x, k, hx, ha⟩ := h
    have := (J.sr.scp.out c hc x k hx _ ha).1 t _ hth
    omega
  · have := J.sr.tcb_ks ht
    unfold SKsA at h
    unfold ksSizeA at this; omega
  · rcases e with e | e | e | e
    · rw [scA_eq] at e; exact other u hu _ (by simp) (by simpa using h3.1) e
    · exact other u hu 3480#u64 (by simp) (by simpa using h3.2.1) e
    · exact other u hu 3488#u64 (by simp) (by simpa using h3.2.2.1) e
    · rw [inqA_eq] at e; exact other u hu _ (by simp) (by simpa using h3.2.2.2) e

/-- `JStage3BA.tcbWord_offMA` at `JStage3TA`. -/
theorem JStage3TA.tcbWord_offMA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h3 : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ MWrA (st := st) Z m σ s (wa t K) :=
  J.toBA.tcbWord_offMA ht hK h3

/-- **Locality under [S] `numNodes = 1`** (Architect ruling on `hon`): every TCB's affinity and the current core are
cores of `Z.Cs`, all below `numNodes`, so they are equal. -/
theorem JStage3BA.onCore_single
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {t : U64} (ht : t ∈ Z.T) : L.mem s (affA t) = L.cpu s := by
  have x := hCs _ (J.sr.core.aff t ht)
  have y := hCs _ J.j.1.sch.cpuCs
  exact UScalar.eq_of_val_eq (by omega)

/-- `JStage3BA.onCore_single` at `JStage3TA`. -/
theorem JStage3TA.onCore_single
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {t : U64} (ht : t ∈ Z.T) : L.mem s (affA t) = L.cpu s :=
  J.toBA.onCore_single hCs h1 ht

/-- The write set of the Notification finaliser. -/
def NtfnFinW (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : Fl4SpecA64.McState)
    (σ : Fl4SpecA64.State Unit) (s : S) (Q : Set U64) (p b : U64) : Prop :=
  b = nScSc p ∨ b = ntfnBtA p ∨ (∃ u ∈ Z.T, b = boundA u) ∨ SigWrA Q p b ∨ MWrA (st := st) Z m σ s b

/-- The two link words of a notification are words of its object. -/
theorem JStage3BA.ntfnLink_ipcA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p b : U64} (hp : p ∈ N) (h : b = nScSc p ∨ b = ntfnBtA p) : p.val ≤ b.val ∧ b.val < p.val + 40 := by
  have hna := J.iplaced.n.ntfn p hp
  rcases h with rfl | rfl
  · have e : nScSc p = Notif.nScA p := rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  · have e : ntfnBtA p = Notif.nBoundA p := rfl
    rw [e, Notif.nBoundA_eq, Notif.nfield_val hna (by simp)]; simp

/-- `JStage3BA.ntfnLink_ipcA` at `JStage3TA`. -/
theorem JStage3TA.ntfnLink_ipcA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p b : U64} (hp : p ∈ N) (h : b = nScSc p ∨ b = ntfnBtA p) : p.val ≤ b.val ∧ b.val < p.val + 40 :=
  J.toBA.ntfnLink_ipcA hp h

theorem JStage3TA.finW_stepNA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ N) {Q : Set U64} (hQ : Q ⊆ Z.T) {b : U64} (h : NtfnFinW st Z m σ s Q p b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with h | h | ⟨u, hu, rfl⟩ | h | h
  · have := J.ntfnLink_ipcA hp (Or.inl h)
    exact Or.inr (Or.inl ⟨p, hp, this.1, by omega⟩)
  · have := J.ntfnLink_ipcA hp (Or.inr h)
    exact Or.inr (Or.inl ⟨p, hp, this.1, by omega⟩)
  · have hfit := (J.sr.core.tcbs u hu).fits
    have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := fun K hK => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : boundA u = wa u 3368#u64 := rfl
    have v : (boundA u).val = u.val + 3368 := by rw [e, hv _ (by simp)]; simp
    refine Or.inl (Or.inr ⟨u, hu, by omega, by omega, fun h => ?_, fun h => ?_⟩)
    · have := congrArg (fun w : U64 => w.val) h
      simp only [v, hv 3664#u64 (by simp)] at this
      simp at this
    · unfold runVcpuA at h
      have := congrArg (fun w : U64 => w.val) h
      simp only [v, hv 3672#u64 (by simp)] at this
      simp at this
  · exact J.sigW_stepNWA hp hQ (Or.inl h)
  · exact Or.inl (Or.inl h)

/-- A TCB word at an offset the finaliser does not write. -/
theorem JStage3TA.tcbWord_offFinA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ N) {Q : Set U64} (hQ : Q ⊆ Z.T) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h8 : K.val ≠ 3328 ∧ K.val ≠ 3368 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧
      K.val ≠ 3504 ∧ K.val ≠ 3592) :
    ¬ NtfnFinW st Z m σ s Q p (wa t K) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hth := (J.sr.thT t).2 ht
  have htH : H t = some .tcb := by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  have offIpc : ¬ IpcObjWA N E Rp (wa t K) :=
    J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩
  have hsz : ObjKindA.size .tcb = 4096 := rfl
  have other : ∀ u ∈ Z.T, ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa t K ≠ wa u K' := by
    intro u hu K' k1 k2 h
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, hv'] at h'
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth e
      omega
  rintro (h | h | ⟨u, hu, e⟩ | (⟨h1, h2⟩ | ⟨u, hu, e⟩) | h)
  · have := J.ntfnLink_ipcA hp (Or.inl h)
    exact offIpc (Or.inl ⟨p, hp, this.1, by omega⟩)
  · have := J.ntfnLink_ipcA hp (Or.inr h)
    exact offIpc (Or.inl ⟨p, hp, this.1, by omega⟩)
  · exact other u hu 3368#u64 (by simp) (by simpa using h8.2.1) e
  · exact offIpc (Or.inl ⟨p, hp, h1, by omega⟩)
  · have huT := hQ hu
    rcases e with e | e | e
    · rw [stA_eq] at e; exact other u huT _ (by simp) (by simpa using h8.1) e
    · exact other u huT 3496#u64 (by simp) (by simpa using h8.2.2.2.2.2.1) e
    · exact other u huT 3504#u64 (by simp) (by simpa using h8.2.2.2.2.2.2.1) e
  · exact J.tcbWord_offMA ht hK ⟨h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.2.2⟩ h

/-- A reply object's word is not written by the finaliser. -/
theorem JStage3BA.reply_offFinA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ N) {Q : Set U64} (hQ : Q ⊆ Z.T) {r b : U64} (hr : r ∈ Rp)
    (lo : r.val ≤ b.val) (hi : b.val < r.val + 32) : ¬ NtfnFinW st Z m σ s Q p b := by
  have hrH : H r = some .reply := J.utIpc.reply r hr
  have hpH : H p = some .ntfn := J.utIpc.ntfn p hp
  have ne : p ≠ r := fun e => by rw [e, hrH] at hpH; cases hpH
  have dj := J.ent.heap.disj p _ r _ hpH hrH ne
  simp only [HKind.bits] at dj
  have offN : ¬ (p.val ≤ b.val ∧ b.val < p.val + 40) := by omega
  have hw : IpcObjWA N E Rp b := Or.inr (Or.inr ⟨r, hr, lo, hi⟩)
  have offT : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → b ≠ wa u K := by
    intro u hu K hK e
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have huH : H u = some .tcb := by
      have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
      exact this
    exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp)
      ⟨by rw [e, hv']; omega, by rw [e, hv']; simp only [HKind.bits]; omega⟩ hw
  rintro (h | h | ⟨u, hu, e⟩ | (⟨h1, h2⟩ | ⟨u, hu, e⟩) | h)
  · exact offN (J.ntfnLink_ipcA hp (Or.inl h))
  · exact offN (J.ntfnLink_ipcA hp (Or.inr h))
  · exact offT u hu 3368#u64 (by simp) e
  · exact offN ⟨h1, by omega⟩
  · have huT := hQ hu
    rcases e with e | e | e
    · rw [stA_eq] at e; exact offT u huT _ (by simp) e
    · exact offT u huT 3496#u64 (by simp) e
    · exact offT u huT 3504#u64 (by simp) e
  · exact (replyWordOffSchedA J.sr.toSchedSRN J.ipcPlace hr lo hi).2 h

/-- `JStage3BA.reply_offFinA` at `JStage3TA`. -/
theorem JStage3TA.reply_offFinA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hp : p ∈ N) {Q : Set U64} (hQ : Q ⊆ Z.T) {r b : U64} (hr : r ∈ Rp)
    (lo : r.val ≤ b.val) (hi : b.val < r.val + 32) : ¬ NtfnFinW st Z m σ s Q p b :=
  J.toBA.reply_offFinA hp hQ hr lo hi

/-- **`BufCover` across a step keeping the TCBs' buffer word and buffer slot** (words below offset 224 and the
word at 3512) and the spec's buffer fields. -/
theorem JStage3BA.bufCover_wA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {W : U64 → Prop} (w : WritesIn st s s' W)
    (hW : ∀ t ∈ Z.T, ∀ K : U64, (K.val < 224 ∨ K.val = 3512) → ¬ W (wa t K))
    (K : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
      y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer) :
    BufCover st Z.T Bf s' σ' := by
  have kept : ∀ t ∈ Z.T, ∀ K : U64, (K.val < 224 ∨ K.val = 3512) → K.val % 8 = 0 →
      L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8
    have htH : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      exact this
    have hal := J.ent.heap.align t _ htH
    have hfit := (J.sr.core.tcbs t ht).fits
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [HKind.bits] at hal
    refine w.mem_eq ?_ (hW t ht K hK)
    show (wa t K).val % 8 = 0
    omega
  have sb : ∀ t : U64, sbWordA t = wa t 64#u64 := by
    intro t
    have h64 : core.num.U64.wrapping_mul layout.tcb.SLOT_BUFFER layout.cte.SIZE = 64#u64 := by
      first
        | rfl
        | decide
        | (unfold layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl)
    unfold sbWordA
    rw [h64]
  have osk : OSKeep st {y | ∃ t ∈ Z.T, y = sbWordA t} s s' := by
    rintro y ⟨t, ht, rfl⟩
    have hfit := (J.sr.core.tcbs t ht).fits
    have e64 : (wa t 64#u64).val = t.val + 64 := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
    have step : ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
        L.mem s' (wa (sbWordA t) o) = L.mem s (wa (sbWordA t) o) := by
      intro o o1 o2
      have hK : (wa 64#u64 o).val = 64 + o.val := by
        rw [wa_valm, show (64#u64 : U64).val = 64 by simp]; exact Nat.mod_eq_of_lt (by omega)
      have e : wa (sbWordA t) o = wa t (wa 64#u64 o) := by
        apply UScalar.eq_of_val_eq
        have l : (wa (wa t 64#u64) o).val = t.val + 64 + o.val := by
          rw [wa_valm, e64]; exact Nat.mod_eq_of_lt (by omega)
        have r : (wa t (wa 64#u64 o)).val = t.val + (64 + o.val) := by
          rw [wa_valm, hK]; exact Nat.mod_eq_of_lt (by omega)
        rw [sb t, l, r]; omega
      rw [e]
      exact kept t ht _ (Or.inl (by omega)) (by omega)
    have e0 : wa (sbWordA t) 0#u64 = sbWordA t := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := step 0#u64 (by simp) (by simp); rwa [e0] at this, step 8#u64 (by simp) (by simp),
      step 16#u64 (by simp) (by simp), step 24#u64 (by simp) (by simp)⟩
  refine BufCover.frameK J.bufCover (fun t ht => ?_) (fun t ht => osk.capA ⟨t, ht, rfl⟩) (fun t ht => ?_) K
  · rw [ibWordA_eq]
    exact kept t ht _ (Or.inr (by simp)) (by simp)
  · obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
    exact ⟨x, hx⟩

/-- `JStage3BA.bufCover_wA` at `JStage3TA`. -/
theorem JStage3TA.bufCover_wA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {W : U64 → Prop} (w : WritesIn st s s' W)
    (hW : ∀ t ∈ Z.T, ∀ K : U64, (K.val < 224 ∨ K.val = 3512) → ¬ W (wa t K))
    (K : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
      y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer) :
    BufCover st Z.T Bf s' σ' :=
  J.toBA.bufCover_wA w hW K

/-- The TCB fields the record reads, kept across the whole finaliser. -/
def TcbFinKeepA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbFault = x.tcbFault ∧
    y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer

theorem TcbFinKeepA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : TcbFinKeepA σ1 σ2) (h2 : TcbFinKeepA σ2 σ3) :
    TcbFinKeepA σ1 σ3 := fun p x h => by
  obtain ⟨y, hy, a1, b1, c1⟩ := h1 p x h
  obtain ⟨z, hz, a2, b2, c2⟩ := h2 p y hy
  exact ⟨z, hz, a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem NtfnTcbKeepA.fin {σ σ' : Fl4SpecA64.State Unit} (K : NtfnTcbKeepA σ σ') : TcbFinKeepA σ σ' := fun p x h => by
  obtain ⟨y, hy, -, hf, -, -, hfr, hb, -⟩ := K.tcb p x h
  exact ⟨y, hy, hf, hfr, hb⟩

/-- **The bound-TCB unlink at the record** (stated at the state after the SC unlink). -/
theorem ntfnBoundUnlinkA {N T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {s1 : S}
    {σ1 : Fl4SpecA64.State Unit} (hR : Notif.NtfnStateRel N T (L.mem s1) σ1) (hE : EpStateRel T E R Bf (L.mem s1) σ1)
    (hP : IPlacedA N T E R Bf) {p : U64} (hp : p ∈ N) :
    ∃ s2 σ2, notification.unbind_maybe_notification st s1 p = ok s2 ∧
      unbindMaybeNotification (Z := Unit) (specPtr p) σ1 = ({((), σ2)}, False) ∧
      WritesIn st s1 s2 (fun b => b = ntfnBtA p ∨ ∃ u ∈ T, b = boundA u) ∧
      Notif.NtfnStateRel N T (L.mem s2) σ2 ∧ EpStateRel T E R Bf (L.mem s2) σ2 ∧
      SchedFrameA σ1 σ2 ∧ NtfnSpecKeepA σ1 σ2 ∧ TcbFinKeepA σ1 σ2 ∧ SStepA σ1 σ2 ∧ NoBlockESc σ1 σ2 ∧
      (∀ x, σ1.kheap (specPtr p) = some (.notification x) →
        ∃ x', σ2.kheap (specPtr p) = some (.notification x') ∧ x'.ntfnObj = x.ntfnObj) := by
  have hna := hP.n.ntfn p hp
  obtain ⟨x, hk, hrel⟩ := hR.ntfn p hp
  have eB : ntfnBtA p = Notif.nBoundA p := rfl
  by_cases h0 : L.mem s1 (Notif.nBoundA p) = 0#u64
  · have hn : x.ntfnBoundTcb = none := by rw [hrel.bound, h0, Notif.optRef_zero]
    obtain ⟨e1, e2⟩ := irqUnbindNotificationTcb_nullA (st := st) hk hn h0
    exact ⟨s1, σ1, e1, e2, WritesIn.refl _ _, hR, hE, ⟨SpecSchedA.refl _, SSzA.refl _, rfl⟩,
      NtfnSpecKeepA.refl _, fun _ y h => ⟨y, h, rfl, rfl, rfl⟩,
      ⟨SFixA.refl _, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ y h => ⟨y, h, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl,
        fun _ y h => ⟨y, h⟩, fun _ y h => ⟨y, h, rfl⟩⟩,
      fun _ x y hx hy => by rw [hx] at hy; cases hy; exact Or.inl ⟨rfl, id⟩, fun z hz => ⟨z, hz, rfl⟩⟩
  · have htT := hrel.bound_mem h0
    let t := L.mem s1 (Notif.nBoundA p)
    obtain ⟨y, hky, -⟩ := hR.tcb t htT
    have hn : x.ntfnBoundTcb = some (specPtr t) := by rw [hrel.bound]; exact Notif.optRef_ne h0
    obtain ⟨e1, e2⟩ := irqUnbindNotificationTcb_someA (st := st) hk hky h0 hn rfl
    let s2 := L.wr (L.wr s1 (ntfnBtA p) 0#u64) (boundA t) 0#u64
    let x' : Notification := { x with ntfnBoundTcb := none }
    let y' : Tcb := { y with tcbBoundNotification := none }
    let σm := updKSc σ1 (specPtr p) (.notification x')
    have ne : specPtr t ≠ specPtr p := fun e => by rw [e, hk] at hky; cases hky
    have kym : σm.kheap (specPtr t) = some (.tcb y) := by
      show (updKSc σ1 _ _).kheap _ = _
      rw [updKSc_kheap, Function.update_of_ne ne]; exact hky
    have hta := hP.e.tcb t htT
    have aB : Aligned (boundA t) := (a_bound hta).1
    have vN : (ntfnBtA p).val = p.val + 24 := by
      rw [eB, Notif.nBoundA_eq, Notif.nfield_val hna (by simp)]; simp
    have aN : Aligned (ntfnBtA p) := by
      rw [eB, Notif.nBoundA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp)
    have wr : WritesIn st s1 s2 (fun b => b = ntfnBtA p ∨ ∃ u ∈ T, b = boundA u) := by
      refine ⟨by rw [L.ksb_wr, L.ksb_wr], by rw [L.cpu_wr, L.cpu_wr], fun b hb hn => ?_⟩
      rw [L.mem_wr_ne aB hb (fun h => hn (Or.inr ⟨t, htT, (UScalar.eq_of_val_eq h).symm⟩)),
        L.mem_wr_ne aN hb (fun h => hn (Or.inl (UScalar.eq_of_val_eq h).symm))]
    have vb : (boundA t).val = t.val + 3368 := by
      have e : boundA t = tBoundA t := rfl
      rw [e]; exact val_bound hta
    have zN : L.mem s2 (Notif.nBoundA p) = 0#u64 := by
      have neq : (boundA t).val ≠ (ntfnBtA p).val := by
        have := hP.n.disj p hp t htT
        omega
      show L.mem (L.wr (L.wr s1 (ntfnBtA p) 0#u64) (boundA t) 0#u64) (ntfnBtA p) = 0#u64
      rw [L.mem_wr_ne aB aN neq]
      exact L.mem_wr_same aN
    have sc2 : L.mem s2 (Notif.nScA p) = L.mem s1 (Notif.nScA p) := by
      have f := Notif.foot_sc hP.n hp
      have vS : (Notif.nScA p).val = p.val + 32 := by
        rw [Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
      refine wr.mem_eq f.1 ?_
      rintro (e | ⟨u, hu, e⟩)
      · have := congrArg (fun w : U64 => w.val) e
        simp only [vS, vN] at this
        omega
      · have hua := hP.e.tcb u hu
        have vu : (boundA u).val = u.val + 3368 := by
          have e : boundA u = tBoundA u := rfl
          rw [e]; exact val_bound hua
        have := hP.n.disj p hp u hu
        have := congrArg (fun w : U64 => w.val) e
        simp only [vS, vu] at this
        omega
    have R1 : Notif.NtfnStateRel N T (L.mem s2) σm := by
      refine NtfnStateRel.relinkA hR hP.n hp (x' := x') hk rfl (fun b hb f n1 _ => wr.mem_eq hb ?_)
        (by rw [zN, Notif.optRef_zero]) (fun h => absurd zN h) (by rw [sc2]; exact hrel.sc)
      rintro (e | ⟨u, hu, e⟩)
      · exact n1 (e.trans eB)
      · have hua := hP.e.tcb u hu
        have vu : (boundA u).val = u.val + 3368 := by
          have e : boundA u = tBoundA u := rfl
          rw [e]; exact val_bound hua
        have v : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := fun K hK => Notif.tfield_val hua hK
        rcases f with ⟨q, hq, h1, h2⟩ | ⟨w, hw, h⟩
        · have := hP.n.disj q hq u hu
          rw [e, vu] at h1 h2; omega
        · have hwa := hP.e.tcb w hw
          have vw : ∀ K : U64, K.val < 4096 → (wa w K).val = w.val + K.val := fun K hK => Notif.tfield_val hwa hK
          have rng : ∃ k, (k = 3328 ∨ k = 3336 ∨ k = 256 ∨ k = 3448 ∨ k = 3496 ∨ k = 3504) ∧ b.val = w.val + k := by
            rcases h with h | h | h | h | h | h <;> rw [h]
            · exact ⟨3328, by simp, by rw [stA_eq, vw _ (by simp)]; simp⟩
            · exact ⟨3336, by simp, by rw [Notif.tBlockA_eq, vw _ (by simp)]; simp⟩
            · exact ⟨256, by simp, by rw [Notif.badgeRegA_eq, vw _ (by simp)]; simp⟩
            · exact ⟨3448, by simp, by rw [Notif.prioA_eq', vw _ (by simp)]; simp⟩
            · exact ⟨3496, by simp, by rw [Notif.nextEp_eq, vw _ (by simp)]; simp⟩
            · exact ⟨3504, by simp, by rw [Notif.prevEp_eq, vw _ (by simp)]; simp⟩
          obtain ⟨k, hk', hv⟩ := rng
          rw [e, vu] at hv
          by_cases euw : u = w
          · subst euw; omega
          · have := tcb_disj hP.e hu hw (Ne.symm euw)
            omega
    have eσ : updKSc (updKSc σ1 (specPtr p) (.notification x')) (specPtr t) (.tcb y') =
        updKSc σm (specPtr t) (.tcb y') := rfl
    have R2 : Notif.NtfnStateRel N T (L.mem s2) (updKSc σm (specPtr t) (.tcb y')) := by
      refine R1.frame hP.n (fun _ _ _ => rfl) ⟨fun q z h => ?_, fun q z h => ?_⟩
      · have : q ≠ specPtr t := fun e => by rw [e, kym] at h; cases h
        rw [updKSc_kheap, Function.update_of_ne this]; exact h
      · by_cases e : q = specPtr t
        · subst e; rw [kym] at h; cases h
          exact ⟨y', by rw [updKSc_kheap, Function.update_self], rfl, rfl, rfl⟩
        · exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne e]; exact h, rfl, rfl, rfl⟩
    have EP : EpStateRel T E R Bf (L.mem s2) (updKSc σm (specPtr t) (.tcb y')) :=
      EpStateRel.unbindBound_wr hE hP hp htT hk hky
    have F : SchedFrameA σ1 (updKSc σm (specPtr t) (.tcb y')) := by
      have f1 : SchedFrameA σ1 σm := SchedFrameA.upd_simple hk (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
        (fun _ _ e => by cases e)
      have f2 : SchedFrameA σm (updKSc σm (specPtr t) (.tcb y')) := SchedFrameA.upd_tcb kym ⟨rfl, rfl, rfl⟩
      exact PreO.trans f1 f2
    have atp : (updKSc σm (specPtr t) (.tcb y')).kheap (specPtr p) = some (.notification x') := by
      rw [updKSc_kheap, Function.update_of_ne ne.symm]
      show (updKSc σ1 _ _).kheap _ = _
      rw [updKSc_kheap, Function.update_self]
    have other : ∀ q, q ≠ specPtr t → q ≠ specPtr p → (updKSc σm (specPtr t) (.tcb y')).kheap q = σ1.kheap q := by
      intro q h1 h2
      rw [updKSc_kheap, Function.update_of_ne h1]
      show (updKSc σ1 _ _).kheap _ = _
      rw [updKSc_kheap, Function.update_of_ne h2]
    have att : (updKSc σm (specPtr t) (.tcb y')).kheap (specPtr t) = some (.tcb y') := by
      rw [updKSc_kheap, Function.update_self]
    have same : ∀ q (o : KernelObject), (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) →
        (σ1.kheap q = some o ↔ (updKSc σm (specPtr t) (.tcb y')).kheap q = some o) := by
      intro q o h1 h2
      by_cases e : q = specPtr t
      · subst e; rw [att, hky]
        exact ⟨fun h => absurd (Option.some.inj h).symm (h1 _), fun h => absurd (Option.some.inj h).symm (h1 _)⟩
      · by_cases e' : q = specPtr p
        · subst e'; rw [atp, hk]
          exact ⟨fun h => absurd (Option.some.inj h).symm (h2 _), fun h => absurd (Option.some.inj h).symm (h2 _)⟩
        · rw [other q e e']
    have tcbF : ∀ q z, σ1.kheap q = some (.tcb z) → ∃ w, (updKSc σm (specPtr t) (.tcb y')).kheap q = some (.tcb w) ∧
        w.tcbState = z.tcbState ∧ w.tcbFault = z.tcbFault ∧ w.tcbSchedContext = z.tcbSchedContext ∧
        w.tcbDomain = z.tcbDomain ∧ w.tcbPriority = z.tcbPriority ∧ w.tcbIpcframe = z.tcbIpcframe ∧
        w.tcbIpcBuffer = z.tcbIpcBuffer := by
      intro q z h
      by_cases e : q = specPtr t
      · subst e; rw [hky] at h; cases h
        exact ⟨y', att, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have e' : q ≠ specPtr p := fun e => by rw [e, hk] at h; cases h
        exact ⟨z, (other q e e').trans h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have tcbB : ∀ q w, (updKSc σm (specPtr t) (.tcb y')).kheap q = some (.tcb w) → ∃ z, σ1.kheap q = some (.tcb z) := by
      intro q w h
      by_cases e : q = specPtr t
      · subst e; exact ⟨y, hky⟩
      · have e' : q ≠ specPtr p := fun e => by rw [e, atp] at h; cases h
        exact ⟨w, (other q e e').symm.trans h⟩
    have S : SStepA σ1 (updKSc σm (specPtr t) (.tcb y')) := by
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun q z k h => ?_, fun q z h => ?_,
        fun q z k h => ?_, tcbB, fun q w h => ?_⟩
      · exact ((same q _ (fun _ e => by cases e) (fun _ e => by cases e)).1 h).trans h.symm
      · obtain ⟨w, hw, -, -, a, b, c, -⟩ := tcbF q z h
        exact ⟨w, hw, a, b, c⟩
      · exact ((same q _ (fun _ e => by cases e) (fun _ e => by cases e)).2 h).trans h.symm
      · by_cases e : q = specPtr t
        · subst e; rw [att] at h; cases h
        · by_cases e' : q = specPtr p
          · subst e'; rw [atp] at h; cases h; exact ⟨x, hk, rfl⟩
          · exact ⟨w, (other q e e').symm.trans h, rfl⟩
    have B : NoBlockESc σ1 (updKSc σm (specPtr t) (.tcb y')) := by
      intro q z w h h'
      obtain ⟨w', hw, a, b, -⟩ := tcbF q z h
      rw [hw] at h'; cases h'
      exact Or.inl ⟨a, by rw [a, b]; exact id⟩
    refine ⟨s2, updKSc σm (specPtr t) (.tcb y'), e1, e2, wr, R2, EP, F, NtfnSpecKeepA.unbindTcb hk hky,
      fun q z h => ?_, S, B, fun z hz => ?_⟩
    · obtain ⟨w, hw, -, b, -, -, -, c, d⟩ := tcbF q z h
      exact ⟨w, hw, b, c, d⟩
    · rw [hk] at hz; cases hz
      exact ⟨x', atp, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The record across the final Notification finaliser** (module docstring). -/
theorem JStage3TA.ntfnFin_recA {ar : machine.Arch A} {ipa : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
    {p b0 : U64} {b1 b2 : Bool} (hH : H p = some .ntfn)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hon : ∀ z, σ.kheap (specPtr p) = some (.notification z) → ∀ t ∈ Z.T,
      specPtr t ∈ z.ntfnObj.ntfnQueue → L.mem s (affA t) = L.cpu s) :
    objects.finalise_cap_object st ar s a (.Notification p b0 b1 b2) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ1 σ2 σ3 Q R,
        ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ).1 ∧
        ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ1).1 ∧
        ((), σ3) ∈ (cancelAllSignals (Z := Unit) (specPtr p) σ2).1 ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.2.1 a σ3 m ∧
        OSKeep st OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.cpu r.2.1 = L.cpu s ∧ SchedFrameA σ σ3 ∧
        (∀ t ∈ Z.T, L.mem r.2.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        Std6KeepA st Z H OS Bf s σ r.2.1 σ3 ⦄ := by
  have hp : p ∈ N := J.ipcHeapCov.ntfn p hH
  have hc := J.curCore_lt hCs
  have hP := J.iplaced
  have hp0 : p ≠ 0#u64 := J.sr.place.nz p _ (J.ipcPlace.notification p hp)
  have blk := J.ntfnFin_blkA (ar := ar) (p := p) (b0 := b0) (b1 := b1) (b2 := b2) (fin := true) hH hH
  have rvi := Fl4ProofsA64.P1.fin_ntfn_obj.rvi (ar := ar) s a p b0 b1 b2 true J.blkA (show p ∈ H.ntfns from hH) hH
    (J.tcbs ▸ J.runVcpu)
  refine WP.spec_mono (WP.spec_and (WP.spec_and blk rvi) (?main : objects.finalise_cap_object st ar s a (.Notification p b0 b1 b2) true
    ⦃ r => r.1 = (.Null, .Null) ∧ r.2.2 = a ∧
      (BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 →
        RunVcpuInv st H.tcbs r.2.1 → ∃ σ1 σ2 σ3 Q R,
        ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ).1 ∧
        ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ1).1 ∧
        ((), σ3) ∈ (cancelAllSignals (Z := Unit) (specPtr p) σ2).1 ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.2.1 a σ3 m ∧
        OSKeep st OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.cpu r.2.1 = L.cpu s ∧ SchedFrameA σ σ3 ∧
        (∀ t ∈ Z.T, L.mem r.2.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        Std6KeepA st Z H OS Bf s σ r.2.1 σ3) ⦄)) ?_
  case main =>
    simp only [objects.finalise_cap_object, ↓reduceIte]
    refine WP.spec_bind (J.ntfnScUnlinkA hp hH hp0 hc) ?_
    rintro s1 ⟨σ1, sp1, H1, R1, E1, w1, w1m, F1, K1, T1, q1⟩
    obtain ⟨s2, σ2, ev2, sp2, w2, R2, E2, F2, K2, T2, S2, B2, q2⟩ := ntfnBoundUnlinkA (st := st) R1 E1 hP hp
    rw [ev2, bind_ok]
    have F12 : SchedFrameA σ σ2 := PreO.trans F1 F2
    have kb2 : L.ksb s2 = L.ksb s := w2.1.trans w1.1
    have H2 : SchedSRA st Z m κ s2 σ2 := by
      refine H1.stable w2 (fun b hb => ?_) S2 B2
      have kb1 : L.ksb s1 = L.ksb s := w1.1
      -- both words are read by no scheduler relation at `s1`
      have hna := hP.n.ntfn p hp
      rcases hb with rfl | ⟨u, hu, rfl⟩
      · have v := J.ntfnLink_ipcA hp (b := ntfnBtA p) (Or.inr rfl)
        rintro (⟨c, hc', o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h)
        · have hn := H1.node_in hc' ho
          have hk := J.ipc_ksA (b := ntfnBtA p) (Or.inl ⟨p, hp, v.1, by omega⟩)
          rw [← e, kb1] at hn
          omega
        · have hk := J.ipc_ksA (b := ntfnBtA p) (Or.inl ⟨p, hp, v.1, by omega⟩)
          have hfit := J.sr.ksFit
          have : (wa (L.ksb s1) 8#u64).val = (L.ksb s).val + 8 := by
            rw [kb1, wa_valm, show (8#u64 : U64).val = 8 by simp]; unfold ksSizeA at hfit; exact Nat.mod_eq_of_lt (by omega)
          rw [e, this] at hk
          unfold ksSizeA at hk; omega
        · have hk := J.ipc_ksA (b := ntfnBtA p) (Or.inl ⟨p, hp, v.1, by omega⟩)
          have hfit := J.sr.ksFit
          have : (wa (L.ksb s1) 16#u64).val = (L.ksb s).val + 16 := by
            rw [kb1, wa_valm, show (16#u64 : U64).val = 16 by simp]; unfold ksSizeA at hfit; exact Nat.mod_eq_of_lt (by omega)
          rw [e, this] at hk
          unfold ksSizeA at hk; omega
        · have htH : H t = some .tcb := by
            have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
            exact this
          have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hfit := (J.sr.core.tcbs t ht).fits
          have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
          exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp)
            ⟨by rw [e, hv]; omega, by rw [e, hv]; simp only [HKind.bits]; omega⟩ (Or.inl ⟨p, hp, v.1, by omega⟩)
        · have := H1.scp.th_out h (J.ipcPlace.notification p hp)
          simp only [ObjKindA.size] at this
          omega
      · have hfit := (J.sr.core.tcbs u hu).fits
        have v : (boundA u).val = u.val + 3368 := by
          have e : boundA u = wa u 3368#u64 := rfl
          rw [e, wa_valm, show (3368#u64 : U64).val = 3368 by simp]; exact Nat.mod_eq_of_lt (by omega)
        have hth := (J.sr.thT u).2 hu
        have hks := J.sr.tcb_ks hu
        have hsz : ObjKindA.size .tcb = 4096 := rfl
        rintro (⟨c, hc', o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h)
        · have hn := H1.node_in hc' ho
          rw [← e, kb1, v] at hn
          unfold ksSizeA at hks hn; omega
        · have hfit' := J.sr.ksFit
          have : (wa (L.ksb s1) 8#u64).val = (L.ksb s).val + 8 := by
            rw [kb1, wa_valm, show (8#u64 : U64).val = 8 by simp]; unfold ksSizeA at hfit'; exact Nat.mod_eq_of_lt (by omega)
          have h' := congrArg (fun w : U64 => w.val) e
          simp only [v, this] at h'
          unfold ksSizeA at hks; omega
        · have hfit' := J.sr.ksFit
          have : (wa (L.ksb s1) 16#u64).val = (L.ksb s).val + 16 := by
            rw [kb1, wa_valm, show (16#u64 : U64).val = 16 by simp]; unfold ksSizeA at hfit'; exact Nat.mod_eq_of_lt (by omega)
          have h' := congrArg (fun w : U64 => w.val) e
          simp only [v, this] at h'
          unfold ksSizeA at hks; omega
        · have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have ne : K.val ≠ 3368 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hft := (J.sr.core.tcbs t ht).fits
          have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
          have h' := congrArg (fun w : U64 => w.val) e
          simp only [v, hv] at h'
          by_cases eu : t = u
          · subst eu; omega
          · have := J.sr.place.apart t u .tcb .tcb ((J.sr.thT t).2 ht) hth eu
            omega
        · have := H1.scp.th_out h hth
          omega
    -- the queued waiters and the loop's call
    let Q : Set U64 := {q | q ∈ Z.T ∧ L.mem s2 (tBlockA q) = p}
    have hQ : Q ⊆ Z.T := fun _ h => h.1
    have w02 : WritesIn st s s2 (NtfnFinW st Z m σ s Q p) := by
      refine (w1.trans w2).mono fun b hb => ?_
      rcases hb with hb | hb | hb
      · rcases w1m b hb with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (Or.inl hb))
    have al : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) :=
      fun t ht K h1 h2 => field_aligned (J.sr.core.tcbs t ht) h1 h2
    have tw : ∀ s' : S, WritesIn st s s' (NtfnFinW st Z m σ s Q p) → ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 →
        K.val % 8 = 0 → (K.val ≠ 3328 ∧ K.val ≠ 3368 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧
          K.val ≠ 3504 ∧ K.val ≠ 3592) → L.mem s' (wa t K) = L.mem s (wa t K) :=
      fun s' w t ht K h1 h2 h3 => w.mem_eq (al t ht K h1 h2) (J.tcbWord_offFinA hp hQ ht h1 h3)
    have hon2 : ∀ z, σ2.kheap (specPtr p) = some (.notification z) → ∀ t ∈ Z.T,
        specPtr t ∈ z.ntfnObj.ntfnQueue → L.mem s2 (affA t) = L.cpu s2 := by
      intro z hz t ht hm
      obtain ⟨x, hx, -⟩ := J.ntfn.ntfn p hp
      obtain ⟨x1, hx1, o1, -⟩ := q1 x hx
      obtain ⟨x2, hx2, o2⟩ := q2 x1 hx1
      rw [hz] at hx2; cases hx2
      have e : L.mem s2 (affA t) = L.mem s (affA t) := tw s2 w02 t ht 3520#u64 (by simp) (by simp) (by simp)
      rw [e, w2.2.1.trans w1.2.1]
      exact hon x hx t ht (by rw [o2, o1] at hm; exact hm)
    have hQs : ∀ z, σ2.kheap (specPtr p) = some (.notification z) → ∀ t ∈ Z.T,
        specPtr t ∈ z.ntfnObj.ntfnQueue → t ∈ Q := by
      intro z hz t ht hm
      obtain ⟨x, hx, hr⟩ := R2.ntfn p hp
      rw [hz] at hx; cases hx
      exact ⟨ht, (hr.obj.blocked hm).2.2⟩
    obtain ⟨hHy, hO, -⟩ := J.schedOpsA (ar := ar) hc hmb hmax htu
    refine WP.spec_bind (Notif.cancel_all_signals_relF hHy hO (J.schedFootNA hc hmb) hP.n s2 σ2 R2
      ⟨Z.Q, Z.R, H2⟩ hp hon2 hQs) ?_
    rintro s3 ⟨-, σ3, h3, R3, SR3, K3, -, w3, T3⟩
    refine (WP.spec_ok _).2 ⟨rfl, rfl, fun blk3 rv3 => ?_⟩
    have F : SchedFrameA σ σ3 := PreO.trans F12 (cancelAllSignals_presA (specPtr p) σ2 ((), σ3) h3)
    have K : NtfnSpecKeepA σ σ3 := (K1.trans K2).trans K3
    have TK : TcbFinKeepA σ σ3 := (T1.fin.trans T2).trans T3.fin
    have h1 : ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ).1 := by rw [sp1]; exact rfl
    have h2 : ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ1).1 := by rw [sp2]; exact rfl
    have w03 : WritesIn st s s3 (NtfnFinW st Z m σ s Q p) := by
      refine (w02.trans w3).mono fun b hb => ?_
      rcases hb with hb | hb | hb
      · exact hb
      · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mwr_back (Z := Z) (Z' := Z) rfl rfl F12.2.1 kb2 hb))))
    have w : WritesIn st s s3 (SchedStepNWA (st := st) N E Rp Z m σ s) := w03.mono fun _ h => J.finW_stepNA hp hQ h
    obtain ⟨Q', R', H3⟩ := SR3
    have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s3 Q' R' := by
      obtain ⟨Q0, R0, h0⟩ := blk3.1
      exact SchedQueuesInv.reQA h0 (by rw [J.tcbs]; exact H3.core)
    have kb3 : L.ksb s3 = L.ksb s := w03.1
    have poolOff : PoolOff st H Z.Cs OS s3 := fun i => by
      have h0 := J.poolOff i
      rw [vspace.asid_table.eq] at h0 ⊢
      have v := AtOff.v i
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have e : L.mem s3 (wa (L.ksb s3) (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
        rw [kb3]
        refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
        have h32 := J.j.1.ksbAl
        show (wa (L.ksb s) (AtOff i)).val % 8 = 0
        omega
      rw [e]
      refine (WP.spec_ok _).2 fun hne asid => ?_
      have q := (WP.spec_ok _).1 h0 hne asid
      exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb3 q.ks⟩
    have ep : EpStateRel Z.T E Rp Bf (L.mem s3) σ3 :=
      EpStateRel.frameN E2 hP hp (Q := Q) (fun _ h => h)
        (fun b hb hf hn => w3.mem_eq hb fun h => h.elim hn (endpFootOffWrite H2.toSchedSRN J.ipcPlace hf))
        (fun t ht z hz => by
          obtain ⟨y, hy, r⟩ := R3.tcb t ht
          rw [hz] at hy; cases hy
          exact r.st) T3
    have reply : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) stack := by
      refine J.reply.ntfnFr K fun r hr => ?_
      obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
      have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s3 (wa r o) = L.mem s (wa r o) := by
        intro o o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine w03.mem_eq ?_ (J.reply_offFinA hp hQ hr (by omega) (by omega))
        show (wa r o).val % 8 = 0
        omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
    have mcp : McpRelA Z.T m (L.mem s3) σ3 :=
      J.mcp.ntfnFr K fun t ht => ⟨tw s3 w03 t ht 3440#u64 (by simp) (by simp) (by simp),
        tw s3 w03 t ht 3456#u64 (by simp) (by simp) (by simp)⟩
    have yr : YieldRelA Z.T Z.C m (L.mem s3) σ3 :=
      J.yieldRel.ntfnFr K fun t ht => tw s3 w03 t ht 3472#u64 (by simp) (by simp) (by simp)
    have buf : BufCover st Z.T Bf s3 σ3 :=
      J.bufCover_wA w03 (fun t ht K hK => J.tcbWord_offFinA hp hQ ht (by omega) (by omega))
        (fun q x h => by
          obtain ⟨y, hy, -, b, c⟩ := TK q x h
          exact ⟨y, hy, b, c⟩)
    have bufAl : UtBufAlA Z.T σ3 := fun t ht y hy => by
      obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
      obtain ⟨y', hy', -, -, e⟩ := TK _ _ hx
      rw [hy] at hy'; cases hy'
      rw [e]; exact J.bufAl t ht x hx
    have idle : IdleNoFaultA m σ3 := fun c hc' => by
      obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc'
      obtain ⟨y, hy, e, -⟩ := TK _ _ hx
      exact ⟨y, hy, e.trans hf⟩
    have scCov : ScCovA Z.C m σ3 := fun q x k h => by
      obtain ⟨y, hy⟩ := F.2.1 q x k h
      exact J.scCov q y k hy
    have inv := J.ntfnFin_invA h1 h2 R2 hp h3
    have j := J.j57_stepNWA w σ3
    have U1 : RefK σ σ1 := schedContextMaybeUnbindNtfn_refK (specPtr p) σ ((), σ1) h1
    have U2 : RefK σ1 σ2 := unbindMaybeNotification_refK (specPtr p) σ1 ((), σ2) h2
    have nsw : NoSwA σ3 := by
      have n1 : NoSwA σ1 := fun u c => J.noSwitch u (by rw [U1.1] at c; exact c)
      have n2 : NoSwA σ2 := fun u c => n1 u (by rw [U2.1] at c; exact c)
      exact cancelAllSignals_noSwA (specPtr p) n2 h3
    have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stack sc, RBlk st s3 q := by
      refine J.vr_specA blk3 (fun _ _ h => h) (fun sc _ q _ c _ _ x o hx hs => ?_) ep
        (fun c hc => tw s3 w03 c hc 3360#u64 (by simp) (by simp) (by simp))
      obtain ⟨y2, hy2, k2⟩ := ((U1.trans U2).2.1 (specPtr c)).tcbF hx
      obtain ⟨y3, hy3, k3⟩ := T3.tcb _ _ hy2
      refine ⟨y3, hy3, ?_⟩
      rcases k3.2.2.2.2.2.2 with e | ⟨⟨nn, hn⟩, -⟩
      · exact e.trans k2.1
      · rw [k2.1, hs] at hn; cases hn
    have bq : BlkQueuedA Z.T E N (L.mem s3) σ3 := by
      obtain ⟨x, hx, -⟩ := J.ntfn.ntfn p hp
      obtain ⟨x1, hx1, o1, -⟩ := q1 x hx
      obtain ⟨x2, hx2, o2⟩ := q2 x1 hx1
      obtain ⟨M3, d⟩ := cancelAllSignals_blkA hx2 h3
      have M := ((schedContextMaybeUnbindNtfn_blkA (specPtr p) σ _ h1).trans
        (unbindMaybeNotification_blkA (specPtr p) σ1 _ h2)).trans M3
      refine J.blkQ.finA M (fun t ht => ?_) (fun t ht => ?_) (fun y hy => ?_) (fun y q hy ho r hr => ?_)
      · obtain ⟨z, hz, -⟩ := J.ntfn.tcb t ht
        exact ⟨z, hz⟩
      · rw [Notif.tBlockA_eq]; exact tw s3 w03 t ht 3336#u64 (by simp) (by simp) (by simp)
      · rw [hx] at hy; cases hy
      · rw [hx] at hy; cases hy
        exact Or.inl (d q (by rw [o2, o1]; exact ho) r hr)
    have J' := JStage3TA.of_schedWrN (blkQ := bq) J (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s3)
      (a' := a) (σ' := σ3) w F.1 F.2.1 (((Sched.qk_of h1).trans (Sched.qk_of h2)).trans (Sched.qk_of h3)) F.2.2
      J.j.1.ar (fun _ _ => rfl) bufAl (J.ent_stepNWA w blk3) sq poolOff H3
      scCov ep R3 reply buf idle mcp yr inv.1 inv.2.1 (J.tcbs ▸ rv3) hvr nsw inv.2.2 j.1 j.2
    exact ⟨σ1, σ2, σ3, Q', R', h1, h2, h3, J', J.sigW_osKeepA w, kb3, w03.2.1, F,
      fun t ht => tw s3 w03 t ht 3664#u64 (by simp) (by simp) (by simp),
      fun {_} sub h => Std6GA.schedStepA J h sub w (J.sigW_osKeepA w) F⟩
  · rintro r ⟨⟨b, rv⟩, h1, h2, h3⟩
    exact ⟨h1, h2, h3 b.2.2 rv⟩

end

end

end Fl4ProofsA64.P3
