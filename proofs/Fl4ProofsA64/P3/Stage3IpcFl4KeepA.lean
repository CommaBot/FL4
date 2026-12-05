/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **the FL4 side of the record fields across `send_ipc` to a waiting
receiver**, over `send_ipc_recvA`'s write set `IpcFpA` (`FpA`'s predicate: endpoint-code words or `MWrA`) and the
spec step `SIKA`.

* **`JStage3A.tw_ipcA`**: the TCB words `of_ipcStepUA`'s `tw` asks for (below 224, 3440, 3472, 3512).
* **`JStage3A.runVcpu_ipcA`**: `RunVcpuInv` (the movers run no VCPU).
* **`JStage3A.ntfn_ipcA`**: `NtfnStateRel` at the new state, and **`JStage3A.blkQ_ipcA`**: `BlkQueuedA`.
* **`JStage3A.reply_ipcA`**: `ReplyStackRelA` across a step without donation and reply push (`SIKA … false`).

`ntfn_ipcA` / `blkQ_ipcA` take `NtfnWaitKeepA`: the block word and `Ep` links of the TCBs waiting on a notification
are kept. `send_ipc_recvA`'s footprint `FpA` does not give it (`EWrite` covers the links and block word of every TCB
of `T`). New module.
-/
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
import Fl4ProofsA64.P3.Stage3SchedWrNA
import Fl4ProofsA64.P3.IpcScPushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A}
  {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {i : Fl4SpecA64.ObjRef}
  {M Nq : Fl4SpecA64.ObjRef → Prop} {don : Bool}

/-- The write set of an IPC body: endpoint-code words or `MWrA` (`FpA`'s predicate). -/
def IpcFpA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  EWrite Z.T E Rp Bf b ∨ MWrA (st := st) Z m σ s b

/-- A word of one of the reply objects (the donating reply push's extra words over `IpcFpA`). -/
def RepWA (Rp : Set U64) (b : U64) : Prop := ∃ r ∈ Rp, r.val ≤ b.val ∧ b.val < r.val + 32

/-- The block word and `Ep` links of the TCBs waiting on a notification are kept. -/
def NtfnWaitKeepA (T N : Set U64) (m m' : U64 → U64) : Prop :=
  ∀ y ∈ T, m (Notif.tBlockA y) ∈ N →
    m' (Notif.tBlockA y) = m (Notif.tBlockA y) ∧ m' (prevA .Ep y) = m (prevA .Ep y) ∧
      m' (nextA .Ep y) = m (nextA .Ep y)

/-- `NtfnWaitKeepA` at the waiters outside the movers `M`. -/
def NtfnWaitKeepMA (M : Fl4SpecA64.ObjRef → Prop) (T N : Set U64) (m m' : U64 → U64) : Prop :=
  ∀ y ∈ T, ¬ M (specPtr y) → m (Notif.tBlockA y) ∈ N →
    m' (Notif.tBlockA y) = m (Notif.tBlockA y) ∧ m' (prevA .Ep y) = m (prevA .Ep y) ∧
      m' (nextA .Ep y) = m (nextA .Ep y)

theorem NtfnWaitKeepA.toM {M : Fl4SpecA64.ObjRef → Prop} {T N : Set U64} {m m' : U64 → U64}
    (h : NtfnWaitKeepA T N m m') : NtfnWaitKeepMA M T N m m' := fun y hy _ hN => h y hy hN

variable (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

/-- An IPC object's word is off `MWrA`. -/
theorem JStage3A.ipc_offMwrA {b : U64} (hw : IpcObjWA N E Rp b) : ¬ MWrA (st := st) Z m σ s b := by
  rintro (c | c | ⟨u, hu, e⟩)
  · obtain ⟨p, len, hp, h1, h2⟩ := J.ipc_thA hw
    obtain ⟨c0, hc, x, k, hx, ha⟩ := c
    have := (J.sr.scp.out c0 hc x k hx _ ha).1 p _ hp
    have hsz : ObjKindA.size (.other len) = len := rfl
    omega
  · have := J.ipc_ksA hw
    unfold SKsA at c
    unfold ksSizeA at this; omega
  · have hin := J.sr.swr_tcb_in hu e
    have huH : H u = some .tcb := by
      have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
      exact this
    exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp) ⟨hin.1, by simp only [HKind.bits]; omega⟩ hw

/-- A TCB word the endpoint, scheduler and SC code do not write. -/
theorem JStage3A.tcbWord_offIpcA {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) (hw : ¬ TWOffN K.val)
    (h : K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ IpcFpA st Z E Rp Bf m σ s (wa t K) := by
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
  rintro (c | c | c | ⟨u, hu, e⟩)
  · exact not_ew_offA J.iplaced.e ht hK hw h.1 h.2.1 c
  · obtain ⟨c0, hc, x, k, hx, ha⟩ := c
    have := (J.sr.scp.out c0 hc x k hx _ ha).1 t _ hth
    omega
  · have := J.sr.tcb_ks ht
    unfold SKsA at c
    unfold ksSizeA at this; omega
  · rcases e with e | e | e | e
    · rw [scA_eq] at e; exact other u hu _ (by simp) (by simpa using h.2.2.1) e
    · exact other u hu 3480#u64 (by simp) (by simpa using h.2.2.2.1) e
    · exact other u hu 3488#u64 (by simp) (by simpa using h.2.2.2.2.1) e
    · rw [inqA_eq] at e; exact other u hu _ (by simp) (by simpa using h.2.2.2.2.2) e

theorem JStage3A.tcbKept_ipcA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b))
    {t K : U64} (ht : t ∈ Z.T)
    (hK : K.val < 4096) (h8 : K.val % 8 = 0) (hw : ¬ TWOffN K.val)
    (h : K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    L.mem s' (wa t K) = L.mem s (wa t K) :=
  w.mem_eq (field_aligned (J.sr.core.tcbs t ht) hK h8) fun c => c.elim (J.tcbWord_offIpcA ht hK hw h) fun ⟨r, hr, c⟩ => by
    have hfit := (J.sr.core.tcbs t ht).fits
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have := J.iplaced.e.rt r hr t ht
    omega

/-- **`of_ipcStepUA`'s `tw`.** -/
theorem JStage3A.tw_ipcA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b)) :
    ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O) := fun t ht O h h8 =>
  J.tcbKept_ipcA w ht (by omega) h8 (by unfold TWOffN; omega) (by omega)

/-- The state word of a thread whose spec state is kept. -/
theorem JStage3A.stKept_ipcA (K : SIKA i M Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') {t : U64}
    (ht : t ∈ Z.T) (hM : ¬ M (specPtr t)) :
    L.mem s' (Fl4ProofsA64.P1.stA t) = L.mem s (Fl4ProofsA64.P1.stA t) := by
  obtain ⟨x, hx, r⟩ := J.ep.tcb t ht
  obtain ⟨y, hy, r'⟩ := E'.tcb t ht
  obtain ⟨y', hy', g⟩ := K.tcbF hx
  rw [hy] at hy'
  cases hy'
  refine UScalar.eq_of_val_eq ?_
  rw [r'.st, r.st, g.st.resolve_right fun c => hM c.1]

/-- **`RunVcpuInv`** across the send: the movers run no VCPU. -/
theorem JStage3A.runVcpu_ipcA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b)) (K : SIKA i M Nq don σ σ')
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (hMv : ∀ t ∈ Z.T, M (specPtr t) → L.mem s (Fl4ProofsA64.P1.stA t) ≠ sched.TS_RUNNING_VM) :
    RunVcpuInv st Z.T s' := fun t ht h0 => by
  have e : L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) :=
    J.tcbKept_ipcA w (K := 3672#u64) ht (by simp) (by simp) (by unfold TWOffN; simp) (by simp)
  rw [e] at h0
  by_cases hM : M (specPtr t)
  · exact absurd (J.runVcpu.zero ht (hMv t ht hM)) h0
  · rw [J.stKept_ipcA K E' ht hM]; exact J.runVcpu t ht h0

/-- **`NtfnStateRel` at the new state** (module docstring): `hMs` the movers wait on no notification before, `hMs'`
nor after. -/
theorem JStage3A.ntfn_ipcMA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b)) (K : SIKA i M Nq don σ σ')
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') (wk : NtfnWaitKeepMA M Z.T N (L.mem s) (L.mem s'))
    (hMs : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p)
    (hMs' : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ'.kheap (specPtr t) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p) :
    NtfnStateRel N Z.T (L.mem s') σ' := by
  have hP := J.iplaced
  have nw : ∀ q ∈ N, ∀ O : U64, O.val < 40 → O.val % 8 = 0 → L.mem s' (wa q O) = L.mem s (wa q O) := by
    intro q hq O h1 h2
    have hna := hP.n.ntfn q hq
    have hv : (wa q O).val = q.val + O.val := Notif.nfield_val hna (by omega)
    refine w.mem_eq (Notif.nfield_aligned hna (by omega) h2) ?_
    have hw : IpcObjWA N E Rp (wa q O) := Or.inl ⟨q, hq, by omega, by omega⟩
    rintro ((c | c) | ⟨r, hr, c⟩)
    · exact nw_not_efoot hP hq (by omega) (by omega) c.foot
    · exact J.ipc_offMwrA hw c
    · have hqH : H q = some .ntfn := J.utIpc.ntfn q hq
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have := J.sys.ent.heap.disj q _ r _ hqH hrH (fun e => by rw [e, hrH] at hqH; cases hqH)
      have hv : (wa q O).val = q.val + O.val := Notif.nfield_val hna (by omega)
      simp only [HKind.bits] at this
      omega
  refine ⟨fun q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx, hr⟩ := J.ntfn.ntfn q hq
    refine ⟨x, K.ntfnF hx, hr.frame ?_ fun y _ hm => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Notif.epHeadA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.epTSA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nBadgeA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nBoundA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nScA_eq]; exact nw q hq _ (by simp) (by simp)
    · obtain ⟨hyT, hy6, hyb⟩ := hr.obj.blocked hm
      have hM : ¬ M (specPtr y) := fun c => by
        obtain ⟨z, hz, rz⟩ := J.ntfn.tcb y hyT
        have h6 := rz.st
        rw [hy6] at h6
        cases hs : z.tcbState with
        | blockedOnNotification p => exact hMs y hyT c z hz p hs
        | ext e => rw [hs] at h6; cases e <;> simp [tsCode] at h6
        | _ => rw [hs] at h6; simp [tsCode] at h6
      obtain ⟨k1, k2, k3⟩ := wk y hyT hM (by rw [hyb]; exact hq)
      exact ⟨J.stKept_ipcA K E' hyT hM, k1, k2, k3⟩
  · obtain ⟨x, hx, r⟩ := J.ntfn.tcb t ht
    obtain ⟨y, hy, r'⟩ := E'.tcb t ht
    refine ⟨y, hy, ⟨r'.st, fun p hp => ?_, ?_, r'.prio⟩⟩
    · have hM : ¬ M (specPtr t) := fun c => hMs' t ht c y hy p hp
      obtain ⟨y', hy', g⟩ := K.tcbF hx
      rw [hy] at hy'
      cases hy'
      have hs : x.tcbState = .blockedOnNotification p := by
        rw [← g.st.resolve_right fun c => hM c.1]; exact hp
      have hb := r.blk p hs
      have hN : L.mem s (Notif.tBlockA t) ∈ N := (J.blkQ.ntfn t ht x hx p hs).1
      rw [(wk t ht hM hN).1]; exact hb
    · rw [badgeRegA_eq_regA]
      exact r'.regs _

/-- **`BlkQueuedA` at the new state**: the movers end blocked on neither an endpoint nor a notification. -/
theorem JStage3A.blkQ_ipcMA (K : SIKA i M Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (wk : NtfnWaitKeepMA M Z.T N (L.mem s) (L.mem s'))
    (hMs' : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ'.kheap (specPtr t) = some (.tcb x) →
      Fl4SpecA64.epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p) :
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have kept : ∀ t ∈ Z.T, ∀ y, σ'.kheap (specPtr t) = some (.tcb y) → ¬ M (specPtr t) →
      ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = y.tcbState := fun t _ y hy hM => by
    obtain ⟨x, hx, g⟩ := K.tcbB hy
    exact ⟨x, hx, (g.st.resolve_right fun c => hM c.1).symm⟩
  refine ⟨fun t ht y hy e hb => ?_, fun t ht y hy p hp => ?_⟩
  · have hM : ¬ M (specPtr t) := fun c => by rw [(hMs' t ht c y hy).1] at hb; cases hb
    obtain ⟨x, hx, es⟩ := kept t ht y hy hM
    obtain ⟨hE, z, hz, hm⟩ := J.blkQ.ep t ht x hx e (es ▸ hb)
    obtain ⟨z', hz', hq⟩ := K.epF hz
    obtain ⟨x1, hx1, r⟩ := J.ep.tcb t ht
    obtain ⟨y1, hy1, r'⟩ := E'.tcb t ht
    rw [hx] at hx1; cases hx1
    rw [hy] at hy1; cases hy1
    have eq : L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) :=
      specPtr_inj ((r'.blk e hb).trans (r.blk e (es ▸ hb)).symm)
    exact ⟨by rw [eq]; exact hE, z', hz', hq _ hm hM⟩
  · have hM : ¬ M (specPtr t) := fun c => (hMs' t ht c y hy).2 p hp
    obtain ⟨x, hx, es⟩ := kept t ht y hy hM
    obtain ⟨hN, z, q, hz, ho, hm⟩ := J.blkQ.ntfn t ht x hx p (es.trans hp)
    exact ⟨by rw [(wk t ht hM hN).1]; exact hN, z, q, K.ntfnF hz, ho, hm⟩

/-- `ntfn_ipcMA` with every notification waiter kept. -/
theorem JStage3A.ntfn_ipcA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b)) (K : SIKA i M Nq don σ σ')
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') (wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s'))
    (hMs : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p)
    (hMs' : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ'.kheap (specPtr t) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p) :
    NtfnStateRel N Z.T (L.mem s') σ' :=
  J.ntfn_ipcMA w K E' (NtfnWaitKeepA.toM wk) hMs hMs'

/-- `blkQ_ipcMA` with every notification waiter kept. -/
theorem JStage3A.blkQ_ipcA (K : SIKA i M Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s'))
    (hMs' : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ'.kheap (specPtr t) = some (.tcb x) →
      Fl4SpecA64.epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p) :
    BlkQueuedA Z.T E N (L.mem s') σ' :=
  J.blkQ_ipcMA K E' (NtfnWaitKeepA.toM wk) hMs'

/-- **`ReplyStackRelA`** across a send without donation and reply push. -/
theorem JStage3A.reply_ipcA (w : WritesIn st s s' (IpcFpA st Z E Rp Bf m σ s)) (K : SIKA i M Nq false σ σ') :
    ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
  refine J.reply.frame (fun r hr => ?_) (fun c _ x k h => ?_) (fun r _ y h => K.replyB h)
  swap
  · obtain ⟨y, hy, g⟩ := K.scF h
    exact ⟨y, k, hy, g.reps rfl⟩
  have hrH : H r = some .reply := J.utIpc.reply r hr
  obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep r hr
  have one : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
    intro o h1 h2 h3
    have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq (by unfold Aligned; rw [hv]; omega) ?_
    have hw : IpcObjWA N E Rp (wa r o) := Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)
    have other : ∀ r' ∈ Rp, r' ≠ r → r'.val + 32 ≤ r.val ∨ r.val + 32 ≤ r'.val := fun r' hr' ne => by
      have := J.sys.ent.heap.disj r' _ r _ (J.utIpc.reply r' hr') hrH ne
      simp only [HKind.bits] at this
      omega
    rintro (c | c)
    · rcases c with ⟨e, he, c⟩ | ⟨r', hr', c⟩ | ⟨t, ht, c⟩ | c
      · have := J.iplaced.e.er e he r hr; omega
      · by_cases er : r' = r
        · subst er; omega
        · have := other r' hr' er; omega
      · have := J.iplaced.e.rt r hr t ht
        unfold TWF TL at c
        rcases c with ⟨c1, c2⟩ | c
        · unfold TWOffN at c2; omega
        · omega
      · have := J.iplaced.e.br _ c r hr; omega
    · exact J.ipc_offMwrA hw c
  exact ⟨one _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
    one _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩

end

end

end Fl4ProofsA64.P3
