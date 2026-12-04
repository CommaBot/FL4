/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **write-set facts for a Reply followed by the nested timeout send**: the
Reply's words (`IpcFpA ∨ RepWA`, at the Reply's pre-state) together with the timeout sender's fault words
(`FaultWA`).

* `JStage3A.tcbKept_ipcRFA`, `tw_ipcRFA`, `runVcpu_ipcRFA`, `ntfn_ipcRFA`: `tcbKept_ipcA` / `tw_ipcA` /
  `runVcpu_ipcRXA` / `ntfn_ipcMRXA` with the fault words.
* `JStage3A.replyLinks_offA`: the reply objects' link words are off `IpcFpA ∨ FaultWA`.
* `JStage3A.ntfnWait_sendGA`: `ntfnWait_sendXA` for a send from another state (`s0`), its scheduler words mapped to
  the record's (`hmw`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyFaultGlueA
import Fl4ProofsA64.P3.Stage3KEntrySendA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A}
  {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {i : Fl4SpecA64.ObjRef}
  {M Nq : Fl4SpecA64.ObjRef → Prop} {don : Bool}

variable (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

theorem _root_.Fl4ProofsA64.P3.JStage3A.tcbKept_ipcRFA {tf : U64}
    (w : WritesIn st s s' (fun b => (IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) ∨ FaultWA tf b)) (htf : tf ∈ Z.T)
    {t K : U64} (ht : t ∈ Z.T)
    (hK : K.val < 4096) (h8 : K.val % 8 = 0) (hw : ¬ TWOffN K.val)
    (h : K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592)
    (hF : K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) :
    L.mem s' (wa t K) = L.mem s (wa t K) :=
  w.mem_eq (field_aligned (J.sr.core.tcbs t ht) hK h8) fun c => c.elim
    (fun c => c.elim (J.tcbWord_offIpcA ht hK hw h) fun ⟨r, hr, c⟩ => by
      have hfit := (J.sr.core.tcbs t ht).fits
      have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have := J.iplaced.e.rt r hr t ht
      omega)
    (not_faultWA (J.sr.core.tcbs tf htf) (J.sr.core.tcbs t ht) hK hF)

theorem _root_.Fl4ProofsA64.P3.JStage3A.tw_ipcRFA {tf : U64}
    (w : WritesIn st s s' (fun b => (IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) ∨ FaultWA tf b)) (htf : tf ∈ Z.T) :
    ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O) := fun t ht O h h8 =>
  J.tcbKept_ipcRFA w htf ht (by omega) h8 (by unfold TWOffN; omega) (by omega) (by omega)

theorem _root_.Fl4ProofsA64.P3.JStage3A.runVcpu_ipcRFA {tf : U64}
    (w : WritesIn st s s' (fun b => (IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) ∨ FaultWA tf b)) (htf : tf ∈ Z.T)
    (K : SIKXA i M Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (hMv : ∀ t ∈ Z.T, M (specPtr t) → L.mem s (Fl4ProofsA64.P1.stA t) ≠ sched.TS_RUNNING_VM) :
    RunVcpuInv st Z.T s' := fun t ht h0 => by
  have e : L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) :=
    J.tcbKept_ipcRFA w htf (K := 3672#u64) ht (by simp) (by simp) (by unfold TWOffN; simp) (by simp) (by simp)
  rw [e] at h0
  by_cases hM : M (specPtr t)
  · exact absurd (J.runVcpu.zero ht (hMv t ht hM)) h0
  · rw [J.stKept_ipcXA K E' ht hM]; exact J.runVcpu t ht h0

theorem _root_.Fl4ProofsA64.P3.JStage3A.ntfn_ipcRFA {tf : U64} (w : WritesIn st s s' (fun b => (IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) ∨ FaultWA tf b))
    (htf : tf ∈ Z.T) (K : SIKXA i M Nq don σ σ')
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
    rintro (((c | c) | ⟨r, hr, c⟩) | c)
    rotate_right
    · obtain ⟨K, hK, e⟩ := faultWA_eq c
      have hKv : K.val < 4096 ∧ 3376 ≤ K.val := by rcases hK with rfl | rfl | rfl | rfl <;> simp
      have hf := field_val (J.sr.core.tcbs tf htf) hKv.1
      have := hP.n.disj q hq tf htf
      rw [← e] at hf
      omega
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
      exact ⟨J.stKept_ipcXA K E' hyT hM, k1, k2, k3⟩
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


/-- The reply objects' link words are off `IpcFpA ∨ FaultWA`. -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.replyLinks_offA {tf : U64} (htf : tf ∈ Z.T) {r : U64} (hr : r ∈ Rp)
    (o : U64) (h1 : 8 ≤ o.val) (h2 : o.val < 32) (h3 : o.val % 8 = 0) :
    Aligned (wa r o) ∧ ¬ (IpcFpA st Z E Rp Bf m σ s (wa r o) ∨ FaultWA tf (wa r o)) := by
  have hrH : H r = some .reply := J.utIpc.reply r hr
  obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep r hr
  have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold Aligned; rw [hv]; omega, ?_⟩
  have hw : IpcObjWA N E Rp (wa r o) := Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)
  have other : ∀ r' ∈ Rp, r' ≠ r → r'.val + 32 ≤ r.val ∨ r.val + 32 ≤ r'.val := fun r' hr' ne => by
    have := J.sys.ent.heap.disj r' _ r _ (J.utIpc.reply r' hr') hrH ne
    simp only [HKind.bits] at this
    omega
  rintro ((c | c) | c)
  rotate_left
  · exact J.ipc_offMwrA hw c
  · obtain ⟨K, hK, e⟩ := faultWA_eq c
    have hKv : K.val < 4096 ∧ 3376 ≤ K.val := by rcases hK with rfl | rfl | rfl | rfl <;> simp
    have hf := field_val (J.sr.core.tcbs tf htf) hKv.1
    have := J.iplaced.e.rt r hr tf htf
    rw [← e] at hf
    omega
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


theorem _root_.Fl4ProofsA64.P3.JStage3A.ntfnWait_sendGA {W : Prop} {Z0 : XSetsA} {s0 : S} {σ0 : State Unit} {t e d tf : U64} (ht : t ∈ Z.T) (htf : tf ∈ Z.T) (he : e ∈ E) (hd : d ∈ Z.T)
    (hdb : L.mem s0 (Notif.tBlockA d) = e)
    (hmw : ∀ b, MWrA (st := st) Z0 m σ0 s0 b → MWrA (st := st) Z m σ s b)
    (w : WritesIn st s0 s' (fun b => (SendFpA st Z.T Rp Bf (fun σ s => MWrA (st := st) Z0 m σ s) σ0 s0 t e d W b ∨
      (∃ r ∈ Rp, r.val ≤ b.val ∧ b.val < r.val + 32) ∨ ∃ u ∈ Z.T, b = tReplyA u) ∨ FaultWA tf b)) :
    NtfnWaitKeepA Z.T N (L.mem s0) (L.mem s') := by
  intro y hy hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have notE : ∀ u ∈ Z.T, L.mem s0 (Notif.tBlockA u) = e → u ≠ y := fun u _ hu c => by
    subst c
    rw [hu] at hN
    have := hP.ne e hN e he
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s0 b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
      have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    refine w.mem_eq hal ?_
    rintro (((c | ⟨r, hr, c⟩ | ⟨-, c⟩ | c | c) | ⟨r, hr, c⟩ | ⟨u, hu, c⟩) | c)
    · rcases c with c | ⟨u, hu, hub, c⟩ | ⟨r, c⟩ | c
      · have := hP.e.et e he y hy; unfold EW at c; omega
      · have := apart u hu (notE u hu hub)
        have := (hP.e.tcb u hu).fits
        unfold TL at c; omega
      · have hfd := (hP.e.tcb d hd).fits
        have h1 := regIdxA_lt r
        rw [Endp.regA_val (hP.e.tcb d hd) h1] at c
        have := apart d hd (notE d hd hdb)
        omega
      · have := hP.e.bt _ c y hy; omega
    · have h1 := hP.e.rt r hr y hy
      have h2 : b.val = r.val := by rw [c, Endp.rTcbA_val]
      omega
    · have h1 : b.val = t.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb t ht)
      by_cases ety : t = y
      · subst ety; omega
      · have := apart t ht ety; omega
    · have h1 : b.val = d.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb d hd)
      have := apart d hd (notE d hd hdb)
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) (hmw _ c)
    · have := hP.e.rt r hr y hy
      omega
    · have h1 : b.val = u.val + 3360 := by rw [c]; exact Endp.val_reply (hP.e.tcb u hu)
      by_cases euy : u = y
      · subst euy; omega
      · have := apart u hu euy; omega
    · obtain ⟨K', hK', e'⟩ := faultWA_eq c
      have hK'v : K'.val < 4096 ∧ 3376 ≤ K'.val ∧ K'.val ≤ 3400 := by
        rcases hK' with rfl | rfl | rfl | rfl <;> simp
      have hf := field_val (hP.e.tcb tf htf) hK'v.1
      rw [← e'] at hf
      by_cases ety : tf = y
      · subst ety; omega
      · have := apart tf htf ety; omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1


end

end

end Fl4ProofsA64.P3.Sched
