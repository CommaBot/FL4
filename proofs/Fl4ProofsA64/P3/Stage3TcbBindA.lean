/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB BindNotification at the record**.

* **`Endp.EpStateRel.bindBound`**: the endpoint relation across the two backlink writes (the binding twin of
  `unbindBound`).
* **`JStage3A.bindNtfn_stepA`**: `bind_notification` of an unbound TCB and an unbound notification keeps the record.
* **`JSyscallA.bindNtfnA`**: `decode_invocation` on a Thread cap with the BindNotification label at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`, the remote stall). The decode succeeds (`he`, `hfree`, `hc`, `hq`, `hnfree`); the `Err` returns are
not lifted.
New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3TcbNtfnFrA
import Fl4ProofsA64.P3.Stage3TcbF0A
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.DelNtfnBoundA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
open Fl4SpecA64

/-- **`EpStateRel` across the binding** (module docstring). -/
theorem EpStateRel.bindBound {N T E R : Set U64} {Bf : Set (U64 × Word)} {m m' : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) (hP : IPlacedA N T E R Bf) {n t : U64}
    (htT : t ∈ T) {x : Notification} {y : Tcb} (hn0 : n ≠ 0#u64)
    (hk : σ.kheap (specPtr n) = some (.notification x)) (ht : σ.kheap (specPtr t) = some (.tcb y))
    (hm : ∀ a, Aligned a → EFoot T E R Bf a → a ≠ tBoundA t → m' a = m a) (h0 : m' (tBoundA t) = n) :
    EpStateRel T E R Bf m' (updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := some (specPtr t) }))
      (specPtr t) (.tcb { y with tcbBoundNotification := some (specPtr n) })) := by
  have hta := hP.e.tcb t htT
  have kh : ∀ p, p ≠ specPtr n → p ≠ specPtr t →
      (updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := some (specPtr t) }))
        (specPtr t) (.tcb { y with tcbBoundNotification := some (specPtr n) })).kheap p = σ.kheap p := fun p h1 h2 => by
    rw [updKSc_kheap, Function.update_of_ne h2, updKSc_kheap, Function.update_of_ne h1]
  have off : ∀ a : U64, (a.val < t.val ∨ t.val + 4096 ≤ a.val) → a ≠ tBoundA t := fun a h e => by
    have := val_bound hta
    rw [← e] at this
    omega
  have inT : ∀ u ∈ T, ∀ a : U64, u.val ≤ a.val → a.val < u.val + 4096 → a.val ≠ u.val + 3368 → a ≠ tBoundA t := by
    intro u hu a h1 h2 h3
    by_cases e : u = t
    · subst e
      intro h
      rw [h, val_bound hta] at h3
      exact h3 rfl
    · have := tcb_disj hP.e htT hu e
      exact off a (by omega)
  have hl : ∀ u ∈ T, ∀ a, Aligned a → TL u a → m' a = m a := fun u hu a ha h =>
    hm a ha (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr h⟩)))
      (inT u hu a (by unfold TL at h; omega) (by unfold TL at h; omega) (by unfold TL at h; omega))
  have hf : ∀ u ∈ T, ∀ a, Aligned a → TF u a → a.val ≠ u.val + 3368 → m' a = m a := fun u hu a ha h hne =>
    hm a ha (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl h⟩))) (inT u hu a h.1 (by have := TF.range h; omega) hne)
  have tcbR : ∀ u ∈ T, ∀ w z : Tcb, TcbRelE R m u w → z.tcbState = w.tcbState → z.tcbArch = w.tcbArch →
      z.tcbFault = w.tcbFault → z.tcbPriority = w.tcbPriority →
      z.tcbBoundNotification = optRef (m' (tBoundA u)) → TcbRelE R m' u z := by
    intro u hu w z hx es ea ef ep eb
    have hua := hP.e.tcb u hu
    have wd : ∀ a, Aligned a ∧ TF u a → a.val ≠ u.val + 3368 → m' a = m a := fun a h hne => hf u hu a h.1 h.2 hne
    have e_st : m' (stA u) = m (stA u) := wd _ (a_st hua) (by rw [val_st hua]; omega)
    have e_blk : m' (tBlockA u) = m (tBlockA u) := wd _ (a_blk hua) (by rw [val_blk hua]; omega)
    have e_badge : m' (tBadgeA u) = m (tBadgeA u) := wd _ (a_badge hua) (by rw [val_badge hua]; omega)
    have e_flags : m' (tFlagsA u) = m (tFlagsA u) := wd _ (a_flags hua) (by rw [val_flags hua]; omega)
    have e_reply : m' (tReplyA u) = m (tReplyA u) := wd _ (a_reply hua) (by rw [val_reply hua]; omega)
    have e_fault : m' (tFaultA u) = m (tFaultA u) := wd _ (a_fault hua) (by rw [val_fault hua]; omega)
    have e_prio : m' (prioA u) = m (prioA u) := wd _ (a_prio hua) (by rw [val_prio hua]; omega)
    refine ⟨by rw [e_st, es]; exact hx.st, fun e h => by rw [e_blk]; exact hx.blk e (es ▸ h),
      fun e d h => by rw [e_badge, e_flags]; exact hx.send e d (es ▸ h),
      fun e r d h => by rw [e_reply]; exact hx.recv e r d (es ▸ h),
      fun r h => by rw [e_reply]; exact hx.reply r (es ▸ h), fun r => ?_,
      by rw [e_prio, ep]; exact hx.prio, by rw [e_fault, ef]; exact hx.fault0,
      by rw [e_fault, ef]; exact hx.faultT, eb, ?_⟩
    · rw [wd _ (a_reg hua r) (by rw [regA_val hua (regIdxA_lt r)]; have := regIdxA_lt r; omega), ea]
      exact hx.regs r
    · rw [ef]
      exact hx.faultR.congr e_fault (wd _ (a_fw0 hua) (by rw [val_fw0 hua]; omega))
        (wd _ (a_fw1 hua) (by rw [val_fw1 hua]; omega)) (wd _ (a_lf hua) (by rw [val_lf hua]; omega))
        (wd _ (a_lf0 hua) (by rw [val_lf0 hua]; omega)) (wd _ (a_lf1 hua) (by rw [val_lf1 hua]; omega))
        (wd _ (a_fw2 hua) (by rw [val_fw2 hua]; omega))
  refine ⟨fun e he => ?_, fun r hr => ?_, fun u hu => ?_, fun bp hb k hk' => ?_⟩
  · obtain ⟨z, hkz, hx⟩ := hR.ep e he
    have hew : ∀ a : U64, (a.val = e.val ∨ a.val = e.val + 8) → a ≠ tBoundA t := fun a ha => by
      have := hP.e.et e he t htT
      exact off a (by omega)
    refine ⟨z, (kh _ (fun h => by rw [h, hk] at hkz; cases hkz) (fun h => by rw [h, ht] at hkz; cases hkz)).trans hkz,
      hx.frame (hm _ (a_head hP.e he).1 (a_head hP.e he).2 (hew _ (Or.inl (val_head e))))
        (hm _ (a_ts hP.e he).1 (a_ts hP.e he).2 (hew _ (Or.inr (val_ts hP.e he)))) fun u hu _ => ?_⟩
    have hua := hP.e.tcb u hu
    exact ⟨hf u hu _ (a_st hua).1 (a_st hua).2 (by rw [val_st hua]; omega),
      hf u hu _ (a_blk hua).1 (a_blk hua).2 (by rw [val_blk hua]; omega),
      hl u hu _ (a_prev hua).1 (a_prev hua).2, hl u hu _ (a_next hua).1 (a_next hua).2⟩
  · obtain ⟨z, hkz, hx⟩ := hR.reply r hr
    refine ⟨z, (kh _ (fun h => by rw [h, hk] at hkz; cases hkz) (fun h => by rw [h, ht] at hkz; cases hkz)).trans hkz,
      ?_⟩
    have := hP.e.rt r hr t htT
    rw [hx, hm _ (a_rtcb hP.e hr).1 (a_rtcb hP.e hr).2 (off _ (by rw [rTcbA_val]; omega))]
  · obtain ⟨w, hkw, hx⟩ := hR.tcb u hu
    by_cases e : u = t
    · subst e
      rw [ht] at hkw; cases hkw
      refine ⟨{ y with tcbBoundNotification := some (specPtr n) }, by rw [updKSc_kheap, Function.update_self],
        tcbR u hu y _ hx rfl rfl rfl rfl ?_⟩
      rw [h0, optRef_ne hn0]
    · have e1 : specPtr u ≠ specPtr t := fun h => e (specPtr_inj h)
      have e2 : specPtr u ≠ specPtr n := fun h => by rw [h, hk] at hkw; cases hkw
      have hua := hP.e.tcb u hu
      have eb : m' (tBoundA u) = m (tBoundA u) := by
        refine hm _ (a_bound hua).1 (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl (a_bound hua).2⟩))) ?_
        have := tcb_disj hP.e htT hu e
        exact off _ (by rw [val_bound hua]; omega)
      exact ⟨w, (kh _ e2 e1).trans hkw, tcbR u hu w w hx rfl rfl rfl rfl (by rw [eb]; exact hx.bound)⟩
  · have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk', rfl⟩
    rw [hm _ (a_buf hP.e hb hk').1 (a_buf hP.e hb hk').2 (off _ (hP.e.bt _ hw t htT))]
    exact hR.buf bp hb k hk'

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- `NtfnObjRel` reads of the notification only its head, state and badge words (not the bound TCB's). -/
theorem ntfnObj_frameHTBA {m m' : U64 → U64} {T : Set U64} {n : U64} {o : Ntfn} (h : NtfnObjRel m T n o)
    (hd : m' (epHeadA n) = m (epHeadA n)) (ts : m' (epTSA n) = m (epTSA n)) (bd : m' (nBadgeA n) = m (nBadgeA n))
    (hy : ∀ y ∈ T, Notif.MemberEq m m' y) : NtfnObjRel m' T n o := by
  have es : stOf m' n = stOf m n := by unfold stOf; rw [ts]
  have eq : qOf m' n = qOf m n := by unfold qOf; rw [hd, ts]
  cases o with
  | idleNtfn =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨es ▸ h1, eq ▸ queueRel_congr_links h2 (by simp)⟩
  | activeNtfn b =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨es ▸ h1, eq ▸ queueRel_congr_links h2 (by simp), bd ▸ h3⟩
  | waitingNtfn q =>
    obtain ⟨h1, xs, hne, rfl, h2, h3⟩ := h
    refine ⟨es ▸ h1, xs, hne, rfl, eq ▸ queueRel_congr_links h2 (fun y hyx => (hy y (h2.mem y hyx)).2.2),
      fun y hyx => ?_⟩
    obtain ⟨e1, e2⟩ := h3 y hyx
    exact ⟨(hy y (h2.mem y hyx)).1 ▸ e1, (hy y (h2.mem y hyx)).2.1 ▸ e2⟩

/-- The spec state after binding the notification at `p` to the thread at `t`. -/
def bindStateA (σ : State Unit) (p t : ObjRef) (x : Notification) (y : Tcb) : State Unit :=
  updKSc (updKSc σ p (.notification { x with ntfnBoundTcb := some t })) t (.tcb { y with tcbBoundNotification := some p })

set_option maxHeartbeats 2000000 in
/-- **`bind_notification` at the record** (module docstring). -/
theorem JStage3A.bindNtfn_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t p : U64} (ht : t ∈ Z.T) (hpN : p ∈ N) (h0t : L.mem s (boundA t) = 0#u64) (h0n : L.mem s (ntfnBtA p) = 0#u64)
    {x : Notification} {y : Tcb} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hy : σ.kheap (specPtr t) = some (.tcb y)) :
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac
        (L.wr (L.wr s (ntfnBtA p) t) (boundA t) p) ∧
      (SysL st H Z.Cs OS ia ie (L.wr (L.wr s (ntfnBtA p) t) (boundA t) p) →
        SymL st H Z.Cs (L.wr (L.wr s (ntfnBtA p) t) (boundA t) p) →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U (L.wr (L.wr s (ntfnBtA p) t) (boundA t) p) →
        J7A st (J7R2A st ar nA) Z H OS (L.wr (L.wr s (ntfnBtA p) t) (boundA t) p)
          (bindStateA σ (specPtr p) (specPtr t) x y) m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) (L.wr (L.wr s (ntfnBtA p) t) (boundA t) p) a
          (bindStateA σ (specPtr p) (specPtr t) x y) m) := by
  set sa := L.wr s (ntfnBtA p) t with hsa
  set s' := L.wr sa (boundA t) p with hs'
  set σ' := bindStateA σ (specPtr p) (specPtr t) x y with hσ'
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hpH : p ∈ H.ntfns := J.utIpc.ntfn p hpN
  have t0 : t ≠ 0#u64 := J.sr.place.nz t _ ((J.sr.thT t).2 ht)
  have p0 : p ≠ 0#u64 := J.sr.place.nz p _ (J.ipcPlace.notification p hpN)
  have hna := hP.n.ntfn p hpN
  have eB : ntfnBtA p = Notif.nBoundA p := rfl
  have aN : Aligned (ntfnBtA p) := by
    rw [eB, Notif.nBoundA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp)
  have vN : (ntfnBtA p).val = p.val + 24 := by
    rw [eB, Notif.nBoundA_eq, Notif.nfield_val hna (by simp)]; simp
  have aB : Aligned (boundA t) := field_aligned hta (K := 3368#u64) (by simp) (by simp)
  have vB : (boundA t).val = t.val + 3368 := by
    show (wa t 3368#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3368#u64 : U64).val < 4096)]; rfl
  have disT : ∀ u ∈ Z.T, p.val + 64 ≤ u.val ∨ u.val + 4096 ≤ p.val := fun u hu => (hP.n.disj p hpN u hu).symm
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have h := Fl4ProofsA64.P1.notification.bind_notification.blk (st := st) s t p (BXI.blk J.sys.ent.bxi) htT hpH
      h0t h0n
    rw [tcbBindNtfnWritesA, WP.spec_ok] at h
    exact h
  refine ⟨blk', fun sysl symL userOK j7 => ?_⟩
  have w1 : WritesIn st s sa (fun b => b = ntfnBtA p) := writesIn_wr aN
  have w2 : WritesIn st sa s' (fun b => b = boundA t) := writesIn_wr aB
  have w12 : WritesIn st s s' (fun b => b = ntfnBtA p ∨ b = boundA t) :=
    (w1.trans w2).mono fun _ h => h
  have PF : PartFrA (st := st) N E Rp Z m s s' σ σ' :=
    tcbNtfn_partA hP.e.tcb ht hpN hna.fits w12 hk hy ⟨rfl, rfl, rfl⟩
  have F : SchedFrameA σ σ' := PF.fr
  have off : ∀ b : U64, Aligned b → b.val ≠ p.val + 24 → b.val ≠ t.val + 3368 → L.mem s' b = L.mem s b :=
    fun b hb n1 n2 => w12.mem_eq hb fun h => by
      rcases h with h | h
      · exact n1 (by rw [h]; exact vN)
      · exact n2 (by rw [h]; exact vB)
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3368 → L.mem s' (wa u K) = L.mem s (wa u K) :=
    fun u hu K k1 k2 k3 => by
      have hua : TcbAddr u := J.sr.core.tcbs u hu
      have hv := Notif.tfield_val hua k1
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      have := disT u hu
      exact off _ (field_aligned hua k1 k2) (by rw [hv]; omega) (by rw [hv]; omega)
  have hbn : L.mem s' (boundA t) = p := by rw [hs', L.mem_wr_same aB]
  have hbp : L.mem s' (ntfnBtA p) = t := by
    have : L.mem s' (ntfnBtA p) = L.mem sa (ntfnBtA p) := by
      refine w2.mem_eq aN fun h => ?_
      have := congrArg UScalar.val h
      rw [vN, vB] at this
      have := disT t ht
      omega
    rw [this, hsa, L.mem_wr_same aN]
  have ne : specPtr t ≠ specPtr p := fun e => by rw [e, hk] at hy; cases hy
  -- the notification half of the spec step
  set σa := updKSc σ (specPtr p) (.notification { x with ntfnBoundTcb := some (specPtr t) }) with hσa
  have ka : ∀ q, σa.kheap q =
      if q = specPtr p then some (.notification { x with ntfnBoundTcb := some (specPtr t) }) else σ.kheap q := by
    intro q
    simp only [hσa, updKSc_kheap, Function.update_apply]
  have hya : σa.kheap (specPtr t) = some (.tcb y) := by rw [ka, if_neg ne]; exact hy
  have key : ∀ q, σ'.kheap q =
      if q = specPtr t then some (.tcb { y with tcbBoundNotification := some (specPtr p) })
      else if q = specPtr p then some (.notification { x with ntfnBoundTcb := some (specPtr t) })
      else σ.kheap q := by
    intro q
    simp only [hσ', bindStateA, updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) →
      σ'.kheap q = some o := fun q o h n1 n2 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm),
      if_neg (fun e => by rw [e, hk] at h; exact n2 x (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) →
      σ.kheap q = some o := fun q o h n1 n2 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · split at h
      · exact absurd (Option.some.inj h).symm (n2 _)
      · exact h
  have ntf : ∀ q z, σ.kheap q = some (.notification z) → ∃ w, σ'.kheap q = some (.notification w) ∧
      w.ntfnObj = z.ntfnObj ∧ w.ntfnSc = z.ntfnSc := by
    intro q z h
    have e1 : q ≠ specPtr t := fun e => by rw [e, hy] at h; cases h
    by_cases e : q = specPtr p
    · rw [e, hk] at h
      cases h
      exact ⟨{ x with ntfnBoundTcb := some (specPtr t) }, by rw [key, if_neg e1, if_pos e], rfl, rfl⟩
    · exact ⟨z, by rw [key, if_neg e1, if_neg e]; exact h, rfl, rfl⟩
  have ntfB : ∀ q w, σ'.kheap q = some (.notification w) → ∃ z, σ.kheap q = some (.notification z) ∧
      w.ntfnSc = z.ntfnSc := by
    intro q w h
    rw [key] at h
    split at h
    · cases h
    · split at h
      · rename_i e
        cases h
        exact ⟨x, e ▸ hk, rfl⟩
      · exact ⟨w, h, rfl⟩
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ'.kheap q = some (.tcb w) ∧
      w = { z with tcbBoundNotification := w.tcbBoundNotification } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨{ y with tcbBoundNotification := some (specPtr p) }, by rw [key, if_pos e], rfl⟩
    · have e' : q ≠ specPtr p := fun c => by rw [c, hk] at h; cases h
      exact ⟨z, by rw [key, if_neg e, if_neg e']; exact h, rfl⟩
  have bwdT : ∀ q w, σ'.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbBoundNotification := w.tcbBoundNotification } := by
    intro q w h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · split at h
      · cases h
      · exact ⟨w, h, rfl⟩
  -- the scheduler relation: the notification word, the TCB word, then the spec step
  have SR : ∃ Q Rl, SchedSRA st { Z with Q := Q, R := Rl } m κ s' σ' := by
    have ops := (ipcSchedOpsA (st := st) (ar := ar) (κ := κ) hP J.ipcPlace hc hmb hmax htu).1
    have wW : WritesIn st s sa (NWrite N Z.T) := w1.mono fun b hb => Or.inl ⟨p, hpN, by rw [hb, vN]; omega,
      by rw [hb, vN]; omega⟩
    obtain ⟨Q, Rl, sr⟩ := ops.stable s sa σ σ ⟨Z.Q, Z.R, J.sr⟩ wW ⟨rfl, rfl, fun _ => Or.inl rfl⟩
      (fun q y z hy hz => by
        rw [hy] at hz
        cases hz
        exact Or.inl ⟨rfl, id⟩)
    have f0 : TcbF0WA Z.T (boundA t) := ⟨t, ht, by omega, by omega, fun k hk => by omega⟩
    have sr2 : SchedSRA st { Z with Q := Q, R := Rl } m κ s' σ :=
      Sched.SchedSRA.f0A sr w2 fun b hb => hb ▸ f0
    refine ⟨Q, Rl, sr2.stable (WritesIn.refl _ _) (W := fun _ => False) (fun _ h => h.elim) ?_ ?_⟩
    · exact
        { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          act := rfl
          rq := rfl
          rel := rfl
          sc := fun q z k h => (keepO q _ h (fun _ e => by cases e) (fun _ e => by cases e)).trans h.symm
          tcb := fun q z h => by
            obtain ⟨w, hw, e⟩ := fwdT q z h
            exact ⟨w, hw, by rw [e], by rw [e], by rw [e]⟩
          scBack := fun q z k h => (backO q _ h (fun _ e => by cases e) (fun _ e => by cases e)).trans h.symm
          tcbBack := fun q w h => by
            obtain ⟨z, hz, -⟩ := bwdT q w h
            exact ⟨z, hz⟩
          ntfnBack := ntfB }
    · intro q z w hz hw
      obtain ⟨w', hw', e⟩ := fwdT q z hz
      rw [hw] at hw'
      cases hw'
      refine Or.inl ⟨by rw [e], fun h => ?_⟩
      rw [e] at h
      exact h
  obtain ⟨Q, Rl, sr⟩ := SR
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    refine J.ep.bindBound hP (n := p) ht p0 hk hy (fun b hb hf nb => off b hb (fun h => ?_) (fun h => ?_)) hbn
    · have inP : p.val ≤ b.val ∧ b.val < p.val + 64 := by omega
      rcases hf with ⟨e, he, h1⟩ | ⟨r, hr, h1⟩ | ⟨u, hu, h1⟩ | h1
      · have := hP.ne p hpN e he; omega
      · have := hP.nr p hpN r hr; omega
      · have := disT u hu
        have hfit := (J.sr.core.tcbs u hu).fits
        have : u.val ≤ b.val ∧ b.val < u.val + 4096 := by
          rcases h1 with h1 | h1
          · unfold Endp.TF TOffN at h1
            omega
          · unfold TL at h1
            omega
        omega
      · have := hP.nb p hpN b h1; omega
    · exact nb (UScalar.eq_of_val_eq (h.trans vB.symm))
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine ⟨fun q hq => ?_, fun u hu => ?_⟩
    · obtain ⟨z, hz, hr⟩ := J.ntfn.ntfn q hq
      have hqa := hP.n.ntfn q hq
      have eqp : specPtr q = specPtr p → q = p := fun e => specPtr_inj e
      have e1 : specPtr q ≠ specPtr t := fun e => by rw [e, hy] at hz; cases hz
      have mem : ∀ u ∈ Z.T, Notif.MemberEq (L.mem s) (L.mem s') u := fun u hu => by
        have hua := J.sr.core.tcbs u hu
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [stA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
        · rw [Notif.tBlockA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
        · rw [Notif.prevEp_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
        · rw [Notif.nextEp_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
      have word : ∀ b : U64, Aligned b → q.val ≤ b.val → b.val < q.val + 40 → (q = p → b.val ≠ p.val + 24) →
          L.mem s' b = L.mem s b := fun b hb l h1 h2 => by
        have hd := hP.n.disj q hq t ht
        refine off b hb (fun e => ?_) (by omega)
        by_cases eq : q = p
        · exact h2 eq e
        · have := J.sr.place.apart q p (.other 64) (.other 64) (J.ipcPlace.notification q hq)
            (J.ipcPlace.notification p hpN) eq
          change q.val + 64 ≤ p.val ∨ p.val + 64 ≤ q.val at this
          omega
      by_cases e : q = p
      · subst e
        rw [hk] at hz
        cases hz
        have ts : L.mem s' (epTSA q) = L.mem s (epTSA q) := by
          refine word _ (foot_ts hP.n hq).1 ?_ ?_ (fun _ => ?_) <;>
            rw [epTSA_eq, Notif.nfield_val hqa (by simp)] <;> simp
        have hd : L.mem s' (epHeadA q) = L.mem s (epHeadA q) := by
          refine word _ (foot_head hP.n hq).1 ?_ ?_ (fun _ => ?_) <;>
            rw [Notif.epHeadA_eq, Notif.nfield_val hqa (by simp)] <;> simp
        have bd : L.mem s' (nBadgeA q) = L.mem s (nBadgeA q) := by
          refine word _ (foot_badge hP.n hq).1 ?_ ?_ (fun _ => ?_) <;>
            rw [nBadgeA_eq, Notif.nfield_val hqa (by simp)] <;> simp
        have sc : L.mem s' (nScA q) = L.mem s (nScA q) := by
          refine word _ (foot_sc hP.n hq).1 ?_ ?_ (fun _ => ?_) <;>
            rw [nScA_eq, Notif.nfield_val hqa (by simp)] <;> simp
        have obj : NtfnObjRel (L.mem s') Z.T q x.ntfnObj :=
          ntfnObj_frameHTBA hr.obj hd ts bd fun u hu => mem u hu
        refine ⟨{ x with ntfnBoundTcb := some (specPtr t) }, by rw [key, if_neg e1, if_pos rfl],
          ⟨obj, ?_, ?_, ?_⟩⟩
        · show some (specPtr t) = optRef (L.mem s' (nBoundA q))
          rw [← eB, hbp, optRef_ne t0]
        · intro _; rw [← eB, hbp]; exact ht
        · rw [sc]; exact hr.sc
      · have e2 : specPtr q ≠ specPtr p := fun c => e (eqp c)
        have nw : NWordsEq (L.mem s) (L.mem s') q := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · refine word _ (foot_head hP.n hq).1 ?_ ?_ (fun c => absurd c e) <;>
              rw [Notif.epHeadA_eq, Notif.nfield_val hqa (by simp)] <;> simp
          · refine word _ (foot_ts hP.n hq).1 ?_ ?_ (fun c => absurd c e) <;>
              rw [epTSA_eq, Notif.nfield_val hqa (by simp)] <;> simp
          · refine word _ (foot_badge hP.n hq).1 ?_ ?_ (fun c => absurd c e) <;>
              rw [nBadgeA_eq, Notif.nfield_val hqa (by simp)] <;> simp
          · refine word _ (foot_bound hP.n hq).1 ?_ ?_ (fun c => absurd c e) <;>
              rw [nBoundA_eq, Notif.nfield_val hqa (by simp)] <;> simp
          · refine word _ (foot_sc hP.n hq).1 ?_ ?_ (fun c => absurd c e) <;>
              rw [nScA_eq, Notif.nfield_val hqa (by simp)] <;> simp
        exact ⟨z, by rw [key, if_neg e1, if_neg e2]; exact hz, hr.frame nw fun u hu _ => mem u hu⟩
    · obtain ⟨z, hz, hr⟩ := J.ntfn.tcb u hu
      obtain ⟨w, hw, e⟩ := fwdT _ z hz
      have hf : TFieldsEq (L.mem s) (L.mem s') u := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [stA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
        · rw [Notif.tBlockA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
        · rw [Notif.badgeRegA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
        · rw [Notif.prioA_eq']; exact tw u hu _ (by simp) (by simp) (by simp)
      have hr' := hr.frame hf
      refine ⟨w, hw, ?_⟩
      rw [e]
      exact ⟨hr'.st, hr'.blk, hr'.badge, hr'.prio⟩
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_)
      (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have dis := hP.e.rt r hr t ht
    have dis2 := hP.nr p hpN r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact off _ (by unfold Aligned; rw [hv]; omega) (by omega) (by omega)
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have K : IpcKeepA σ σ' := by
    refine ⟨fun q z h => ?_,
      fun q z k h => ⟨z, k, keepO q _ h (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩,
      fun q z k h => ⟨z, k, backO q _ h (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩⟩
    obtain ⟨w, hw, e⟩ := fwdT q z h
    exact ⟨w, hw, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩
  have sinv : SInvXA σ' m n := by
    have same' : SchedSameA σ σa :=
      { kh := fun q ko hko => by
          have ne' : ∀ z, ko ≠ .notification z := fun z e => by
            rcases hko with ⟨_, e'⟩ | ⟨_, _, e'⟩ <;> rw [e] at e' <;> cases e'
          rw [ka]
          split
          · rename_i e
            constructor
            · exact fun h => absurd (Option.some.inj h).symm (ne' _)
            · intro h
              rw [e, hk] at h
              exact absurd (Option.some.inj h).symm (ne' _)
          · exact Iff.rfl
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        time := rfl
        cons := rfl }
    have I := J.sinv.irqN
    have capK : ∀ q ob b a', σa.kheap q = some ob → capOf ob b = some a' → σ.kheap q = some ob :=
      fun q ob b a' h hc' => by
        rw [ka] at h
        split at h
        · cases h; cases hc'
        · exact h
    have Ia : SpecIrqA σa := by
      refine ⟨?_, fun irq hi ob b a' h hc' => ?_, fun q ob b a' h hc' => ?_⟩
      · have ct : ∀ k q, capTableAt k q σa ↔ capTableAt k q σ := fun k q => by
          unfold capTableAt
          rw [ka]
          split
          · rename_i e
            rw [e, hk]
            constructor <;> rintro ⟨cs, h, -⟩ <;> simp at h
          · exact Iff.rfl
        obtain ⟨⟨inj, tab⟩, dom⟩ := I.node
        exact ⟨⟨inj, fun irq h => (ct _ _).2 (tab irq h)⟩, fun irq h k c => dom irq h k ((ct _ _).1 c)⟩
      · exact I.slot irq hi ob b a' (capK _ _ _ _ h hc') hc'
      · exact I.ref q ob b a' (capK _ _ _ _ h hc') hc'
    have Sa : SInvXA σa m n := J.sinv.of_spec same' rfl Ia
    have eσ : σ' = setObjA σa (specPtr t) (.tcb { y with tcbBoundNotification := some (specPtr p) }) := rfl
    have kb : ∀ q, σ'.kheap q = if q = specPtr t then some (.tcb { y with tcbBoundNotification := some (specPtr p) })
        else σa.kheap q := fun q => by rw [key, ka]
    refine Sa.of_fr
      { tcb := fun q z h => by
          rw [kb]
          split
          · rename_i e
            rw [e, hya] at h
            cases h
            exact ⟨_, rfl, rfl, rfl, rfl⟩
          · exact ⟨z, h, rfl, rfl, rfl⟩
        tcb' := fun q w h => by
          rw [kb] at h
          split at h
          · rename_i e
            cases h
            exact ⟨y, e ▸ hya, rfl, rfl, rfl⟩
          · exact ⟨w, h, rfl, rfl, rfl⟩
        sc := fun q z k => by
          rw [kb]
          split
          · rename_i e
            rw [e, hya]
            constructor <;> intro h <;> cases h
          · exact Iff.rfl
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl
        time := rfl
        cons := rfl } ?_
    rw [eσ]
    exact Ia.updTcbA hya rfl
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hcc => by
        obtain ⟨z, hz, hs⟩ := J.sidle.f3 c hcc
        obtain ⟨w, hw, e⟩ := fwdT _ z hz
        exact ⟨w, hw, by rw [e]; exact hs⟩
      f4 := fun z k h => J.sidle.f4 z k (backO _ _ h (fun _ e => by cases e) (fun _ e => by cases e))
      f5 := fun q z k h => J.sidle.f5 q z k (backO _ _ h (fun _ e => by cases e) (fun _ e => by cases e))
      f6 := J.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr t
        · rw [key, if_pos e, e, hy]
          rfl
        · by_cases e2 : sl.1 = specPtr p
          · rw [key, if_neg e, if_pos e2, e2, hk]
          · rw [key, if_neg e, if_neg e2]
      f7 := fun y k h => J.sidle.f7 y k (backO _ _ h (fun _ e => by cases e) (fun _ e => by cases e))
      idleSlot := fun c hc => by
        have h0 := J.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · by_cases e2 : m.idleThreadOf c = specPtr p
          · rw [key, if_neg e, if_pos e2] <;> (rw [e2, hk] at h0; exact h0)
          · rw [key, if_neg e, if_neg e2]; exact h0
      idleBound := fun c hc => by
        have h0 := J.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · by_cases e2 : m.idleThreadOf c = specPtr p
          · rw [key, if_neg e, if_pos e2] <;> (rw [e2, hk] at h0; exact h0)
          · rw [key, if_neg e, if_neg e2]; exact h0 }
  have rv : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tw u hu 3672#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (by simp) (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    have tb : ∀ u ∈ Z.T, L.mem s' (tBlockA u) = L.mem s (tBlockA u) := fun u hu => by
      rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp)
    refine ⟨fun u hu w h e hb => ?_, fun u hu w h q hb => ?_⟩
    · obtain ⟨z, hz, ez⟩ := bwdT _ w h
      rw [ez] at hb
      obtain ⟨c, o, ho, hm⟩ := J.blkQ.ep u hu z hz e hb
      exact ⟨by rw [tb u hu]; exact c, o, keepO _ _ ho (fun _ e => by cases e) (fun _ e => by cases e), hm⟩
    · obtain ⟨z, hz, ez⟩ := bwdT _ w h
      rw [ez] at hb
      obtain ⟨c, o, l, ho, hl, hm⟩ := J.blkQ.ntfn u hu z hz q hb
      obtain ⟨o', ho', e', -⟩ := ntf q o ho
      exact ⟨by rw [tb u hu]; exact c, o', l, ho', e'.trans hl, hm⟩
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e) (fun _ e => by cases e))
    (fun u z h => by
      obtain ⟨w, hw, e⟩ := fwdT u z h
      exact ⟨w, hw, by rw [e]⟩)
    (fun u w h => by
      obtain ⟨z, hz, e⟩ := bwdT u w h
      exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩)
  refine ⟨Q, Rl, ?_⟩
  have Qk : QKeepA σ σ' := QKeepA.ofBwd fun q o h => by
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb y, by rw [e]; exact hy, QObjA.ofTcb rfl⟩
    · split at h
      · rename_i e
        cases h
        exact ⟨.notification x, by rw [e]; exact hk, QObjA.ofNtfn (List.Sublist.refl _)⟩
      · exact ⟨o, h, QObjA.refl o⟩
  exact J.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) PF.wr F.1 F.2.1 Qk F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 sr ep ntfn reply K
    (fun u hu O h h8 => tw u hu O (by omega) h8 (by omega))
    sinv sidle rv blkQ sv

set_option maxHeartbeats 2000000 in
/-- **TCB BindNotification at a syscall entry** (module docstring). -/
theorem JSyscallA.bindNtfnA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t p badge ns : U64} {blk call don send : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBBindNotification)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some ns))
    (hns : ns ∈ OS) (hncap : capA st s ns = .Notification p badge send true)
    (hfree : L.mem s (boundA t) = 0#u64) (hq : obj.Ntfn.head st p s = ok 0#u64)
    (hnfree : obj.Ntfn.bound_tcb st p s = ok 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) (some (specPtr p)))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hpN : p ∈ N := by
    have hH := (J.toJStage3A.slotCapTy hns).1.1
    rw [hncap] at hH
    exact J.ipcHeapCov.ntfn p (hH.2.1 p badge send true rfl).2
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have hc := T0.curCore_lt hCs
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hct : TcbAddr (L.curW s) := J.sr.core.tcbs _ J.sr.curT
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hct (by simp) (by simp)
  have vS : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
    rw [stA_eq, Notif.tfield_val hct (by decide : (3328#u64 : U64).val < 4096)]; rfl
  have hbound : L.mem s1 (boundA t) = 0#u64 := by
    rw [← hfree]
    refine mem_wr_ne' aS (field_aligned hta (K := 3368#u64) (by simp) (by simp)) fun e => ?_
    have ev := congrArg UScalar.val e
    have v2 : (boundA t).val = t.val + 3368 := by
      show (wa t 3368#u64).val = _
      rw [Notif.tfield_val hta (by decide : (3368#u64 : U64).val < 4096)]; rfl
    rw [vS, v2] at ev
    have a1 : t.val % 4096 = 0 := hta.align
    have a2 : (L.curW s).val % 4096 = 0 := hct.align
    omega
  have hna := J.iplaced.n.ntfn p hpN
  have hnb : L.mem s1 (ntfnBtA p) = 0#u64 := by
    have h0 : L.mem s (ntfnBtA p) = 0#u64 := by
      have h := eq_of_spec_fd (Notif.obj.Ntfn.bound_tcb.spec (st := st) s p)
      rw [hnfree] at h
      exact (ok_inj_ff h).symm
    rw [← h0]
    have eB : ntfnBtA p = Notif.nBoundA p := rfl
    have vN : (ntfnBtA p).val = p.val + 24 := by
      rw [eB, Notif.nBoundA_eq, Notif.nfield_val hna (by simp)]; simp
    refine mem_wr_ne' aS (by rw [eB, Notif.nBoundA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp))
      fun e => ?_
    have ev := congrArg UScalar.val e
    rw [vS, vN] at ev
    have := J.iplaced.n.disj p hpN (L.curW s) J.sr.curT
    omega
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  obtain ⟨x, hk, -⟩ := J1.ntfn.ntfn p hpN
  have hcap' : obj.Slot.cap st ns s = ok (.Notification p badge send true) := by rw [capA_eq, hncap]
  have perf := tcbBindNotification_performA (st := st) (ar := ar) (T := Z.T) (N := N)
    (ctx := ⟨len, buf, call, slot, extra⟩) (σRestart := σ1) hstall he hfree hcap' hq hnfree hr J1.iplaced.n ht hpN hk hy
  obtain ⟨⟨r, s3, a3⟩, ed, er, ea, es, -, hmem⟩ := exists_of_specA perf
  simp only at er ea es hmem
  subst er ea es
  have hdec : syscall.decode_invocation st ar s a3 lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), L.wr (L.wr s1 (ntfnBtA p) t) (boundA t) p, a3) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    exact ed
  obtain ⟨-, K⟩ := J1.bindNtfn_stepA (st := st) (ar := ar) hc hmb hmax htu ht hpN hbound hnb hk hy
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by
      rw [hcap, hlbl]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))))))
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (bindStateA σ1 (specPtr p) (specPtr t) x y) m
  obtain ⟨Q, Rl, J2⟩ := K sysl symL userOK j7
  exact ⟨xc, σ1, _, _, hkc, rfl, hsp, hmem, hdec, Q, Rl, J2, Sched.BodyEndA.ofNtfnTcb J hkc hk hy rfl⟩

end

end

end Fl4ProofsA64.P3
