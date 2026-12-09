/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the cancel-all loop invariants are kept**, and `cancelAllIpc_rr` / `cancelAllSignals_rr`
without a loop premise.

`SwOkX` follows from the two-run step applied to one state twice; the rest from the heap frame of `ConfCancelKeepX`. Premises: the loop
invariants on the two start states. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCancelKeepX
import Fl4Proofs.P4.ConfCancelTopX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xck_epDeq_mem {z : Endpoint} {u v : ObjRef} (hv : v ∈ z.epQueue) (hne : v ≠ u) : v ∈ (cx_epDeq z u).epQueue := by
  have hm : v ∈ removeAll u z.epQueue := by
    unfold removeAll
    exact List.mem_filter.mpr ⟨hv, by simpa using Ne.symm hne⟩
  unfold cx_epDeq
  cases h : removeAll u z.epQueue with
  | nil => rw [h] at hm; cases hm
  | cons a r =>
    rw [h] at hm
    cases z with
    | idleEP => cases hv
    | sendEP q => exact hm
    | recvEP q => exact hm

/-- One endpoint step seen by another queued thread `v`: its precondition and `ScRdX` survive. -/
theorem xck_keep {aag : PASX L} {e u v : ObjRef} {σ τ y : State DetExt} {z : Endpoint} (hvu : v ≠ u) (hue : u ≠ e)
    (hu : ∃ x, σ.kheap u = some (.tcb x)) (hz : σ.kheap e = some (.endpoint z)) (hτ : τ.kheap e = some (.endpoint (cx_epDeq z u))) (f : XckF u τ y)
    (keep : ∀ p o, p ≠ u → p ≠ e → (∀ q, o = .reply q → q.replyTcb ≠ some u) → σ.kheap p = some o → τ.kheap p = some o)
    (h : CxEpPre v e σ ∨ ∃ r, aag.canRead r ∧ CxRcvPre v e r σ) :
    CxEpPre v e y ∨ ∃ r, aag.canRead r ∧ CxRcvPre v e r y := by
  have he : y.kheap e = some (.endpoint (cx_epDeq z u)) :=
    (f.1 e _ hue.symm (fun _ _ h => by cases h)).mpr hτ
  have tcb : ∀ x, σ.kheap v = some (.tcb x) → y.kheap v = some (.tcb x) := fun x hk => by
    have hve : v ≠ e := fun c => by rw [c, hz] at hk; cases hk
    exact (f.1 v _ hvu (fun _ _ h => by cases h)).mpr (keep v _ hvu hve (fun _ h => by cases h) hk)
  have que : ∀ z', σ.kheap e = some (.endpoint z') → v ∈ z'.epQueue → v ∈ (cx_epDeq z u).epQueue := fun z' hk hm => by
    rw [hz] at hk
    have : z = z' := KernelObject.endpoint.inj (Option.some.inj hk)
    exact xck_epDeq_mem (this ▸ hm) hvu
  rcases h with ⟨x, z', hk, hs, hke, hm⟩ | ⟨r, hr, x, z', xr, d, hk, hs, hke, hm, hkr, hb⟩
  · exact Or.inl ⟨x, _, tcb x hk, hs, he, que z' hke hm⟩
  · have hru : r ≠ u := fun c => by
      obtain ⟨xu, hxu⟩ := hu
      rw [c, hxu] at hkr; cases hkr
    have hre : r ≠ e := fun c => by rw [c, hz] at hkr; cases hkr
    have hyr : y.kheap r = some (.reply xr) := (f.1 r _ hru (fun _ _ h => by cases h)).mpr
      (keep r _ hru hre (fun q hq h => by
        have : xr = q := KernelObject.reply.inj hq
        exact hvu (Option.some.inj (hb.symm.trans (this ▸ h)))) hkr)
    exact Or.inr ⟨r, hr, x, _, xr, d, tcb x hk, hs, he, que z' hke hm, hyr, hb⟩

/-- **One step of `cancelAllIpc` keeps the loop invariant**. -/
theorem xck_ca_pres {aag : PASX L} {e u : ObjRef} {rest : List ObjRef} {σ : State DetExt} (h : CaInvX aag e σ (u :: rest))
    {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1) :
    CaInvX aag e y.2 rest := by
  obtain ⟨hsw, hrd, hnd, hall⟩ := h
  have two := xcn_step (aag := aag) (l := aag.subject) (ReadsEquivX.refl aag σ) (AffectsEquivX.refl aag aag.subject σ)
    ⟨hsw, hrd, hnd, hall⟩ ⟨hsw, hrd, hnd, hall⟩ hy hy
  have hp := (hall u (List.mem_cons_self ..)).1
  have fin : SwOkX aag y.2 ∧ ∃ (τ : State DetExt) (z : Endpoint), XckF u τ y.2 ∧ ScRdX aag τ ∧
      (∃ x, σ.kheap u = some (.tcb x)) ∧ u ≠ e ∧ σ.kheap e = some (.endpoint z) ∧
      τ.kheap e = some (.endpoint (cx_epDeq z u)) ∧
      ∀ p o, p ≠ u → p ≠ e → (∀ q, o = .reply q → q.replyTcb ≠ some u) → σ.kheap p = some o → τ.kheap p = some o := by
    rcases (hall u (List.mem_cons_self ..)).2 with hpre | ⟨r, hr, hpre⟩
    · have sw := (xcn_ep_rr (l := aag.subject) (ReadsEquivX.refl aag σ) (AffectsEquivX.refl aag aag.subject σ) hsw hrd hp
        hpre hpre hy hy).2.2.1
      obtain ⟨x, z, hk, hs, hke, hq⟩ := hpre
      rw [xcn_ep_prefix hk hs hke hq] at hy
      have hue : u ≠ e := fun c => by rw [c, hke] at hk; cases hk
      have ku : (updK σ e (.endpoint (cx_epDeq z u))).kheap u = some (.tcb x) := by
        rw [updK_kheap, Function.update_of_ne hue]; exact hk
      refine ⟨sw, _, z, xck_restart ku hy, hrd.of_tcbs (fun p t ht => ?_), ⟨x, hk⟩, hue, hke,
        by rw [updK_kheap, Function.update_self], fun p o _ hpe _ ho => by rw [updK_kheap, Function.update_of_ne hpe]; exact ho⟩
      rw [updK_kheap] at ht
      by_cases hpe : p = e
      · rw [hpe, Function.update_self] at ht; cases ht
      · rw [Function.update_of_ne hpe] at ht; exact ⟨t, ht, rfl⟩
    · have sw := (xcn_rcv_rr (l := aag.subject) (ReadsEquivX.refl aag σ) (AffectsEquivX.refl aag aag.subject σ) hsw hrd hp
        hr hpre hpre hy hy).2.2.1
      obtain ⟨x, z, xr, d, hk, hs, hke, hq, hkr, hb⟩ := hpre
      rw [xcn_rcv_prefix hk hs hke hq hkr hb] at hy
      have hue : u ≠ e := fun c => by rw [c, hke] at hk; cases hk
      have hur : u ≠ r := fun c => by rw [c, hkr] at hk; cases hk
      have her : e ≠ r := fun c => by rw [c, hkr] at hke; cases hke
      have kτ : (xcnRcv σ u e r x z xr).kheap = Function.update (Function.update (Function.update σ.kheap e
          (some (.endpoint (cx_epDeq z u)))) r (some (.reply { xr with replyTcb := none }))) u
          (some (.tcb { x with tcbState := .inactive })) := by unfold xcnRcv; rw [xbl_blockStep_kheap]; rfl
      have ku : (xcnRcv σ u e r x z xr).kheap u = some (.tcb { x with tcbState := .inactive }) := by
        rw [kτ, Function.update_self]
      refine ⟨sw, _, z, xck_restart ku hy, hrd.of_tcbs (fun p t ht => ?_), ⟨x, hk⟩, hue, hke,
        by rw [kτ, Function.update_of_ne hue.symm, Function.update_of_ne her, Function.update_self],
        fun p o hpu hpe hno ho => ?_⟩
      · rw [kτ] at ht
        by_cases hpu : p = u
        · rw [hpu, Function.update_self] at ht
          have : ({ x with tcbState := .inactive } : Tcb) = t := KernelObject.tcb.inj (Option.some.inj ht)
          exact ⟨x, by rw [hpu]; exact hk, by rw [← this]⟩
        · rw [Function.update_of_ne hpu] at ht
          by_cases hpr : p = r
          · rw [hpr, Function.update_self] at ht; cases ht
          · rw [Function.update_of_ne hpr] at ht
            by_cases hpe : p = e
            · rw [hpe, Function.update_self] at ht; cases ht
            · rw [Function.update_of_ne hpe] at ht; exact ⟨t, ht, rfl⟩
      · have hpr : p ≠ r := fun c => by
          rw [c, hkr] at ho
          exact hno xr (Option.some.inj ho).symm hb
        rw [kτ, Function.update_of_ne hpu, Function.update_of_ne hpr, Function.update_of_ne hpe]; exact ho
  obtain ⟨sw, τ, z, f, rdτ, hu, hue, hke, hτ, keep⟩ := fin
  refine ⟨sw, rdτ.of_tcbs (fun p t ht => ?_), (List.nodup_cons.mp hnd).2, fun v hv => ?_⟩
  · by_cases hpu : p = u
    · rw [hpu] at ht ⊢; exact f.2 t ht
    · exact ⟨t, (f.1 p _ hpu (fun _ _ h => by cases h)).mp ht, rfl⟩
  · have hvu : v ≠ u := fun c => (List.nodup_cons.mp hnd).1 (c ▸ hv)
    obtain ⟨hpv, hv'⟩ := hall v (List.mem_cons_of_mem _ hv)
    exact ⟨hpv, xck_keep hvu hue hu hke hτ f keep hv'⟩

theorem xck_ntDeq_mem {q : Notification} {u v : ObjRef} (hv : v ∈ ntfnQueueOf q) (hne : v ≠ u) :
    v ∈ ntfnQueueOf (cx_ntDeq q u) := by
  have hm : v ∈ removeAll u (ntfnQueueOf q) := by
    unfold removeAll
    exact List.mem_filter.mpr ⟨hv, by simpa using Ne.symm hne⟩
  unfold cx_ntDeq
  cases h : removeAll u (ntfnQueueOf q) with
  | nil => rw [h] at hm; cases hm
  | cons a r => rw [h] at hm; simpa [ntfnQueueOf, ntfnObjUpdate, Ntfn.ntfnQueue] using hm

/-- **One step of `cancelAllSignals` keeps the loop invariant**. -/
theorem xck_cs_pres {aag : PASX L} {n u : ObjRef} {rest : List ObjRef} {σ : State DetExt} (h : CsInvX aag n σ (u :: rest))
    {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1) :
    CsInvX aag n y.2 rest := by
  obtain ⟨hsw, hrd, hnd, hall⟩ := h
  obtain ⟨hp, x, q, hk, hs, hn, hm⟩ := hall u (List.mem_cons_self ..)
  have sw := (removeAndRestartNtfn_rr (l := aag.subject) (ReadsEquivX.refl aag σ) (AffectsEquivX.refl aag aag.subject σ)
    hsw hrd hp hk hk hn hn hm hm hy hy).2.2.1
  have e : (removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) = (tcbNtfnDequeue u n >>= fun _ => xrsCore u) := rfl
  rw [e] at hy
  obtain ⟨a, ha, hy1⟩ := bind_mem hy
  rw [cx_ntDeq_run hn hm] at ha
  rw [Set.mem_singleton_iff.mp ha] at hy1
  have hun : u ≠ n := fun c => by rw [c, hn] at hk; cases hk
  have ku : (updK σ n (.notification (cx_ntDeq q u))).kheap u = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hun]; exact hk
  have f := xck_core ku hy1
  have rdτ : ScRdX aag (updK σ n (.notification (cx_ntDeq q u))) := hrd.of_tcbs fun p t ht => by
    rw [updK_kheap] at ht
    by_cases hpn : p = n
    · rw [hpn, Function.update_self] at ht; cases ht
    · rw [Function.update_of_ne hpn] at ht; exact ⟨t, ht, rfl⟩
  have hnq : y.2.kheap n = some (.notification (cx_ntDeq q u)) :=
    (f.1 n _ hun.symm (fun _ _ h => by cases h)).mpr (by rw [updK_kheap, Function.update_self])
  refine ⟨sw, rdτ.of_tcbs (fun p t ht => ?_), (List.nodup_cons.mp hnd).2, fun v hv => ?_⟩
  · by_cases hpu : p = u
    · rw [hpu] at ht ⊢; exact f.2 t ht
    · exact ⟨t, (f.1 p _ hpu (fun _ _ h => by cases h)).mp ht, rfl⟩
  · have hvu : v ≠ u := fun c => (List.nodup_cons.mp hnd).1 (c ▸ hv)
    obtain ⟨hpv, xv, qv, kv, sv, nv, mv⟩ := hall v (List.mem_cons_of_mem _ hv)
    have hvn : v ≠ n := fun c => by rw [c, hn] at kv; cases kv
    have eq : q = qv := by rw [hn] at nv; exact KernelObject.notification.inj (Option.some.inj nv)
    exact ⟨hpv, xv, _, (f.1 v _ hvu (fun _ _ h => by cases h)).mpr (by rw [updK_kheap, Function.update_of_ne hvn]; exact kv),
      sv, hnq, xck_ntDeq_mem (eq ▸ mv) hvu⟩

/-- **`cancel_all_ipc_reads_respects`**. -/
theorem cancelAllIpc_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {e : ObjRef} {z : Endpoint} (hke : s.kheap e = some (.endpoint z)) (hke' : s'.kheap e = some (.endpoint z))
    (h1 : CaInvX aag e s z.epQueue) (h2 : CaInvX aag e s' z.epQueue) {x y : Unit × State DetExt}
    (hx : x ∈ ((cancelAllIpc e : SMonad DetExt Unit) s).1) (hy : y ∈ ((cancelAllIpc e : SMonad DetExt Unit) s').1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  cancelAllIpc_rr_pres hI hA hke hke' h1 h2 (fun _ _ _ h _ hz => xck_ca_pres h hz) hx hy

/-- **`cancel_all_signals_reads_respects`**. -/
theorem cancelAllSignals_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {n : ObjRef} {z : Notification} (hke : s.kheap n = some (.notification z))
    (hke' : s'.kheap n = some (.notification z)) (h1 : CsInvX aag n s (ntfnQueueOf z)) (h2 : CsInvX aag n s' (ntfnQueueOf z))
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelAllSignals n : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((cancelAllSignals n : SMonad DetExt Unit) s').1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  cancelAllSignals_rr_pres hI hA hke hke' h1 h2 (fun _ _ _ h _ hz => xck_cs_pres h hz) hx hy

end

end Fl4Proofs.P4
