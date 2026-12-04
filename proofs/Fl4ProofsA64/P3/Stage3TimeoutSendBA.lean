/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **`handle_timeout` of the current thread after the charge head** (kernel
entry 2's `hSend`, the handler endpoint with a waiting receiver on the current core).

The facts are kernel entry 2's at the state after the charge head of `charge_budget`: `SchedSRB … t` (the current
thread `t`, the timeout sender, excepted from `released_ipc_queues`), `McpRelA`, `YieldRelA`, `EpStateRel` and the
IPC placement carried from the record.

* `faultStepExA`, `faultWords_wrA`, `faultOffReadA`, `SchedSRB.faultTmoA`, `EpStateRel.faultTmoA`,
  `slot_not_faultA`: `set_fault … (.Timeout b)` (`timeoutFaultWordsA`, four TCB words) keeps `SchedSRB … t` and moves
  `EpStateRel` to the faulted TCB.
* `fl4HandleTimeout_sendA`: the spec's `handle_timeout` is the faulted `send_ipc` (one outcome).
* **`handle_timeout_recvBA`**: the program, one spec outcome of `fl4HandleTimeout`, `YieldQueueRelA` (queues
  existential), `EpStateRel`, the write set (fault words and `TmoFpA` of the entry state; `tmoFpA_splitA`: inside
  `IpcFpA`) and `SSzA`; also the faulted `send_ipc`'s outcome.

Named premises: [P] `hmax`, `htu`, `hconv` (`ipcSchedOpsA`'s and `fl4SendIpc_eq_l4v`'s). Case selectors: the handler
cap (`hslot`, `hcap`, `hgc`) and a receiver `d` waiting on its endpoint on the current core (`hk`, `hon`), the sender's
SC (`hsc0`, `hsc`, `hky`). Record inputs: `hV` (`SlotsValidA`), `hal` (the receiver's buffer alignment), `hD`
(`DonA`). New module.
-/
import Fl4ProofsA64.P3.EpSendTmoBA
import Fl4ProofsA64.P3.Stage3SendDonateKeepA
import Fl4ProofsA64.P3.Stage3TimeoutFootA
import Fl4ProofsA64.P3.IpcScReplyTimeoutA
import Fl4ProofsA64.P3.DelNtfnBufA
import Fl4ProofsA64.P3.BufNativeFrA
import Fl4ProofsA64.P3.ScYieldFrameA
import Fl4ProofsA64.P3.MoveA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- Writing a TCB's fault: an `SStepA` step keeping the queues runnable and `RdExA` at that TCB. -/
theorem faultStepExA {σ : State Unit} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (f : Option Fault)
    (hrun : RunQA σ) (hrd : RdExA σ p) :
    Sched.SStepA σ (updK σ p (.tcb { x with tcbFault := f })) ∧ RunQA (updK σ p (.tcb { x with tcbFault := f })) ∧
      RdExA (updK σ p (.tcb { x with tcbFault := f })) p := by
  let σ' := updK σ p (.tcb { x with tcbFault := f })
  have hh : σ'.kheap p = some (.tcb { x with tcbFault := f }) := by simp [σ']
  have far : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q hq => by simp [σ', hq]
  have hS : Sched.SStepA σ σ' := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      fun q y n hq => far q (fun e => by rw [e, hk] at hq; cases hq),
      fun q y hq => ?_, fun q y n hq => (far q (fun e => by rw [e, hh] at hq; cases hq)).symm,
      fun q y hq => ?_, fun q y hq => ?_⟩
    · by_cases e : q = p
      · subst q
        rw [hk] at hq
        cases hq
        exact ⟨_, hh, rfl, rfl, rfl⟩
      · exact ⟨y, (far _ e).trans hq, rfl, rfl, rfl⟩
    · by_cases e : q = p
      · exact ⟨x, e.symm ▸ hk⟩
      · exact ⟨y, (far _ e).symm.trans hq⟩
    · have hq' := far q (fun e => by rw [e, hh] at hq; cases hq)
      exact ⟨y, hq'.symm.trans hq, rfl⟩
  have k : ∀ u, (∃ y, σ.kheap u = some (.tcb y) ∧ runnable y.tcbState = true) →
      ∃ y, σ'.kheap u = some (.tcb y) ∧ runnable y.tcbState = true := by
    rintro u ⟨y, hy, hr⟩
    by_cases e : u = p
    · subst u
      rw [hk] at hy
      cases hy
      exact ⟨_, hh, hr⟩
    · exact ⟨y, (far _ e).trans hy, hr⟩
  refine ⟨hS, ⟨fun d q u hu => k u (hrun.1 d q u hu), fun u hu => k u (hrun.2 u hu)⟩, ?_⟩
  intro u y hu hy hc
  have hy0 : σ.kheap u = some (.tcb y) := (far _ hu).symm.trans hy
  exact (hrd u y hu hy0 hc).step hS hy0

/-- The four words `set_fault … (.Timeout b)` stores. -/
def FaultWA (t b : U64) : Prop := b = tFaultA t ∨ b = tFw0A t ∨ b = tFw1A t ∨ b = tFw2A t

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem faultWords_wrA {T : Set U64} (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) (s : S) (badge : U64) :
    WritesIn st s (timeoutFaultWordsA st s t badge) (FaultWA t) := by
  have hta := hP t ht
  unfold timeoutFaultWordsA
  refine (((writesIn_wr (a_fault hta).1).trans (writesIn_wr (a_fw0 hta).1)).trans
    ((writesIn_wr (a_fw1 hta).1).trans (writesIn_wr (a_fw2 hta).1))).mono fun b hb => ?_
  rcases hb with (hb | hb) | (hb | hb)
  · exact Or.inl hb
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr hb))

theorem faultWA_eq {t b : U64} (hb : FaultWA t b) :
    ∃ K : U64, (K = 3376#u64 ∨ K = 3384#u64 ∨ K = 3392#u64 ∨ K = 3400#u64) ∧ b = wa t K := by
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

/-- A TCB word away from the four fault words is not one of them. -/
theorem not_faultWA {t u K : U64} (ht : TcbAddr t) (hu : TcbAddr u) (hK : K.val < 4096)
    (hK' : K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) : ¬ FaultWA t (wa u K) := by
  intro hb
  obtain ⟨K', hK2, e⟩ := faultWA_eq hb
  rcases hK2 with rfl | rfl | rfl | rfl <;>
    exact field_ne hu ht hK (by simp) (fun _ => by simp; omega) e

/-- The fault words are outside what `SchedSRA` reads. -/
theorem faultOffReadA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) {b : U64} (hb : FaultWA t b) :
    ¬ SReadA st Z m s σ b := by
  obtain ⟨K, hK, rfl⟩ := faultWA_eq hb
  have htA := H.core.tcbs t ht
  have hfit := htA.fits
  have hKv : 3376 ≤ K.val ∧ K.val ≤ 3400 := by rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp
  have hst : (wa t K).val = t.val + K.val := field_val htA (by omega)
  have hk := H.tcb_ks ht
  have hks : ∀ b : U64, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + ksSizeA → b ≠ wa t K := by
    intro b hb hb' e
    rw [e, hst] at hb hb'
    omega
  have glob : ∀ k : U64, k.val < 223488 → core.num.U64.wrapping_add (L.ksb s) k ≠ wa t K := by
    intro k ho
    have hfit := H.ksFit
    unfold ksSizeA at hfit
    have hv : (core.num.U64.wrapping_add (L.ksb s) k).val = (L.ksb s).val + k.val := by
      rw [wa_valm]
      omega
    exact hks _ (by rw [hv]; omega) (by unfold ksSizeA; rw [hv]; omega)
  intro hr
  rcases hr with ⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, k, hK', e⟩ | hf
  · obtain ⟨n, -, hn, hcs⟩ := H.csN
    have hc' := (hcs _).1 hc
    have hv := nodeAt_valSc H.ksFit (show c.val < 128 by omega) ho
    exact hks _ (by rw [hv]; omega) (by unfold ksSizeA; rw [hv]; omega) e.symm
  · exact glob _ (by simp) e.symm
  · exact glob _ (by simp) e.symm
  · rcases hK with rfl | rfl | rfl | rfl | rfl <;> rcases hK' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact field_ne htA (H.core.tcbs u hu) (by simp) (by simp) (fun _ => by simp) e
  · have hn := H.scp.th_out hf ((H.thT t).2 ht)
    simp only [ObjKindA.size] at hn
    omega

/-- `set_fault` of the timeout fault keeps `SchedSRB … t`. -/
theorem SchedSRB.faultTmoA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {t : U64}
    (H : SchedSRB st Z m κ s σ (specPtr t)) (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (badge : U64) (f : Option Fault) :
    SchedSRB st Z m κ (timeoutFaultWordsA st s t badge) (updK σ (specPtr t) (.tcb { x with tcbFault := f }))
      (specPtr t) := by
  obtain ⟨hS, hrun, hrd⟩ := faultStepExA hk f H.run H.rdEx
  exact H.stableExBA (faultWords_wrA (st := st) H.core.tcbs ht s badge) (fun _ hb => faultOffReadA H.toSchedSRN ht hb) hS
    hrun hrd

/-- `set_fault` of the timeout fault moves `EpStateRel` to the faulted TCB. -/
theorem EpStateRel.faultTmoA {T E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hP : EPlaced T E R Bf) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (badge : U64) :
    EpStateRel T E R Bf (L.mem (timeoutFaultWordsA st s t badge))
      (updK σ (specPtr t) (.tcb { x with tcbFault := some (.timeout badge.bv) })) := by
  have hta := hP.tcb t ht
  have w := faultWords_wrA (st := st) hP.tcb ht s badge
  have fw : ∀ b, FaultWA t b → TF t b := by
    rintro b (rfl | rfl | rfl | rfl)
    · exact (a_fault hta).2
    · exact (a_fw0 hta).2
    · exact (a_fw1 hta).2
    · exact (a_fw2 hta).2
  have keep : ∀ {K : U64}, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) →
      L.mem (timeoutFaultWordsA st s t badge) (wa t K) = L.mem s (wa t K) :=
    fun h1 h2 h3 => w.mem_eq (field_aligned hta h1 h2) (not_faultWA hta hta h1 h3)
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val hta hK
  have v0 : L.mem (timeoutFaultWordsA st s t badge) (tFaultA t) = 5#u64 := by
    unfold timeoutFaultWordsA
    rw [show faultA t = tFaultA t from rfl]
    rw [L.mem_wr_ne (a_fw2 hta).1 (a_fault hta).1 (by unfold tFw2A tFaultA; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_ne (a_fw1 hta).1 (a_fault hta).1 (by unfold tFw1A tFaultA; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_ne (a_fw0 hta).1 (a_fault hta).1 (by unfold tFw0A tFaultA; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_same (a_fault hta).1]
    unfold fl4_abi.consts.fault.Timeout; rfl
  have v1 : L.mem (timeoutFaultWordsA st s t badge) (tFw0A t) = badge := by
    unfold timeoutFaultWordsA
    rw [L.mem_wr_ne (a_fw2 hta).1 (a_fw0 hta).1 (by unfold tFw2A tFw0A; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_ne (a_fw1 hta).1 (a_fw0 hta).1 (by unfold tFw1A tFw0A; rw [hv _ (by simp), hv _ (by simp)]; simp),
      L.mem_wr_same (a_fw0 hta).1]
  have hxt := hR.at_tcb ht hk
  have hx : TcbRelE R (L.mem (timeoutFaultWordsA st s t badge)) t { x with tcbFault := some (.timeout badge.bv) } := by
    refine ⟨?_, fun e h => ?_, fun e d h => ?_, fun e r d h => ?_, fun r h => ?_, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stA_eq, keep (K := 3328#u64) (by simp) (by simp) (by simp), ← stA_eq]; exact hxt.st
    · rw [tBlockA, keep (K := 3336#u64) (by simp) (by simp) (by simp)]; exact hxt.blk e h
    · rw [tBadgeA, tFlagsA, keep (K := 3344#u64) (by simp) (by simp) (by simp),
        keep (K := 3352#u64) (by simp) (by simp) (by simp)]
      exact hxt.send e d h
    · rw [tReplyA, keep (K := 3360#u64) (by simp) (by simp) (by simp)]; exact hxt.recv e r d h
    · rw [tReplyA, keep (K := 3360#u64) (by simp) (by simp) (by simp)]; exact hxt.reply r h
    · rw [w.mem_eq (a_reg hta r).1 fun hb => ?_]
      · exact hxt.regs r
      · obtain ⟨K, hK, e⟩ := faultWA_eq hb
        have h1 := regA_val hta (regIdxA_lt r)
        have h2 := regIdxA_lt r
        rw [e, hv K (by rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp)] at h1
        rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp at h1 <;> omega
    · rw [prioA, keep (K := 3448#u64) (by simp) (by simp) (by simp)]; exact hxt.prio
    · rw [v0]; simp
    · rw [v0]; exact ⟨fun _ => ⟨badge.bv, rfl⟩, fun _ => rfl⟩
    · rw [tBoundA, keep (K := 3368#u64) (by simp) (by simp) (by simp)]; exact hxt.bound
    · unfold FaultRel
      rw [v0, v1]
      exact ⟨rfl, rfl⟩
  refine hR.upd_tcb hP ht _ (fun b hb hn => w.mem_eq hb fun h => hn.2 (fw b h)) (Or.inr ⟨?_, ?_⟩) hx
  · rw [stA_eq]; exact keep (K := 3328#u64) (by simp) (by simp) (by simp)
  · rw [tBlockA]; exact keep (K := 3336#u64) (by simp) (by simp) (by simp)

/-- A slot's words are not a TCB's fault words. -/
theorem slot_not_faultA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {t : U64} (hth : th t = some .tcb)
    (hta : TcbAddr t) {y b : U64} (hy : IsSlotA th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) :
    ¬ FaultWA t b := by
  intro hb
  have obj : ∃ p k, th p = some k ∧ p.val ≤ y.val ∧ y.val + 32 ≤ p.val + k.size ∧
      (k = .tcb → y.val + 32 ≤ p.val + 224) := by
    obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of hP hr (j := i) (by rw [cnode_size]; omega)
      exact ⟨p, k, hk, by omega, by omega, fun e => by rw [e, hr] at hk; cases hk⟩
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV hP ht hi
      have : i < 7 := hi
      exact ⟨p, k, hk, by omega, by omega, fun _ => by omega⟩
  obtain ⟨p, k, hk, p1, p2, pt⟩ := obj
  obtain ⟨K, hK, rfl⟩ := faultWA_eq hb
  have hbv : (wa t K).val = t.val + K.val := field_val hta (by rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hKv : 3376 ≤ K.val ∧ K.val ≤ 3400 := by rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp
  by_cases e : p = t
  · subst e
    rw [hth] at hk
    cases hk
    have := pt rfl
    omega
  · have := hP.apart p t k .tcb hk hth e
    have : ObjKindA.size .tcb = 4096 := rfl
    omega

end

section Spec

/-- **The spec's `handle_timeout` with a valid endpoint handler is the faulted `send_ipc`** (one outcome). -/
theorem fl4HandleTimeout_sendA (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    {σ σ' : State Unit} {t ep : ObjRef} {b badge : Word} {x : Tcb} {send recv grant grantReply : Bool}
    (hk : σ.kheap t = some (.tcb x))
    (hc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr t) σ =
      ({(.endpointCap ep b (rightsOfA send recv grant grantReply), σ)}, False))
    (hs : sendIpc (Z := Unit) true false b grant grantReply false t ep
      (updK σ t (.tcb { x with tcbFault := some (.timeout badge) })) = ({((), σ')}, False)) :
    fl4HandleTimeout (Z := Unit) t (.timeout badge) σ = ({((), σ')}, False) := by
  have valid : isValidTimeoutHandler (Z := Unit) t σ = ({(true, σ)}, False) := by
    unfold isValidTimeoutHandler
    rw [nd_pure_bindSc, nd_bind_oneSc hc]
    rfl
  unfold fl4HandleTimeout
  rw [nd_bind_oneSc valid, nd_bind_oneSc (assert_trueSc (show true = true from rfl) σ),
    nd_pure_bindSc, nd_bind_oneSc hc]
  have hg (d : Decidable (Rights.allowGrant ∈ rightsOfA send recv grant grantReply)) :
      @decide _ d = grant := by
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    rfl
  have hgr (d : Decidable (Rights.allowGrantReply ∈ rightsOfA send recv grant grantReply)) :
      @decide _ d = grantReply := by
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    rfl
  simp only [fl4SendFaultIpc, capEpBadge, capEpPtr, hg, hgr, nd_bind_assocSc]
  rw [nd_bind_oneSc (threadSet_eqSc _ hk), fl4SendIpc_eq_l4v hcap hconv]
  first
    | exact (nd_bind_oneSc hs _).trans rfl
    | exact (nd_bind_oneSc (show (sendIpc (Z := Unit) true false b grant grantReply false t ep >>=
          fun _ => (pure true : SMonad Unit Bool)) (updK σ t (.tcb { x with tcbFault := some (.timeout badge) })) =
          ({(true, σ')}, False) from (nd_bind_oneSc hs _).trans rfl) _).trans rfl

end Spec

section Main
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- `TmoFpA` (the timeout send's write set) is inside `IpcFpA`. -/
theorem tmoFpA_splitA {σ : State Unit} {s : S} (hP : TcbPlaced Z.T) {t e d b : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hd : d ∈ Z.T)
    (h : TmoFpA st Z m R Bf σ s t e d b) : IpcFpA st Z E R Bf m σ s b := by
  have tw : ∀ u ∈ Z.T, ∀ c : U64, Aligned c ∧ TF u c → TWOffN (c.val - u.val) → IpcFpA st Z E R Bf m σ s c :=
    fun u hu c h w => Or.inl (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl ⟨h.2.1, w⟩⟩)))
  have stw : ∀ u ∈ Z.T, IpcFpA st Z E R Bf m σ s (stA u) := fun u hu => by
    refine tw u hu _ (a_st (hP u hu)) ?_
    rw [val_st (hP u hu), Nat.add_sub_cancel_left]; unfold TWOffN; simp
  rcases h with (h | ⟨r, hr, h⟩ | ⟨-, h⟩ | h | h) | h
  · rcases h with h | ⟨w, hw, -, h⟩ | ⟨r, h⟩ | h
    · exact Or.inl (Or.inl ⟨e, he, h⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inr h⟩)))
    · have hv := regA_val (hP d hd) (regIdxA_lt r)
      have := regIdxA_lt r
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨d, hd, Or.inl ⟨by omega, ?_⟩⟩)))
      unfold TWOffN; omega
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inl (Or.inr (Or.inl ⟨r, hr, by rw [h, Endp.rTcbA_val]⟩))
  · rw [h]; exact stw t ht
  · rw [h]; exact stw d hd
  · exact Or.inr h
  · rw [h]
    refine tw t ht _ (a_reply (hP t ht)) ?_
    rw [val_reply (hP t ht), Nat.add_sub_cancel_left]; unfold TWOffN; simp

set_option maxHeartbeats 2000000 in
/-- **`handle_timeout` of the current thread after the charge head** (module docstring): the handler endpoint `ep`
has the receiver `d` waiting; the timeout sender `t` (excepted from `released_ipc_queues`, `H`) is blocked by the
send (reply push or `Inactive`), so `SchedSRA` (in `YieldQueueRelA`) holds after.

[P] `hmax`, `htu`, `hconv`. -/
theorem handle_timeout_recvBA {s : S} {σ : State Unit} (a : A)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hM : McpRelA Z.T m (L.mem s) σ)
    (hY : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt) (hD : DonA σ (specPtr t) xt)
    {slot ep hb : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint ep hb sd rv g gr))
    (hgc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ =
      ({(.endpointCap (specPtr ep) hb.bv (rightsOfA sd rv g gr), σ)}, False))
    (he : ep ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (hni : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) (hsc0 : L.mem s (scA t) ≠ 0#u64)
    (hsc : xt.tcbSchedContext = some (specPtr (L.mem s (scA t)))) {y : SchedContext} {n : Nat}
    (hky : σ.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n)) (badge : U64) :
    faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r => r.2 = a ∧ ∃ τ,
      fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ = ({((), τ)}, False) ∧
      sendIpc (Z := Unit) true false hb.bv g gr false (specPtr t) (specPtr ep)
        (updK σ (specPtr t) (.tcb { xt with tcbFault := some (.timeout badge.bv) })) = ({((), τ)}, False) ∧
      (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ) ∧
      EpStateRel Z.T E R Bf (L.mem r.1) τ ∧
      WritesIn st s r.1 (fun b => FaultWA t b ∨ TmoFpA st Z m R Bf σ s t ep d b) ∧ SSzA σ τ ⦄ := by
  have hta := PE.tcb t ht
  have hth : Z.th t = some .tcb := (H.thT t).2 ht
  have w1 := faultWords_wrA (st := st) PE.tcb ht s badge
  let x1 : Tcb := { xt with tcbFault := some (.timeout badge.bv) }
  let σ1 := updK σ (specPtr t) (.tcb x1)
  have keep1 : ∀ b, Aligned b → ¬ FaultWA t b → L.mem (timeoutFaultWordsA st s t badge) b = L.mem s b :=
    fun b hb hn => w1.mem_eq hb hn
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) →
      L.mem (timeoutFaultWordsA st s t badge) (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 h3 => keep1 _ (field_aligned (PE.tcb u hu) h1 h2) (not_faultWA hta (PE.tcb u hu) h1 h3)
  have far : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p hp => by simp [σ1, hp]
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1]
  have hdt : specPtr d ≠ specPtr t := by
    obtain ⟨-, xs, hxs0, hq, -, hB⟩ := HE.at_ep he hk
    obtain ⟨d', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
    simp only [List.map_cons, List.cons.injEq] at hq
    have hdd : d = d' := specPtr_inj hq.1
    subst hdd
    have hd3 : (L.mem s (stA d)).val = 3 := (hB d (by simp)).1
    intro e
    have e' : d = t := specPtr_inj e
    subst e'
    exact (runnable_codeA hRun.1).1 ((HE.at_tcb ht hkt).st.symm.trans hd3)
  -- `set_fault`
  have H1 : SchedSRB st Z m κ (timeoutFaultWordsA st s t badge) σ1 (specPtr t) := SchedSRB.faultTmoA H ht hkt badge _
  have HE1 : EpStateRel Z.T E R Bf (L.mem (timeoutFaultWordsA st s t badge)) σ1 := EpStateRel.faultTmoA HE PE ht hkt badge
  have capK : ∀ y, IsSlotA Z.th y →
      capAtA (L.mem (timeoutFaultWordsA st s t badge)) y = capAtA (L.mem s) y := by
    intro y hy
    obtain ⟨h32, hfit⟩ := IsSlotA.al32 hPl hy
    have al : Aligned y := by unfold Aligned; omega
    have v8 : (wa y 8#u64).val = y.val + 8 := by
      rw [wa_valm]
      have h8 : (8#u64 : U64).val = 8 := by simp
      omega
    unfold capAtA
    rw [keep1 y al (slot_not_faultA hPl hth hta hy (le_refl _) (by omega)),
      keep1 _ (wa_al al (by simp)) (slot_not_faultA hPl hth hta hy (by rw [v8]; omega) (by rw [v8]; omega))]
  have hSt1 : StateRelA Z.th (L.mem (timeoutFaultWordsA st s t badge)) σ1 := by
    have h := hSt.congrA (mem' := L.mem (timeoutFaultWordsA st s t badge)) fun y hy => capK y (slotW_isSlot hPl hy)
    refine ⟨fun p r hp => ?_, fun u hu => ?_⟩
    · obtain ⟨cs, h1, h2, h3⟩ := h.cnode p r hp
      have hne : specPtr p ≠ specPtr t := fun e => by rw [e, hkt] at h1; cases h1
      exact ⟨cs, by rw [far _ hne]; exact h1, h2, h3⟩
    · obtain ⟨x0, h1, h2⟩ := h.tcb u hu
      by_cases e : specPtr u = specPtr t
      · rw [e, hkt] at h1
        cases h1
        exact ⟨x1, by rw [e]; exact hkt1, h2⟩
      · exact ⟨x0, by rw [far _ e]; exact h1, h2⟩
  have hV1 : SlotsValidA Z.th (L.mem (timeoutFaultWordsA st s t badge)) := fun y hy => by
    rw [capK y hy]; exact hV y hy
  have hC1 : BufCover st Z.T Bf (timeoutFaultWordsA st s t badge) σ1 :=
    BufCover.frameK hC (fun u hu => by rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp))
      (fun u hu => by
        show capAtA (L.mem (timeoutFaultWordsA st s t badge)) (sbWordA u) = capAtA (L.mem s) (sbWordA u)
        unfold capAtA
        rw [sbWordA8_eq, sbWordA_eq, tw u hu (64#u64) (by simp) (by simp) (by simp),
          tw u hu (72#u64) (by simp) (by simp) (by simp)])
      (fun u hu => let ⟨x, hx, _⟩ := HE.tcb u hu; ⟨x, hx⟩)
      (fun p x hx => by
        by_cases e : p = specPtr t
        · rw [e, hkt] at hx
          cases hx
          exact ⟨x1, by rw [e]; exact hkt1, rfl, rfl⟩
        · exact ⟨x, by rw [far _ e]; exact hx, rfl, rfl⟩)
  have hN1 : BufNativeA Z.T (L.mem (timeoutFaultWordsA st s t badge)) :=
    hNative.writesIn PE.tcb w1 fun u hu K hK =>
      not_faultWA hta (PE.tcb u hu) (by rcases hK with rfl | rfl | rfl <;> simp) (by rcases hK with rfl | rfl | rfl <;> simp)
  have hk1 : σ1.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q))) := by
    rw [far _ (fun e => by rw [e, hkt] at hk; cases hk)]; exact hk
  have hkd1 : σ1.kheap (specPtr d) = some (.tcb xd) := by rw [far _ hdt]; exact hkd
  have hu1 : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1 :=
    fun rp hrp k hk' => inUserFrame_updK hkt (fun _ h => by cases h) _ (hu rp hrp k hk')
  have hrep1 : RepOKA σ1 (specPtr d) := by
    intro x hx e0 r dd hst
    rw [far _ hdt] at hx
    obtain ⟨xr, hkr, hbk⟩ := hrep x hx e0 r dd hst
    exact ⟨xr, by rw [far _ (fun e => by rw [e, hkt] at hkr; cases hkr)]; exact hkr, hbk⟩
  have hon1 : L.mem (timeoutFaultWordsA st s t badge) (affA d) = L.cpu (timeoutFaultWordsA st s t badge) := by
    rw [show affA d = wa d 3520#u64 from rfl, tw d hd _ (by simp) (by simp) (by simp), w1.2.1]
    exact hon
  have hscw : L.mem (timeoutFaultWordsA st s t badge) (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact tw t ht _ (by simp) (by simp) (by simp)
  have hky1 : σ1.kheap (specPtr (L.mem (timeoutFaultWordsA st s t badge) (scA t))) =
      some (.schedContext y n) := by
    rw [hscw, far _ (fun e => by rw [e, hkt] at hky; cases hky)]; exact hky
  have hD1 : DonA σ1 (specPtr t) x1 := fun sc hs =>
    ⟨(hD sc hs).1, fun y' k hy' => (hD sc hs).2 y' k (by
      have hne : sc ≠ specPtr t := fun e => by rw [e, hkt1] at hy'; cases hy'
      rwa [far _ hne] at hy')⟩
  have hz1 : SSzA σ σ1 := ssz_updK_tcb σ _ _
  -- the program
  unfold faults.handle_timeout faults.send_fault_ipc
  simp only [hslot, bind_ok, hcap, setTimeoutFault_exactA, uncurry_apply_pair, Std.bind_assoc]
  refine WP.spec_bind (send_ipc_recv_tmoBA (ar := ar) a P PE HE1 hPl hSt1 hC1 hN1 hoff hmax htu H1 ht hkt1
    (show SndRunA σ1 (specPtr t) x1 from hRun) he hk1 hd hkd1 hu1 hrep1 hon1 hb g gr true
    (show x1.tcbFault = some (.timeout badge.bv) from rfl) hni (by rw [hscw]; exact hsc0)
    (by rw [hscw]; exact hsc) hky1) ?_
  rintro ⟨s', a'⟩ ⟨ha, τ, hsp, HE', ⟨Q', R', H'⟩, hw⟩
  simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
  -- the write set
  have wall0 : WritesIn st s s' (fun b => FaultWA t b ∨ TmoFpA st Z m R Bf σ s t ep d b) :=
    (w1.trans hw).mono fun b h => h.elim Or.inl fun h => Or.inr (by
      rcases h with ((h1 | ⟨w, hw', hb', hl⟩ | h3 | h4) | h5 | h6 | h7 | h8) | h9
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨w, hw',
          (tw w hw' (3336#u64) (by simp) (by simp) (by simp)).symm.trans hb', hl⟩)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h4))))
      · exact Or.inl (Or.inr (Or.inl h5))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h6)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz1 w1.1 h8)))))
      · exact Or.inr h9)
  have wall : WritesIn st s s' (fun b => FaultWA t b ∨ IpcFpA st Z E R Bf m σ s b) :=
    wall0.mono fun b h => h.imp id (tmoFpA_splitA PE.tcb ht he hd)
  -- the spec keeps
  have hmem : ((), τ) ∈ (sendIpc (Z := Unit) true false hb.bv g gr false (specPtr t) (specPtr ep) σ1).1 := by
    rw [hsp]; exact Set.mem_singleton _
  have K : SIKA (specPtr ep) (fun _ => True) (fun _ => True) false σ1 τ :=
    sendIpc_recv_sikFA (i := specPtr ep) (M := fun _ => True) (N := fun _ => True) hPl
      (timeoutFaultWordsA st s t badge) hSt1 hV1 ((H.thT d).2 hd) hk1 hkt1 hkd1 hal true false hb.bv g gr false
      (Or.inr ⟨_, rfl⟩) trivial trivial trivial (fun e => by rw [e, hk] at hkt; cases hkt)
      (fun e => by rw [e, hk] at hkd; cases hkd) hD1 (fun h => by cases h) (fun _ => rfl) _ hmem
  have KI := K.ipcKeep
  have htcb : ∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
      ∃ x', τ.kheap (specPtr u) = some (.tcb x') ∧ x'.tcbMcpriority = x.tcbMcpriority ∧
        x'.tcbYieldTo = x.tcbYieldTo ∧ x'.tcbFlags = x.tcbFlags := by
    intro u _ x hx
    by_cases e : specPtr u = specPtr t
    · rw [e, hkt] at hx
      cases hx
      obtain ⟨y', hy', -, -, -, m2, y2, f2⟩ := KI.tcb _ _ hkt1
      exact ⟨y', by rw [e]; exact hy', m2, y2, f2⟩
    · obtain ⟨y', hy', -, -, -, m2, y2, f2⟩ := KI.tcb _ _ (show σ1.kheap (specPtr u) = some (.tcb x) by
        rw [far _ e]; exact hx)
      exact ⟨y', hy', m2, y2, f2⟩
  have hscY : ∀ c ∈ Z.C, ∃ y n y', σ.kheap (scNameA m c) = some (.schedContext y n) ∧
      τ.kheap (scNameA m c) = some (.schedContext y' n) ∧ y'.scYieldFrom = y.scYieldFrom := by
    intro c hc
    obtain ⟨y0, n0, hy0, -⟩ := H.scr.sc c hc
    have hne : scNameA m c ≠ specPtr t := fun e => by rw [e, hkt] at hy0; cases hy0
    obtain ⟨y', hy', hs'⟩ := K.scF (show σ1.kheap (scNameA m c) = some (.schedContext y0 n0) by
      rw [far _ hne]; exact hy0)
    exact ⟨y0, n0, y', hy0, hy', hs'.yf⟩
  have wk : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3456#u64) → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    have hua := PE.tcb u hu
    have hK1 : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> simp
    refine wall.mem_eq (field_aligned hua hK1 (by rcases hK with rfl | rfl | rfl <;> simp)) ?_
    rintro (c | c)
    · exact not_faultWA hta hua hK1 (by rcases hK with rfl | rfl | rfl <;> simp) c
    · unfold IpcFpA at c
      rcases c with c | c
      · exact not_ew_offA PE hu hK1 (by rcases hK with rfl | rfl | rfl <;> (unfold TWOffN; simp))
          (by rcases hK with rfl | rfl | rfl <;> simp) (by rcases hK with rfl | rfl | rfl <;> simp) c
      · rcases hK with rfl | rfl | rfl
        · exact yieldTcbNotMWrA H.toSchedSRN hu (by simp) c
        · exact yieldTcbNotMWrA H.toSchedSRN hu (by simp) c
        · exact yieldFlagsNotMWrA H.toSchedSRN hu c
  obtain ⟨Mc, Yl⟩ := yieldFrameA hM hY (fun u hu => ⟨wk u hu _ (Or.inl rfl), wk u hu _ (Or.inr (Or.inr rfl))⟩) (fun u hu => wk u hu _ (Or.inr (Or.inl rfl)))
    htcb hscY
  have hzτ : SSzA σ1 τ := fun p x k hp => let ⟨x0, h0, _⟩ := K.scB hp; ⟨x0, h0⟩
  have hcapT : fl4MaxConsumedTicks = maxTicksToUs :=
    (show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans hmax.symm
  exact ⟨ha, τ, fl4HandleTimeout_sendA hcapT hconv hkt hgc hsp,
    hsp, ⟨Q', R', H', fun u hu x hx => (HE'.at_tcb hu hx).st, Mc, Yl⟩, HE', wall0, hz1.trans hzτ⟩

end Main

end

end Fl4ProofsA64.P3
