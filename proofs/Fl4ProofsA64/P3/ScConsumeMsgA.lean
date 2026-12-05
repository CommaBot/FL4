/-
P3 (AArch64): the Consumed scheduler-context invocation with a call reply.
The single result word goes in the first message register, so the concrete
reply frame has three caller-register words and no IPC-buffer writes.
-/
import Fl4ProofsA64.P3.ScConsumeOpA
import Fl4ProofsA64.P3.ScInvokeTopA
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P1.QueueFinal
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- The aligned words written by a one-word AArch64 call reply. -/
def ScConsumedRegsA (t b : U64) : Prop :=
  b = wa t 256#u64 ∨ b = wa t 264#u64 ∨ b = wa t 272#u64

theorem tcbLowOffA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {t K : U64}
    (ht : t ∈ Z.T) (hK : K.val ≤ 3328) :
    ((wa t K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa t K).val) ∧
      ¬ SReadA st Z m s σ (wa t K) := by
  have htA := H.core.tcbs t ht
  have hfit := htA.fits
  have haddr := field_val htA (show K.val < 4096 by omega)
  have hks := H.tcb_ks ht
  have hks' : (wa t K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa t K).val := by
    rw [haddr]; omega
  have glob : ∀ k : U64, k.val < ksSizeA → wa (L.ksb s) k ≠ wa t K := by
    intro k hk eq
    have hfit := H.ksFit
    have hval : (wa (L.ksb s) k).val = (L.ksb s).val + k.val := by rw [wa_valm]; omega
    rw [← eq, hval] at hks'
    omega
  exact ⟨hks', fun h => by
    rcases h with ⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, k, hk, e⟩ | h
    · have hin := H.node_in hc ho
      rw [← e] at hin
      omega
    · exact glob _ (by simp [ksSizeA]) e.symm
    · exact glob _ (by simp [ksSizeA]) e.symm
    · have hne : K.val ≠ k.val := by
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      exact field_ne htA (H.core.tcbs u hu) (by omega)
        (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (fun _ => hne) e
    · have hn := H.scp.th_out h ((H.thT t).2 ht)
      simp only [ObjKindA.size] at hn
      rw [haddr] at hn
      omega⟩

theorem setRegEqA (s : S) {t r K v : U64} (ht : TcbAddr t)
    (hK : K.val = 256 + 8 * r.val) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => s' = L.wr s (wa t K) v ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.wrK s t r v ht hr) fun _ ⟨k, hk, e⟩ => by
    rw [e, show k = K from UScalar.eq_of_val_eq (hk.trans hK.symm)]

theorem setRegFrameA (s : S) {t r K v : U64} (ht : TcbAddr t)
    (hK : K.val = 256 + 8 * r.val) (hr : r.val < 384) (ha : Aligned (wa t K)) :
    obj.Tcb.set_reg st t s r v ⦃ s' => WritesIn st s s' (· = wa t K) ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.wrK s t r v ht hr) fun _ ⟨k, hk, e⟩ => by
    have eq : k = K := UScalar.eq_of_val_eq (hk.trans hK.symm)
    rw [e, eq]
    exact writesIn_wr ha

private theorem consumedRegsKeepA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ)
    {t : U64} (ht : t ∈ Z.T) (w : WritesIn st s s' (ScConsumedRegsA t)) :
    SchedSRA st Z m κ s' σ ∧ StEqA Z.T (L.mem s') σ := by
  have hS : SStepA σ σ := ⟨SFixA.refl _, rfl, rfl, rfl, fun _ _ _ _ => rfl,
    fun _ x hx => ⟨x, hx, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl,
    fun _ x hx => ⟨x, hx⟩, fun _ x hx => ⟨x, hx, rfl⟩⟩
  refine ⟨H.stableR w ?_ hS H.run H.rd, ?_⟩
  · rintro b (rfl | rfl | rfl) <;> exact (tcbLowOffA H.toSchedSRN ht (by simp)).2
  · intro u hu x hx
    have ha : Aligned (stA u) := by
      rw [stA_eq]
      exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
    rw [w.mem_eq ha]
    · exact hs u hu x hx
    · unfold ScConsumedRegsA
      rw [stA_eq]
      rintro (h | h | h) <;>
        exact field_ne (H.core.tcbs u hu) (H.core.tcbs t ht) (by simp) (by simp) (fun _ => by simp) h

private theorem consumedStEqA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ σ' : State Unit} (H : SchedSRA st Z m κ s σ)
    (hs : StEqA Z.T (L.mem s) σ) (F : MFrA (st := st) Z m s s' σ σ') :
    StEqA Z.T (L.mem s') σ' := by
  intro u hu y hy
  obtain ⟨x, hx, -⟩ := H.sch.tcb u hu
  obtain ⟨x', hx', o, he⟩ := F.keep.tcb _ _ hx
  rw [hy] at hx'
  cases hx'
  have hT := H.core.tcbs u hu
  have hK := tcbLowOffA (K := 3328#u64) H.toSchedSRN hu (by simp)
  simp only [← stA_eq] at hK
  have hal : Aligned (stA u) := by rw [stA_eq]; exact field_aligned hT (by simp) (by simp)
  have hoff : ¬ MWrA (st := st) Z m σ s (stA u) := by
    refine not_mwrA (fun h => hK.2 (Or.inr (Or.inr (Or.inr (Or.inr h))))) ?_ hK.1
    intro v hv
    have ht := H.core.tcbs v hv
    rw [stA_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact field_ne hT ht (K2 := 3464#u64) (by simp) (by simp) (fun _ => by simp)
    · exact field_ne hT ht (K2 := 3480#u64) (by simp) (by simp) (fun _ => by simp)
    · exact field_ne hT ht (K2 := 3488#u64) (by simp) (by simp) (fun _ => by simp)
    · exact field_ne hT ht (K2 := 3592#u64) (by simp) (by simp) (fun _ => by simp)
  rw [F.wr.mem_eq hal hoff, he]
  exact hs u hu x hx

/-- Relate the SC update and its single returned time word. The additional
concrete writes for a call are restricted to the caller's X0, X1 and X2. -/
theorem sc_consumed_msg_frameWithA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (a : A) {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (call : Bool)
    (cap : Ticks) (toUs : Ticks → Word64) (hmax : cap = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = toUs v.bv ⦄) :
    schedcontext.set_consumed st ar s a sc t call ⦃ s' => ∃ (tm : Ticks) (σ' : State Unit),
      returnConsumedWith (Z := Unit) cap toUs (scNameA m sc) σ =
        ({(wordsFromTime tm, σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧ SSzA σ σ' ∧
      (∀ u x, σ.kheap (specPtr u) = some (.tcb x) → σ'.kheap (specPtr u) = some (.tcb x)) ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ (call = true ∧ ScConsumedRegsA t b)) ∧
      (call = true → L.mem s' (wa t 256#u64) = 0#u64 ∧
        (L.mem s' (wa t 264#u64)).bv = messageInfoToData ⟨natToLen 1, 0, 0, 0⟩ ∧
        (L.mem s' (wa t 272#u64)).bv = ucast 64 tm) ⦄ := by
  unfold schedcontext.set_consumed
  refine WP.spec_bind (updateConsumedWith_refinesA H a hc cap toUs hmax htu) ?_
  rintro ⟨time, s1⟩ ⟨xs, n, v, hks, hc', -, hw, H1⟩
  let σ1 := updKSc σ (scNameA m sc) (.schedContext { xs with scConsumed := v.bv } n)
  have hkeep : ∀ q o, σ.kheap q = some o → (∀ x k, o ≠ .schedContext x k) → σ1.kheap q = some o := by
    intro q o hq hno
    have hne : q ≠ scNameA m sc := fun e => by rw [e, hks] at hq; exact hno _ _ (Option.some.inj hq).symm
    rw [show σ1.kheap = _ from updKSc_kheap _ _ _, Function.update_of_ne hne]
    exact hq
  have F : MFrA (st := st) Z m s s1 σ σ1 :=
    MFrA.ofParts (hw.mono fun _ h => mwr_scObj hc hks h) (SKeepA.of_obj hkeep) (SSzA.of_upd hks (updKSc_kheap _ _ _))
  have hi : returnConsumedWith (Z := Unit) cap toUs (scNameA m sc) σ =
      ({(wordsFromTime time.bv, σ1)}, False) := by
    unfold returnConsumedWith
    rw [nd_bind_oneSc hc']
    rfl
  have hs1 := consumedStEqA H hst F
  have hk : ∀ u x, σ.kheap (specPtr u) = some (.tcb x) → σ1.kheap (specPtr u) = some (.tcb x) :=
    fun u x h => hkeep (specPtr u) (.tcb x) h (fun _ _ e => by cases e)
  try simp only [WP.uncurry'_pair]
  split
  · rename_i hcall
    refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s1 true t L.total) fun buf _ => ?_
    have htA := H.core.tcbs t ht
    have hal : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 → Aligned (wa t k) :=
      fun _ hk ha => field_aligned htA hk ha
    refine WP.spec_bind (setRegEqA (K := 256#u64) s1 htA
      (by simp [layout.reg.BADGE, layout.reg.X0]) (by simp [layout.reg.BADGE, layout.reg.X0])) fun s2 e0 => ?_
    have w0 : WritesIn st s1 s2 (· = wa t 256#u64) := by
      rw [e0]; exact writesIn_wr (hal _ (by simp) (by simp))
    unfold msg.set_mr
    simp only [show (0#u64 < msg.N_MSG_REGISTERS) = True from by simp [msg.N_MSG_REGISTERS],
      if_true, msg.msg_register, Aeneas.Std.bind_ok]
    refine WP.spec_bind (Pₘ := fun r : U64 × S => r.1 = core.num.U64.wrapping_add 0#u64 1#u64 ∧
      r.2 = L.wr s2 (wa t 272#u64) time) ?_ ?_
    · refine WP.spec_bind (setRegEqA (K := 272#u64) s2 htA
          (by simp [layout.reg.X2]) (by simp [layout.reg.X2])) fun s3 e2 => ?_
      simp only [lift, Aeneas.Std.bind_ok, WP.spec_ok]
      exact ⟨trivial, e2⟩
    rintro ⟨len, s3⟩ ⟨elen, e2⟩
    try simp only [WP.uncurry'_pair]
    dsimp only at elen e2
    have w2 : WritesIn st s2 s3 (· = wa t 272#u64) := by
      rw [e2]; exact writesIn_wr (hal _ (by simp) (by simp))
    unfold msginfo.MessageInfo.new msg.set_msg_info
    simp only [Aeneas.Std.bind_ok]
    have hlen : len.val = 1 := by rw [elen]; rfl
    refine WP.spec_bind (Endp.to_word_specA 0#u64 len (by omega)) fun w hw => ?_
    refine WP.spec_mono (setRegEqA (K := 264#u64) s3 htA
      (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s4 e1 => ?_
    have w1 : WritesIn st s3 s4 (· = wa t 264#u64) := by
      rw [e1]; exact writesIn_wr (hal _ (by simp) (by simp))
    have wr : WritesIn st s1 s4 (ScConsumedRegsA t) :=
      (w0.trans (w2.trans w1)).mono fun _ h => by
        rcases h with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inl e)
    obtain ⟨H4, hst4⟩ := consumedRegsKeepA H1 hs1 ht wr
    have a256 : Aligned (wa t 256#u64) := hal _ (by simp) (by simp)
    have a264 : Aligned (wa t 264#u64) := hal _ (by simp) (by simp)
    have a272 : Aligned (wa t 272#u64) := hal _ (by simp) (by simp)
    have ne : ∀ i j : U64, i.val < 4096 → j.val < 4096 → i.val ≠ j.val → wa t i ≠ wa t j := fun i j hi' hj h e => by
      have := congrArg UScalar.val e
      rw [tcb_wadd_val htA hi', tcb_wadd_val htA hj] at this
      omega
    have v256 : L.mem s4 (wa t 256#u64) = 0#u64 := by
      rw [w1.mem_eq a256 (ne _ _ (by simp) (by simp) (by simp)),
        w2.mem_eq a256 (ne _ _ (by simp) (by simp) (by simp)), e0]
      exact L.mem_wr_same a256
    have v272 : L.mem s4 (wa t 272#u64) = time := by
      rw [w1.mem_eq a272 (ne _ _ (by simp) (by simp) (by simp)), e2]
      exact L.mem_wr_same a272
    have v264 : L.mem s4 (wa t 264#u64) = w := by
      rw [e1]; exact L.mem_wr_same a264
    refine ⟨time.bv, σ1, hi, H4, hst4, F.sz, hk,
      (F.wr.trans wr).mono fun _ h => h.imp id (fun e => ⟨hcall, e⟩), fun _ => ⟨v256, ?_, ?_⟩⟩
    · have e1' : len.bv = natToLen 1 := by
        rw [show len = 1#u64 from UScalar.eq_of_val_eq (by rw [hlen]; rfl)]; rfl
      have z0 : (0#u64 : U64).bv &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits = 0 := by
        rw [show (0#u64 : U64).bv = 0#64 from rfl, BitVec.zero_and]; rfl
      rw [v264, hw, e1', z0]
    · rw [v272]
      exact (BitVec.setWidth_eq _).symm
  · rename_i hcall
    exact (WP.spec_ok _).2 ⟨time.bv, σ1, hi, H1, hs1, F.sz, hk, F.wr.mono fun _ h => Or.inl h,
      fun h => absurd h hcall⟩

/-- The legacy Consumed invocation uses the port's cap and conversion. -/
theorem sc_consumed_msg_frameA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (a : A) {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (call : Bool)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    schedcontext.set_consumed st ar s a sc t call ⦃ s' => ∃ (tm : Ticks) (σ' : State Unit),
      invokeSchedContext (Z := Unit) (.invokeSchedContextConsumed (scNameA m sc)) σ =
        ({(wordsFromTime tm, σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧ SSzA σ σ' ∧
      (∀ u x, σ.kheap (specPtr u) = some (.tcb x) → σ'.kheap (specPtr u) = some (.tcb x)) ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ (call = true ∧ ScConsumedRegsA t b)) ⦄ := by
  refine WP.spec_mono (sc_consumed_msg_frameWithA H hst a hc ht call _ _ hmax htu) ?_
  rintro s' ⟨tm, τ, he, hs, hSt, sz, k, w, _⟩
  rw [returnConsumedWith_eq_l4v] at he
  refine ⟨tm, τ, ?_, hs, hSt, sz, k, w⟩
  change returnConsumed (Z := Unit) (scNameA m sc) σ = _
  exact he

/-- The concrete Consumed call, from the initial stall through Restart,
SC consumption and the caller's Running transition. -/
theorem sc_decode_consumed_callA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {a a1 : A} {sc target ct : U64} (hc : sc ∈ Z.C) (hct : ct ∈ Z.T)
    {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a1 v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (ht : obj.Sc.tcb st sc s = ok target)
    (he : (if target != 0#u64 then smp.remote_tcb_stall st ar s a target else ok (s, a)) = ok (s1, a1))
    (hq : target != 0#u64 → smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hcur : sched.cur_thread st s1 = ok ct)
    (call : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize) {label : Data}
    (hl : genInvocationType label = .schedContextConsumed) (caps : List Cap) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextConsumed sc call extra ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a1 ∧ ∃ tm σ2 σ3 σ4,
        (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) caps).run σ =
          ({(.ok (.invokeSchedContextConsumed (scNameA m sc)), σ)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ2)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextConsumed (scNameA m sc)) σ2 =
          ({(wordsFromTime tm, σ3)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .running σ3 = ({((), σ4)}, False) ∧
        SchedSRA st Z m κ r.2.1 σ4 ∧ StEqA Z.T (L.mem r.2.1) σ4 ∧
        WritesIn st s r.2.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct ∨
          (call = true ∧ ScConsumedRegsA ct b)) ⦄ := by
  obtain ⟨H1, hs1, F0⟩ := sc_stall_entryA hA H hst he hq
  rw [sc_decode_consumed_eqA, ht, bind_ok, he, bind_ok]
  change (do
    let c ← sched.cur_thread st s1
    let s2 ← sched.set_thread_state st s1 c sched.TS_RESTART
    let s3 ← schedcontext.set_consumed st ar s2 a1 sc c call
    let s4 ← sched.set_thread_state st s3 c sched.TS_RUNNING
    ok (core.result.Result.Ok (), s4, a1)) ⦃ _ => _ ⦄
  rw [hcur, bind_ok]
  have hvr : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  have hvn : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA H1 hs1 hct hkc hr (ts := .restart) rfl hvr) ?_
  rintro s2 ⟨σ2, hR, H2, hs2, hk2, w1⟩
  have hkc2 : σ2.kheap (specPtr ct) = some (.tcb { xc with tcbState := .restart }) := by
    rw [hk2, updKSc_kheap, Function.update_self]
  have hsz2 : SSzA σ σ2 := by
    intro p x n h
    rw [hk2, updKSc_kheap] at h
    by_cases eq : p = specPtr ct
    · rw [eq, Function.update_self] at h
      cases h
    · rw [Function.update_of_ne eq] at h
      exact ⟨x, h⟩
  refine WP.spec_bind (sc_consumed_msg_frameA (ar := ar) H2 hs2 a1 hc hct call hmax htu) ?_
  rintro s3 ⟨tm, σ3, hI, H3, hs3, hsz3, hkeep, w2⟩
  refine WP.spec_bind
    (sc_set_runnable_stateA H3 hs3 hct (hkeep ct _ hkc2) rfl (ts := .running) rfl hvn) ?_
  rintro s4 ⟨σ4, hN, H4, hs4, -, w3⟩
  refine (WP.spec_ok _).2 ⟨rfl, rfl, tm, σ2, σ3, σ4, decodeSchedContextConsumed_eqA hl caps,
    hR, hI, hN, H4, hs4, ?_⟩
  have w02 := F0.wr.trans w1
  have w03 := w02.trans w2
  refine (w03.trans w3).mono fun b h => ?_
  rcases h with ((h | h | e) | h | e) | h | e
  · exact Or.inl h
  · exact Or.inl (Or.inr (swr_ksb rfl F0.wr.1 h))
  · exact Or.inr (Or.inl e)
  · exact Or.inl (mwr_back rfl rfl hsz2 w02.1 h)
  · exact Or.inr (Or.inr e)
  · exact Or.inl (Or.inr (swr_ksb rfl w03.1 h))
  · exact Or.inr (Or.inl e)

end

end
end Fl4ProofsA64.P3.Sched
