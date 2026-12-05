/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the nested timeout send of a Reply, no receiver waiting** on the handler
endpoint, at the record: the sibling of `Stage3ReplyTmoRecvA` (the woken caller `t` blocks on the endpoint).

* `handle_timeout_blockXA`: `handle_timeout_blockBA` with the faulted TCB and state as opaque names.
* **`JStage3A.replyTmoBlkA`**: the record at the reached state, given its P1 parts (`ReplyTmoOutA`), by
  `JStage3A.of_ipcStepUXSA`.

Named premises: [P] `hmax`, `hconv`. Case selectors: the handler cap (`hslot`, `hcap`, `hgc`, `he`) and an idle or
sending endpoint (`hk`, `hc`). Inputs from the arm: `M` (the mid state), `wk`. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyTmoRecvA
import Fl4ProofsA64.P3.Stage3KEntrySendBlkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- `handle_timeout_blockBA` with the faulted TCB and state named. -/
theorem handle_timeout_blockXA {s : S} {σ : State Unit} (a : A)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv) (hconv : Fl4TicksToUsLegacyAgree)
    {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hM : McpRelA Z.T m (L.mem s) σ)
    (hY : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {slot ep hb : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint ep hb sd rv g gr))
    (hgc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ =
      ({(.endpointCap (specPtr ep) hb.bv (rightsOfA sd rv g gr), σ)}, False))
    (he : ep ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr ep) = some (.endpoint x)) (hc : CanBlockA false x)
    (hs : PrioSortedA σ x.epQueue) (badge : U64) :
    faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r => r.2 = a ∧ ∃ (x1 : Tcb) (σf τ : State Unit),
      x1 = { xt with tcbFault := some (.timeout badge.bv) } ∧ σf = updK σ (specPtr t) (.tcb x1) ∧
      fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ = ({((), τ)}, False) ∧
      BlkStepA σf τ (specPtr t) (specPtr ep) x x1 (sndPlA hb.bv g gr false) ∧
      (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ) ∧
      EpStateRel Z.T E R Bf (L.mem r.1) τ ∧
      WritesIn st s r.1 (fun b => FaultWA t b ∨
        BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b) ∧
      SSzA σ τ ⦄ := by
  refine WP.spec_mono (handle_timeout_blockBA (st := st) (ar := ar) (N := N) a P PE HE hmax hconv H hM hY ht hkt
    hRun hslot hcap hgc he hk hc hs badge) ?_
  rintro r ⟨ha, h⟩
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := h
  exact ⟨ha, _, _, _, rfl, rfl, h1, h3, h4, h5, h6, h7⟩

end

/-- `NtfnWaitKeepMA` composed. -/
theorem ntfnWaitMA_compMA {M1 M2 M : ObjRef → Prop} {T N : Set U64} {m1 m2 m3 : U64 → U64}
    (h1 : NtfnWaitKeepMA M1 T N m1 m2) (h2 : NtfnWaitKeepMA M2 T N m2 m3) (hM1 : ∀ p, M1 p → M p)
    (hM2 : ∀ p, M2 p → M p) : NtfnWaitKeepMA M T N m1 m3 := by
  intro y hy hn hN
  obtain ⟨a1, b1, c1⟩ := h1 y hy (fun c => hn (hM1 _ c)) hN
  obtain ⟨a2, b2, c2⟩ := h2 y hy (fun c => hn (hM2 _ c)) (by rw [a1]; exact hN)
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s1 : S} {a : A} {σ1 : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The nested timeout send with no receiver waiting, at the record** (module docstring). -/
theorem JStage3A.replyTmoBlkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a σ1 m)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv) (hconv : Fl4TicksToUsLegacyAgree)
    (hsw : ∀ u, σ1.schedulerAction ≠ .switchThread u)
    {t : U64} (ht : t ∈ Z.T) (hcur : specPtr t ≠ σ1.curThread)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    {xt0 : Tcb} {rr : ObjRef} (hkt0 : σ1.kheap (specPtr t) = some (.tcb xt0))
    (hst0 : xt0.tcbState = .blockedOnReply rr)
    {σ0 : State Unit} {Wn : U64 → Prop} {s4 : S} {σ4 : State Unit} {Q : U64 → U64 → List U64}
    {R' : U64 → List U64} {stack' : U64 → List U64} {x : Tcb}
    (MD : ReplyTmoMidA st Z m κ E Rp Bf s1 σ1 σ0 t Wn s4 σ4 Q R' stack' x)
    (wk : NtfnWaitKeepMA (· = specPtr t) Z.T N (L.mem s1) (L.mem s4))
    (badge : U64) {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s4 = ok (.Endpoint ep hbg sd rv g gr))
    (hgc : tcbCnodeMap x (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)))
    (he : ep ∈ E) {xe : Endpoint} (hk : σ4.kheap (specPtr ep) = some (.endpoint xe)) (hc : CanBlockA false xe) :
    faults.handle_timeout st ar s4 a t (.Timeout badge) ⦃ o => ∃ σ',
      ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧
      ReplyTmoOutA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ n nA m a o.1 o.2 σ' ∧
      Sched.RepEndA σ1 σ' ⦄ := by
  have HB := MD.sr
  have hx4 := MD.kx
  have K04 : SIKXA σ1.idleThread (· = specPtr t) (· = specPtr t) true σ1 σ4 := SIKXA.ofClr MD.keep MD.clr
  have fr4 := K04.frame
  have hidle4 : σ4.idleThread = σ1.idleThread := by rw [fr4]
  have hσ0f : ∀ p, p ≠ specPtr t → σ0.kheap p = σ1.kheap p := fun p hp => by
    rcases MD.clr with e | ⟨z, -, e⟩
    · rw [e]
    · rw [e]; exact faultClrA_ne hp
  have hnI : specPtr t ≠ σ1.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi⟩ := J.sinv.idleTcb
    rw [← e, hkt0] at hxi; cases hxi; rw [hst0] at hsi; cases hsi
  have hRun : SndRunA σ4 (specPtr t) x :=
    ⟨MD.run, ⟨MD.nq, MD.nrel⟩, fun u e => (MD.nsw u e).2, by rw [hidle4]; exact hnI⟩
  -- the write set of the Reply part and the relations at the mid state
  have wI : WritesIn st s1 s4 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) := MD.w.mono fun b h => by
    rcases h with h | h | ⟨q', hq, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · have h2 := replyNextPlaceA (Z := Z) J.iplaced.e hq
      have h3 := replyPrevPlaceA (Z := Z) J.iplaced.e hq
      refine Or.inr ⟨q', hq, ?_⟩
      rcases h with h | h <;> rw [h] <;> omega
  have tw4 := J.tw_ipcA wI
  have KN4 : IpcKeepNA σ1 σ4 := Fl4ProofsA64.P3.SIKXA.ipcKeepN K04
  have kb4 : L.ksb s4 = L.ksb s1 := MD.w.1
  have slotK : ∀ y', IsSlotA Z.th y' → capAtA (L.mem s4) y' = capAtA (L.mem s1) y' := by
    intro y' hy'
    have keep := slotWordsKeepA J.sr.toSchedSRN J.iplaced.e J.ipcPlace J.slotOffEwA MD.w
      (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot J.sr.toSchedSRN J.iplaced.e J.ipcPlace MD.w) _ hy'
    unfold capAtA
    rw [keep.1, keep.2]
  have at_ : ∀ u ∈ Z.T, ∃ x', σ1.kheap (specPtr u) = some (.tcb x') := fun u hu => by
    obtain ⟨x', hx', -⟩ := J.ntfn.tcb u hu
    exact ⟨x', hx'⟩
  have hM4 : McpRelA Z.T m (L.mem s4) σ4 :=
    J.mcp.congrA (fun u hu => ⟨tw4 u hu _ (by simp) (by simp), tw4 u hu _ (by simp) (by simp)⟩) fun u hu x' hx' => by
      obtain ⟨y', hy', -, -, -, hm, -, hf⟩ := KN4.tcb _ _ hx'
      exact ⟨y', hy', hm, hf⟩
  have ye : ∀ u ∈ Z.T, L.mem s4 (Fl4ProofsA64.P1.yieldA u) = L.mem s1 (Fl4ProofsA64.P1.yieldA u) := fun u hu => by
    unfold Fl4ProofsA64.P1.yieldA; exact tw4 u hu _ (by simp) (by simp)
  have hY4 : YieldRelA Z.T Z.C m (L.mem s4) σ4 := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hc' y' k' h p hp => ?_⟩
    · obtain ⟨x', hx', e⟩ := J.yieldRel.tcb u hu
      obtain ⟨y', hy', -, -, -, -, hyt, -⟩ := KN4.tcb _ _ hx'
      exact ⟨y', hy', by rw [ye u hu, hyt]; exact e⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, y', k', hy', e⟩ := J.yieldRel.toSc u hu h
      obtain ⟨y'', k'', hy'', e'⟩ := KN4.scF _ _ _ hy'
      exact ⟨hC, y'', k'', hy'', e'.trans e⟩
    · obtain ⟨y0, k0, h0', e⟩ := KN4.scB _ _ _ h
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc' y0 k0 h0' p (e ▸ hp)
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have hgc' : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ4 =
      ({(.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr), σ4)}, False) := getCap_tcb_eqA hx4 hgc
  have hsort : PrioSortedA σ4 xe.epQueue :=
    (J.ipcSorted.of_qs MD.qs).1 (specPtr ep) ⟨ep, he, rfl⟩ xe hk
  have hqT : ∀ a ∈ xe.epQueue, ∃ y, σ4.kheap a = some (.tcb y) := by
    intro a ha
    obtain ⟨xs, hQ, hxs, -⟩ := (MD.ep.at_ep he hk).queue
    rw [hxs] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, -⟩ := MD.ep.tcb u (hQ.mem u hu)
    exact ⟨y, hy⟩
  refine WP.spec_mono (handle_timeout_blockXA (st := st) (ar := ar) (N := N) (Z := { Z with Q := Q, R := R' }) a
    J.ipcPlace J.iplaced.e MD.ep hmax hconv HB hM4 hY4 ht hx4 hRun hslot hcap hgc' he hk hc hsort badge) ?_
  rintro ⟨s5, a5⟩ ⟨ha5, x1, σf, τ, ex1, eσf, hfl, B, ⟨Q5, R5, HQ⟩, HE5, w45, sz45⟩
  refine ⟨τ, by rw [hfl]; exact Set.mem_singleton _, ?_⟩
  have hx1sc : x1.tcbSchedContext = x.tcbSchedContext := by rw [ex1]
  have hept : specPtr ep ≠ specPtr t := fun e => by rw [e, hx4] at hk; cases hk
  have far1 : ∀ p, p ≠ specPtr t → σf.kheap p = σ4.kheap p := fun p hp => by rw [eσf]; simp [updK, hp]
  have hkt1 : σf.kheap (specPtr t) = some (.tcb x1) := by rw [eσf]; simp [updK]
  have hk1 : σf.kheap (specPtr ep) = some (.endpoint xe) := by rw [far1 _ hept]; exact hk
  have K2 : SIKA σ1.idleThread (· = specPtr t) (fun _ => False) true σf τ := B.sika hkt1 hk1 rfl
  have K2f : SIKA σ1.idleThread (· = specPtr t) (fun _ => False) false σf τ := B.sika hkt1 hk1 rfl
  have KA : SIKXA σ1.idleThread (· = specPtr t) (fun _ => False) true σ1 σ4 :=
    K04.narrowN (N' := fun _ => False) (fun y' e d' p => e ▸ MD.nq d' p) (fun y' e h => (MD.nsw _ h).2 (e ▸ rfl))
  have KF : SIKXA σ1.idleThread (· = specPtr t) (fun _ => False) true σ4 σf := by
    rw [eσf, ex1]; exact SIKXA.updFault hx4 _
  have K15 : SIKXA σ1.idleThread (· = specPtr t) (fun _ => False) true σ1 τ := (KA.transX KF).transS K2
  have Qf : QKeepA σ4 σf := by
    rw [eσf, ex1]
    exact (QKeepA.upd hx4 (QObjA.ofTcb (y := { x with tcbFault := some (.timeout badge.bv) }) rfl)).trans
      (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩)
  have Qs : QBlkA (specPtr '' E) (specPtr '' N) σ1 τ := by
    have Q01 : QBlkA (specPtr '' E) (specPtr '' N) σ1 σf := QSendA.toBlk J.ipcSorted (MD.qs.trans Qf.toSend)
    have hq1 : ∀ a ∈ xe.epQueue, ∃ y, σf.kheap a = some (.tcb y) := fun a ha => by
      by_cases e : a = specPtr t
      · exact ⟨x1, by rw [e]; exact hkt1⟩
      · obtain ⟨y, hy⟩ := hqT a ha
        exact ⟨y, by rw [far1 a e]; exact hy⟩
    have Q13 := B.qblk Q01.sorted hkt1 hk1 hq1
    exact ⟨Q13.sorted, fun h => Q13.act (Q01.act h), fun p y h => by
      obtain ⟨x2, hx2, f⟩ := Q13.rt p y h
      obtain ⟨x0, hx0, f0⟩ := Q01.rt p x2 hx2
      exact ⟨x0, hx0, fun h => f (f0 h)⟩, Q01.dom.trans Q13.dom⟩
  have SV1 : SchedValidA σf := by
    rw [eσf, ex1]; exact SchedValidA.faultA (MD.fia.1.toA MD.fia.2) hx4 _
  have SV5 : SchedValidA τ := B.schedValid SV1 hkt1 hk1 (fun sc' hs' => by
    obtain ⟨z, c, hz, hzc, ha⟩ := MD.bnd x _ hx4 (hx1sc ▸ hs')
    rw [hx4] at hz; cases hz
    rw [← hx1sc, hs'] at hzc; cases hzc
    obtain ⟨y', k', hy', act⟩ := ha
    exact ⟨y', k', by rw [far1 _ (fun e => by rw [e, hx4] at hy'; cases hy')]; exact hy', act⟩)
  have fault5 : ∀ p, p ≠ specPtr t → ∀ x', σ1.kheap p = some (.tcb x') → ∃ y', τ.kheap p = some (.tcb y') ∧
      y'.tcbFault = x'.tcbFault := fun p hp x' hx' => by
    obtain ⟨y4, hy4, g4⟩ := MD.keep.tcbF (show σ0.kheap p = some (.tcb x') by rw [hσ0f p hp]; exact hx')
    have hf : σf.kheap p = some (.tcb y4) := by rw [far1 p hp]; exact hy4
    have hpe : p ≠ specPtr ep := fun e => by rw [e, hk1] at hf; cases hf
    exact ⟨y4, by rw [B.far p hp hpe]; exact hf, g4.fault⟩
  -- the write sets from the pre-state
  have w45' : WritesIn st s4 s5 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ FaultWA t b) := by
    refine w45.mono fun b h => ?_
    rcases h with h | h
    · exact Or.inr h
    refine Or.inl ?_
    have hta := J.iplaced.e.tcb t ht
    have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ1 s1 b := fun k hv hk' =>
      Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (twf_ofA k hv hk')⟩)))
    rcases h with c | c | c | c | c | ⟨v, hv, c⟩ | c
    · exact tw 3328 (by rw [c]; exact Endp.val_st hta) (by unfold TWOffN; omega)
    · exact tw 3336 (by rw [c]; exact Endp.val_blk hta) (by unfold TWOffN; omega)
    · exact tw 3344 (by rw [c]; exact Endp.val_badge hta) (by unfold TWOffN; omega)
    · exact tw 3352 (by rw [c]; exact Endp.val_flags hta) (by unfold TWOffN; omega)
    · exact Or.inl (Or.inl ⟨ep, he, c⟩)
    · have hvT : v ∈ Z.T := by
        rcases hv with rfl | hv
        · exact ht
        · exact hv.1
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
    · exact Or.inr (mwr_back (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl MD.sz kb4 c)
  have wAll : WritesIn st s1 s5 (fun b => (IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) ∨ FaultWA t b) :=
    (wI.trans w45').mono fun b h => h.elim Or.inl fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr
  have wN : WritesIn st s1 s5 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) := by
    refine (MD.w.trans w45').mono fun b h => ?_
    rcases h with h | h | h
    · exact replyFootW_wA J.iplaced.e h
    · rcases h with h | h
      · exact ewrite_stepNA_buf J.sr.core.tcbs h
      · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (faultTcbStepA J.sr.core.tcbs ht h)))
  -- user memory and the spec frame
  obtain ⟨z0, hz0, U14⟩ := MD.ufr
  have Uf : UFrA (fun _ => False) σ4 σf := by
    rw [eσf, ex1]
    exact UFrA.of_fr (SchedFrameA.upd_tcb (x' := { x with tcbFault := some (.timeout badge.bv) }) hx4 ⟨rfl, rfl, rfl⟩)
  have HS : SpecSchedA σ1 τ := (U14.1.trans Uf.1).trans (B.specSched hkt1 hk1)
  have SSz : SSzA σ1 τ := U14.2.1.trans sz45
  have hz : ∀ w : Word, UtFreeA st OS s1 (fun d => d = false) (fl4Ptr w).val →
      τ.machineState.underlyingMemory w = σ1.machineState.underlyingMemory w := by
    intro w hw
    have a1 := J.specZero_of_recvBufA ht hz0 (σ' := σ4) (fun v hv => U14.2.2 v hv) w hw
    rw [B.machine, Uf.2.2 w id, a1]
  -- the reply stacks
  have link45 : ∀ q' ∈ Rp, L.mem s5 (rNextA q') = L.mem s4 (rNextA q') ∧
      L.mem s5 (rPrevA q') = L.mem s4 (rPrevA q') := by
    intro q' hq'
    have f : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s5 (wa q' o) = L.mem s4 (wa q' o) :=
      fun o h1 h2 h3 => by
        obtain ⟨al, nw⟩ := J.replyLinks_offA ht hq' o h1 h2 h3
        exact w45'.mem_eq al nw
    exact ⟨f _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
      f _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have RS5 : ReplyStackRelA (L.mem s5) Rp Z.C τ (scNameA m) stack' := by
    refine MD.rs.frame link45 (fun c _ x' k' h => ?_) (fun r' _ y' h => ?_)
    · have hne : scNameA m c ≠ specPtr t := fun e => by rw [e, hx4] at h; cases h
      obtain ⟨y', hy', g'⟩ := K2f.scF (show σf.kheap (scNameA m c) = some (.schedContext x' k') by
        rw [far1 _ hne]; exact h)
      exact ⟨y', k', hy', g'.reps rfl⟩
    · obtain ⟨x', hx', e⟩ := K2f.replyB h
      have hne : specPtr r' ≠ specPtr t := fun e' => by rw [e', hkt1] at hx'; cases hx'
      exact ⟨x', by rw [far1 _ hne] at hx'; exact hx', e⟩
  have sub : ∀ c ∈ Z.C, ∀ q' ∈ stack' c, q' ∈ stack c := by
    intro c hc' q' hq'
    obtain ⟨⟨y4, n4, hy4, l4⟩, -⟩ := MD.rs.stackRel c hc'
    obtain ⟨⟨y0, n0, hy0, l0⟩, -⟩ := J.reply.stackRel c hc'
    obtain ⟨y', k', hy', sb⟩ := MD.rsub _ _ _ hy4
    rw [hy0] at hy'
    cases hy'
    have := sb (specPtr q') (by rw [l4]; exact List.mem_map_of_mem hq')
    rw [l0] at this
    obtain ⟨q'', hq'', e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hq''
  -- the mover
  have notM : ∀ c < n, ¬ (m.idleThreadOf c = specPtr t) := by
    intro c hc' h
    obtain ⟨y1, hy1, hs1⟩ := J.sidle.f3 c hc'
    rw [h, hkt0] at hy1; cases hy1; rw [hs1] at hst0; cases hst0
  have hMq : ∀ y', y' = specPtr t → ∀ dm pr, y' ∉ σ1.readyQueues dm pr := by
    intro y' hy' dm pr hm
    obtain ⟨z, hz', hr⟩ := J.sinv.rq dm pr _ hm
    rw [hy', hkt0] at hz'; cases hz'; rw [hst0] at hr; cases hr
  have sinv : SInvXA τ m n :=
    K15.sinv J.sinv notM (fun h => hnI h.symm) hMq (fun _ h => h.elim) (fun _ h => h.elim) hsw
      (fun y hy hr => by
        obtain ⟨z, hz, hrn⟩ := J.sinv.rlsRun _ hr
        rw [show y = specPtr t from hy, hkt0] at hz; cases hz; rw [hst0] at hrn; cases hrn)
      (Or.inl (by
        have e1 : τ.consumedTime = σf.consumedTime := by rw [K2.frame]
        have e2 : σf.consumedTime = σ4.consumedTime := by rw [eσf]; rfl
        have e3 : σ4.consumedTime = σ0.consumedTime := by rw [MD.keep.frame]
        have e4 : σ0.consumedTime = σ1.consumedTime := by
          rcases MD.clr with h | ⟨y, -, h⟩
          · rw [h]
          · rw [h]; rfl
        rw [e1, e2, e3, e4]))
      (J.sidle.rdyA J.sinv)
      (K15.faultStA J.sinv.faultSt
        (fun p hp x y hx hy => by
          obtain ⟨y', hy', e⟩ := fault5 p hp x hx
          rw [hy] at hy'; cases hy'; exact e)
        (fun p hp y hy hf => by
          rw [show p = specPtr t from hp, B.atT] at hy; cases hy
          exact Or.inl ⟨_, _, rfl⟩))
  have idle : IdleNoFaultA m τ := fun c hc' => by
    obtain ⟨x', hx', hf⟩ := J.idleNoFault c hc'
    obtain ⟨y', hy', e⟩ := fault5 _ (fun e => hidle c hc' e.symm) x' hx'
    exact ⟨y', hy', e.trans hf⟩
  have hMs : ∀ u ∈ Z.T, specPtr u = specPtr t → ∀ x', σ1.kheap (specPtr u) = some (.tcb x') →
      ∀ p, x'.tcbState ≠ .blockedOnNotification p := by
    intro u _ h x' hx' p hp
    rw [h, hkt0] at hx'; cases hx'; rw [hst0] at hp; cases hp
  have hMs' : ∀ u ∈ Z.T, specPtr u = specPtr t → ∀ x', τ.kheap (specPtr u) = some (.tcb x') →
      ∀ p, x'.tcbState ≠ .blockedOnNotification p := by
    intro u _ h x' hx' p hp
    rw [h, B.atT] at hx'
    cases hx'
    cases hp
  have hMv : ∀ u ∈ Z.T, specPtr u = specPtr t → L.mem s1 (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ e h'
    rw [specPtr_inj e] at h'
    have h5 : (L.mem s1 (stA t)).val = 5 := by rw [(J.ep.at_tcb ht hkt0).st, hst0]; rfl
    rw [h'] at h5; revert h5; unfold sched.TS_RUNNING_VM; simp
  have wk45 : NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s4) (L.mem s5) :=
    J.ntfnWait_blkGA (Z0 := { Z with Q := Q, R := R' }) (s0 := s4) (σ0 := σ4) ht he
      (fun b h => mwr_back (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl MD.sz kb4 h)
      (w45.mono fun b h => h.symm)
  have wk15 : NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s1) (L.mem s5) :=
    ntfnWaitMA_compMA wk wk45 (fun _ h => h) (fun _ h => h)
  have hrepE : Sched.RepEndA σ1 τ := by
    have act0 : σ0.schedulerAction = σ1.schedulerAction := by
      rcases MD.clr with h | ⟨z, -, h⟩ <;> rw [h] <;> rfl
    have ns4 : NoSwA σ4 := Sched.noSw_midA MD.keep act0 hsw (fun u e => (MD.nsw u e).2)
    have nsf : NoSwA σf := fun u e => ns4 u (by rw [eσf] at e; exact e)
    have B1 : Sched.BLA σ4 σf := by rw [eσf]; exact Sched.BLA.tcbW hx4
    have B2 : Sched.BLA σf τ := by
      refine ⟨by rw [B.frame], by rw [B.frame], by rw [B.frame], by rw [B.frame], by rw [B.frame],
        by rw [B.machine], fun h => ?_, fun y' k h => ?_⟩
      · rcases B.act with e | e
        · rw [e] at h; exact h
        · rw [e] at h; cases h
      · rcases B.cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
        · cases c
        · cases c
        · exact ⟨y', c, rfl, rfl⟩
    refine ⟨PreO.trans MD.bl (PreO.trans B1 B2), fun u c => ?_, fun y' hy' => ?_⟩
    · rcases B.act with e | e
      · rw [e] at c; exact absurd c (nsf u)
      · rw [e] at c; cases c
    have ne : σ1.curThread ≠ specPtr t := fun h => hcur h.symm
    rcases B.cases hy' with ⟨h, -⟩ | ⟨-, c⟩ | ⟨-, -, hz⟩
    · exact absurd h ne
    · cases c
    have hz4 : σ4.kheap σ1.curThread = some (.tcb y') := by rw [← far1 _ ne]; exact hz
    exact Sched.curSt_midA MD.keep (hσ0f _ ne) ne y' hz4
  refine ⟨⟨ha5, Q5, R5, stack', fun bxi sysl symL userOK j7 => ?_⟩, hrepE⟩
  exact J.of_ipcStepUXSA (Q := Q5) (Rl := R5) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qs hz
    (fun _ _ => rfl) bxi sysl symL userOK j7 HQ.sched HE5
    (J.ntfn_ipcRFA wAll ht K15 HE5 wk15 hMs hMs') RS5
    (fun q' hq' dead c hc' hm => J.deadExt.reply q' hq' dead c hc' (sub c hc' q' hm))
    (Fl4ProofsA64.P3.SIKXA.ipcKeepN K15) idle
    (J.tw_ipcRFA wAll ht) sinv (K15.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.runVcpu_ipcRFA wAll ht K15 HE5 hMv)
    (J.blkQ_blkXA ht he K15 ⟨x1, _, B.atT⟩ ⟨_, B.atE, mem_specInsA.2 (Or.inl rfl)⟩ HE5 wk15) SV5

end

end

end Fl4ProofsA64.P3
