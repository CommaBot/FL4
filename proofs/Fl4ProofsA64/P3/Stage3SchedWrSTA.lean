/-
P3 (AArch64, delete hooks W3 Reply): **`of_schedWrX` with a shrunk reply stack** (`of_schedWrSX` / `of_schedWrSN`):
`P3/Stage3SchedWrNTA`'s body with a new `stack'` whose every list is contained in the old one (`reply_remove`). Only
`reply` and `deadExt.reply` mention the stack. The active SC set is the new `ent`'s (`Ac'`; the SC finaliser
deactivates its SC). No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SchedWrNTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 1000000 in
theorem JStage3TA.of_schedWrSX {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {Ac' : Set U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {stack' : U64 → List U64} (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    {X : U64 → Prop} (XO : XOffA (st := st) Z H OS s X)
    (hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ X b) (bufAl : UtBufAlA Z.T σ')
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ X b)) (HS : SpecSchedA σ σ')
    (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (ent : EntryInvA3 st H Z.Cs OS U Ac' Pp Tb Lv s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (hvr : ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st s' r)
    (noSwitch : ∀ u, σ'.schedulerAction ≠ .switchThread u)
    (sact : SActA σ')
    (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m) :
    JStage3TA st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n J5 J7 s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  have osk : OSKeep st OS s s' := OSKeep.of_off J.ent.os w fun y hy o o1 o2 h => by
    have hv : (wa y o).val = y.val + o.val := by
      have := J.ent.os.fit y hy
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hin : InOS OS (wa y o) := ⟨y, hy, by omega, by omega⟩
    exact h.elim (J.os_offStepNA (J.ent.os.al hy o1 o2) hin) fun hx => XO.os _ hx hin
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => by
    unfold capA; rw [(osk u hu).1, (osk u hu).2.1]
  have keep : ∀ b, Aligned b → ¬ SchedStepNWA (st := st) N E Rp Z m σ s b → ¬ X b → L.mem s' b = L.mem s b :=
    fun b hb hn hx => w.mem_eq hb fun h => h.elim hn hx
  obtain ⟨Pt, Ub, vr, arm, link, apart⟩ := J7PpA.core (st := st) _ _ _ _ _ _ J.j7
  have P := J.sr.place
  have hT : ∀ t ∈ Z.T, t ∈ H.tcbs := fun t ht => by rw [J.tcbs]; exact ht
  -- the page words
  have vsr : ∀ b, VsR (L.ksb s) Pt b → ¬ X b → L.mem s' b = L.mem s b := fun b hb hx => by
    refine keep _ (vr.al _ hb) ?_ hx
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA vr hb h
  have vsfoot : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine vsr b ?_ (XO.vs b hb)
    rcases hb.vsR with ⟨p, hp, h⟩ | h
    · refine Or.inl ⟨p, link p ?_, h⟩
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
    · exact Or.inr h
  have word : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → L.mem s' (peAF p i) = L.mem s (peAF p i) :=
    fun p hp i hi => by
      refine vsr _ (Or.inl ⟨p, link p hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩)
        (XO.page p hp (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi]; omega) (by rw [wm8_valA hi]; omega))
      · rw [wm8_valA hi]; omega
      · rw [wm8_valA hi]; omega
  have extfoot : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b := fun b hb => by
    cases hb with
    | s2lo r i hr hi => exact word r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi
    | s2hi r i hr hi => exact word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi
    | s2pt t i ht hi => exact word t (Or.inr (Or.inr (Or.inl ht))) i hi
    | wl0 y hy => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp)
    | wlo y i hy hi => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega)
  -- the VCPU words
  have vcw : ∀ v ∈ Z.V, ∀ o : U64, o.val = 0 ∨ o.val = 24 → L.mem s' (wa v o) = L.mem s (wa v o) := by
    intro v hv o ho
    have hH := arm.vh v hv
    have hfit := J.ent.heap.fits v _ hH
    have hal := J.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa v o) := by show _ % 8 = 0; rw [ev]; omega
    have inObj : InObj v (.other 12) (wa v o) := by
      unfold InObj; simp only [HKind.bits]; omega
    have hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) (wa v o) := by
      rintro c ⟨z, hz⟩ ⟨c1, c2⟩
      have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
      have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
      have := J.ent.heap.disj v _ c _ hH hz ne
      simp only [HKind.bits] at this
      rw [e] at c2
      omega
    have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v o := by
      intro g hg e
      exact apart _ ⟨v, hv, o, by omega, by omega, rfl⟩ g hg e
    exact keep _ al (fun hw => hw.elim
      (J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ hsc hg)
      (J.ipc_off_hobjA hH (by simp) inObj)) (XO.vcw v hv o ho)
  have slotw : ∀ y, IsSlotA Z.th y → ∀ x, (x = y ∨ x = wa y 8#u64 ∨ x = wa y 16#u64 ∨ x = wa y 24#u64) →
      L.mem s' x = L.mem s x := by
    intro y hy x hx
    obtain ⟨a32, f32⟩ := hy.al32 P
    have hv : ∀ o : U64, o.val < 32 → (wa y o).val = y.val + o.val := fun o ho => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have key : x.val % 8 = 0 ∧ y.val ≤ x.val ∧ x.val < y.val + 32 := by
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      all_goals
        rw [hv _ (by simp)]; simp; omega
    exact keep _ key.1 (J.slot_offStepNA hy key.2.1 key.2.2) (XO.slot y _ hy key.2.1 key.2.2)
  have cnw : ∀ y, SlotWA Z.th y → IsSlotA Z.th y := fun y hy => by
    rcases hy with h | h
    · exact h
    · obtain ⟨p, r, hp, idx, hl, rfl⟩ := h
      obtain ⟨e, hb, -⟩ := cn_slotV P hp hl
      exact ⟨p, Or.inl ⟨r, hp, blvA idx, hb, e⟩⟩
  have tcbl : ∀ t ∈ Z.T, ∀ K : U64, K = 3664#u64 ∨ K = 3672#u64 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK
    have hta := J.sr.core.tcbs t ht
    refine keep _ (field_aligned (K := K) hta ?_ ?_) (J.link_offStepNA ht hK) (XO.link t ht K hK)
    all_goals rcases hK with rfl | rfl <;> simp
  have mem : SchedKeepMemA (st := st) Z s s' :=
    { ksb := hk
      cpu := hc
      slot := fun y hy x hx => slotw y (cnw y hy) x hx
      tcbW := fun t ht => ⟨tcbl t ht _ (Or.inl rfl), tcbl t ht _ (Or.inr rfl)⟩
      vcW := fun v hv => by
        have e0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
        have h0 := vcw v hv 0#u64 (Or.inl (by simp))
        rw [e0] at h0
        exact ⟨h0, vcw v hv _ (Or.inr (by simp))⟩
      irqW := fun i hi => by
        refine keep _ ?_ (J.irq_offStepNA hi) (XO.irq i hi)
        have := irqWordA_val J.sr.ksFit hi
        have := J.sr.toSchedSRN.ksb_al
        show _ % 8 = 0
        omega
      vs := vsfoot
      ext := extfoot }
  -- the node cursors
  have nodes : ∀ c ∈ Z.Cs,
      L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T ∧ L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) ∈ Z.C ∧
      L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) ∈ Z.T := by
    intro c hcs
    refine ⟨?_, ?_, ?_⟩
    · have e : L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) :=
        specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs))
      rw [e]; exact J.j.1.idleT c hcs
    · have e : L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) :=
        specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs))
      rw [e]; exact J.j.1.idleC c hcs
    · by_cases h : c = L.cpu s
      · have := sr.curT
        unfold LawfulStore.curW at this
        rw [hc, ← h] at this
        exact this
      · have hne : c.val ≠ m.curCore := fun e => h (UScalar.eq_of_val_eq (e.trans J.sr.sch.core))
        have h1 := sr.sch.curOfW c hcs
        rw [show ({ Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } : XSetsA).curOf = curOf from rfl,
          hcurOf _ hne] at h1
        have e : L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) :=
          specPtr_inj (h1.symm.trans (J.sr.sch.curOfW c hcs))
        rw [e]; exact J.j.1.curT c hcs
  have st' : StEqA Z.T (L.mem s') σ' := fun _ ht _ hx => (ep.at_tcb ht hx).st
  have jx := JAtZAX.of_sched J.j (a' := a') (Q := Q) (R := Rl) (curOf := curOf) (curScOf := curScOf) mem HS har
    (sr.sch.withSt st') sr.rest (fun c h => (nodes c h).1) (fun c h => (nodes c h).2.1)
    (fun c h => (nodes c h).2.2) sr.cscAll
  have free : ∀ dev x, UtFreeA st OS s' dev x → UtFreeA st OS s dev x := by
    rintro dev x ⟨u, hu, q, b, fi, d, hcap, h⟩
    exact ⟨u, hu, q, b, fi, d, (capE u hu).symm.trans hcap, h⟩
  have dead : ∀ k p, DeadA st OS k s' p → DeadA st OS k s p := fun k p h u hu hp => by
    have := h u hu
    rw [capE u hu] at this
    exact this hp
  have nsc : ∀ {p : Fl4SpecA64.ObjRef}, σ.kheap p = none → σ'.kheap p = none := fun {p} h => by
    rcases HS.kh p with e | ⟨x, _, e1, -⟩ | ⟨o, o', e1, -, -⟩
    · rw [e]; exact h
    · rw [h] at e1; cases e1
    · rw [h] at e1; cases e1
  have keepE : ∀ {q : Fl4SpecA64.ObjRef} {e : Fl4SpecA64.ExtArchObj Fl4SpecA64.PTE},
      σ.kheap q = some (.archObj (.ext e)) → σ'.kheap q = some (.archObj (.ext e)) := fun h1 =>
    HS.keep h1 (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
  have unmS2 : ∀ u ∈ OS, ∀ p a v, capA st s u = .Ept p 0#u64 false a v → UnmS2RootA st s σ p →
      UnmS2RootA st s' σ' p := by
    intro u hu p a v hc U
    obtain ⟨es, h1, h2⟩ := U.spec
    refine { inv := fun i hi => ?_, spec := ⟨es, keepE h1, h2⟩ }
    by_cases hlo : i.val < 512
    · rw [word p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨a, v, hc⟩))⟩))))))) i hlo]
      exact U.inv i hi
    · obtain ⟨j, hj, e⟩ := peAF_hiA p i (by omega) hi
      rw [e, word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, a, v, hc, rfl⟩)))⟩))))))) j hj, ← e]
      exact U.inv i hi
  have unmHv : ∀ u ∈ OS, ∀ y a, capA st s u = .HighVSpace y false a → UnmHiRootA st s σ y →
      UnmHiRootA st s' σ' y := by
    intro u hu y a hc U
    obtain ⟨l1, h1, h2⟩ := U.spec
    exact { inv := fun i hi => by
              rw [word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, hc, rfl⟩)))⟩))))))) i hi]
              exact U.inv i hi
            spec := ⟨l1, keepE h1, h2⟩ }
  have unm : ∀ ty p, SchedPageA st Z OS s p → UnmTabA st Z m s σ ty p →
      UnmTabA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m s' σ' ty p := by
    intro ty p hp U1
    obtain ⟨tb, h1, h2, h3⟩ := U1.spec
    exact
      { inv := fun i hi => by rw [word p hp i hi]; exact U1.inv i hi
        spec := ⟨tb, HS.keep h1 (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2, h3⟩
        off := ⟨fun i hi h => U1.off.mem i hi (footA_schedA hk hc h), U1.off.obj⟩ }
  exact
    { ent := ent
      j := jx
      tcbs := J.tcbs
      scs := J.scs
      sq := sq
      ap := by
        have e : L.ksb s' = L.ksb s := hk
        rw [e]; exact { J.ap with }
      pp := J.pp
      s1 := J.s1
      ko := by rw [hk]; exact J.ko
      ptH := J.ptH
      tabInj := by rw [HS.asid]; exact J.tabInj
      poolOff := poolOff
      objAlloc := ObjAllocA.keep (Z := Z) J.objAlloc osk
      idleAnchor := IdleAnchorOffA.keep J.idleAnchor osk
      vsVc := by rw [hk]; exact J.vsVc
      sr := sr
      scCov := scCov
      scSize := fun c hcm x k h => by
        obtain ⟨y, hy⟩ := SSz _ x k h
        exact J.scSize c hcm y k hy
      ep := ep
      ntfn := ntfn
      reply := reply
      bufCover := bufCover
      bufNative := fun t ht => by
        have hsl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) :=
          ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by unfold tcbSlotsA; omega, rfl⟩⟩
        have e : capAtA (L.mem s') (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) =
            capAtA (L.mem s) (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) := by
          unfold capAtA
          rw [slotw _ hsl _ (Or.inl rfl), slotw _ hsl _ (Or.inr (Or.inl rfl))]
        rw [e]; exact J.bufNative t ht
      iplaced := J.iplaced
      ipcPlace := J.ipcPlace
      idleNoFault := idleNoFault
      mcp := mcp
      yieldRel := yieldRel
      sinv := sinv
      sidle := sidle
      sact := sact
      setsInH := { J.setsInH with }
      utIpc := J.utIpc
      ipcTh := J.ipcTh
      deadExt :=
        { vcpu := fun v hv hd x hx => J.deadExt.vcpu v hv (dead _ v hd) x
            (HS.back hx (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
          reply := fun r hr hd c hc hm => J.deadExt.reply r hr (dead _ r hd) c hc (hsub c r hm)
          asid := fun i p h hd => J.deadExt.asid i p (by rw [HS.asid] at h; exact h) (dead _ p hd)
          tvcpu := fun t ht hd => by
            rw [tcbl t ht 3664#u64 (Or.inl rfl)]
            exact J.deadExt.tvcpu t ht (dead _ t hd)
          vcDeadRun := fun v hv hd => by
            rw [vcw v hv 24#u64 (Or.inr (by simp))]
            exact J.deadExt.vcDeadRun v hv (dead _ v hd)
          replyTcb := fun r hr hd x hx => by
            obtain ⟨y, hy, k⟩ := Qk.rt _ x hx
            exact k (J.deadExt.replyTcb r hr (dead _ r hd) y hy) }
      specFree :=
        { heap := fun p h => nsc (J.specFree.heap p (free _ _ h))
          cdt := fun x y h p hf => J.specFree.cdt x y (by rw [HS.cdt] at h; exact h) p (free _ _ hf)
          orig := fun x h p hf => J.specFree.orig x (by rw [HS.orig] at h; exact h) p (free _ _ hf) }
      utBlk := fun u hu q b fi d h => J.utBlk u hu q b fi d ((capE u hu).symm.trans h)
      unmPt :=
        { pt := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inl ⟨_, _, _, h0⟩⟩))))))) (J.unmPt.pt u hu p asid va h0)
          vs := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inr (Or.inl ⟨_, _, h0⟩)⟩))))))) (J.unmPt.vs u hu p asid h0)
          s2 := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unmS2 u hu p asid va h0 (J.unmPt.s2 u hu p asid va h0)
          hv := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unmHv u hu p asid h0 (J.unmPt.hv u hu p asid h0) }
      tabS1 := fun q hq =>
        ⟨fun i hi h => (J.tabS1 q hq).mem i hi (footA_schedA hk hc h), (J.tabS1 q hq).obj⟩
      tabExt :=
        ⟨fun q hq i hi h => J.tabExt.mem q hq i hi (by
          exact footA_schedA (Z := extZA Z) hk hc h), J.tabExt.obj⟩
      specZero := fun x h => (hz x (free _ _ h)).trans (J.specZero x (free _ _ h))
      origLive := fun x h => J.origLive x (by rw [HS.orig] at h; exact h)
      nullOrig := fun sl h => by
        rw [HS.orig]
        exact J.nullOrig sl (by rw [← SpecSchedA.specCapAt HS sl]; exact h)
      thPos := fun p z h => J.thPos p z h
      frBase := J.frBase.keepOS osk
      devFr := J.devFr.keepA capE fun p dev pg h => HS.keep h (fun _ e => by cases e)
        (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
      finCov := J.finCov.keepA
        (fun q r cs h => HS.back h (fun _ e => by cases e)
          (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
        (fun q x h => HS.tcbBack h)
      idleAll := J.idleAll.keepA
        (fun c hcs => specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs)))
        (fun c hcs => specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs)))
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := J.zombieNoVcpu.keepA capE J.zombieTcb
        fun t ht => tcbl t (J.tcbs ▸ ht) 3664#u64 (Or.inl rfl)
      zombieTcb := J.zombieTcb.keepA capE
      bufOff := J.bufOff.keepA (Z := Z) (Z' := { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf })
        hk rfl rfl rfl rfl rfl rfl rfl capE
      vsOk := by
        have e := (utVsPt_keepA J.ent.vs hk (fun b hb => by
          refine keep b (J.vsOk.al b hb) ?_ (hXvs b hb)
          by_cases h : AsW (L.ksb s) b
          · obtain ⟨o, o1, o2, -, e⟩ := h
            have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
            have ev : b.val = (L.ksb s).val + o.val := by
              rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            exact J.asid_offStepNA (by omega) (by omega)
          · exact J.vsr_offStepNA J.vsOk hb h)).2
        unfold UtVsOkA
        rw [show L.ksb s' = L.ksb s from hk, e]
        exact J.vsOk
      domOK := J.domOK.keepS J.sr.toSchedSRN Qk.dom hk hc (fun b hb hd => w.mem_eq hb fun h => h.elim (J.dom_offStepNA hd) (XO.dom b hd))
      ipiZero := J.ipiKeepOf w fun o ho h => h.elim (J.ipi_offStepNA ho) (XO.ipi o ho)
      bufVs := by
        have e := (utVsPt_keepA J.ent.vs hk (fun b hb => by
          refine keep b (J.vsOk.al b hb) ?_ (hXvs b hb)
          by_cases h : AsW (L.ksb s) b
          · obtain ⟨o, o1, o2, -, e⟩ := h
            have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
            have ev : b.val = (L.ksb s).val + o.val := by
              rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            exact J.asid_offStepNA (by omega) (by omega)
          · exact J.vsr_offStepNA J.vsOk hb h)).2
        rw [show L.ksb s' = L.ksb s from hk, e]
        exact J.bufVs
      bufAl := bufAl
      zombieBnd := J.zombieBnd.keepA capE
      devUtOff := J.devUtOff.keepA (Z := Z) capE hk (fun _ _ h => h) rfl
      capTy := J.capTy.keepA capE
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := J.vcRun.keepA (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) (fun v hv => vcw v hv 24#u64 (Or.inr (by simp)))
        (fun v hv => by
          have h := vcw v hv 0#u64 (Or.inl (by simp))
          rwa [wa_zeroVcA] at h)
        (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
      runVcpu := runVcpu
      vr := hvr
      blkQ := blkQ
      ciSc := fun u hu p b h => J.ciSc u hu p b ((capE u hu).symm.trans h)
      noSwitch := noSwitch
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      ipcSorted := J.ipcSorted.of_q Qk
      activeReplyScs := J.activeReplyScs.of_q Qk
      j5 := j5
      j7 := j7 }

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a scheduler or IPC-object step** (module docstring): the write set is `SchedStepNWA`. -/
theorem JStage3TA.of_schedWrSN {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {Ac' : Set U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {stack' : U64 → List U64} (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k) (bufAl : UtBufAlA Z.T σ')
    (ent : EntryInvA3 st H Z.Cs OS U Ac' Pp Tb Lv s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (hvr : ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st s' r)
    (noSwitch : ∀ u, σ'.schedulerAction ≠ .switchThread u)
    (sact : SActA σ')
    (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m) :
    JStage3TA st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n J5 J7 s' a' σ' m  :=
  JStage3TA.of_schedWrSX J hsub (X := fun _ => False)
    ⟨fun _ h => h.elim, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    (fun _ _ h => h) bufAl
    (w.mono fun _ h => Or.inl h) HS SSz Qk (fun x _ => by rw [hum]) har hcurOf ent sq poolOff sr scCov ep ntfn reply
    bufCover idleNoFault mcp yieldRel sinv sidle runVcpu hvr noSwitch sact (blkQ := blkQ) j5 j7

end

end

end Fl4ProofsA64.P3
