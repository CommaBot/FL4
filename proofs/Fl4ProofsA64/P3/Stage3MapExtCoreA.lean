/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms): **the shared core of the Ext (Stage-2 / high-window)
`ARMPageMap` arm**.

`JStage3A.frameMapExtCoreA`: `JStage3A` across the Restart, the in-place frame cap write and one descriptor write into a
Stage-2 page, a window page or a Stage-1 table (`XqA`), with the spec's `extSlotWriteX`. The wrapper of each root kind
supplies the facts of its own write: `restart_setcapJA`'s states, the install's `ExtWordWriteA`, the joint relation at
the final state, `ExtSlotOkX`, J9 across the write, and P1's exact frame map (`S1aFrameMap`, from the J7 witness) or
an unchanged state. The final-state facts owed at T3 are the hypothesis `fin`, as in `frameUnmapXA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3MapExtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across an Ext frame map's writes** (module docstring). -/
theorem JStage3A.frameMapExtCoreA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {fp rt asid0 va0 : U64} {sz : capability.FrameSize}
    {dev mp e0 : Bool} (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e0 asid0 va0)
    {c : capability.Cap} (hc : ∃ mp' e' a' v', c = .Frame fp sz rt dev mp' e' a' v' ∧
      (e' = false ∨ ∀ t ∈ Z.T, sbWordA t ≠ cslotAddrA cte)) {newSC : Fl4SpecA64.ArchCap}
    (hEnc : CapRt.EncWf c) (hca : CapRelA c (.archObjectCap newSC)) (hok : CapObjOkA Z c)
    {q j w : U64} (hq : XqA Z q) (hj : j.val < 512) (hal : Aligned (peAF q j))
    (sl : Fl4SpecA64.ExtSlot) (pte : Fl4SpecA64.PTE)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    {s2 s3 : S} {a3 : A} {σ2 : Fl4SpecA64.State Unit}
    (hsc : obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART) c = ok s2)
    (hσ2 : ((), σ2) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap newSC) cte
      (stUpdA σ σ.curThread x .restart)).1)
    (hwP : ExtWordWriteA (st := st) s2 s3 (peAF q j) w)
    (J3 : JAtZAX (L := L) AR Z s3 a3 (extSlotWriteX σ2 sl pte) m) (hsl : ExtSlotOkX σ2 sl)
    (ev : ∀ (Pt Pp' Tb' Hr Te Kt : Set U64) (Lv' Re bits : U64 → Nat),
      S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits nA s →
      (Ub : Set U64) → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      s3 = s ∨ ∃ tag f, S1aFrameMap st OS Pt Pp' nA tag s s3 (cslotAddrA cte) f)
    (hunm : ∀ s1 : S, OSKeep st OS s s1 → L.ksb s1 = L.ksb s → L.cpu s1 = L.cpu s →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a
        (stUpdA σ σ.curThread x .restart) m →
      ∀ Pt : Set U64, (∀ p, SchedPageA st Z OS s1 p → p ∈ Pt) →
      (∀ u ∈ OS, ∀ c, capA st s3 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) → capA st s1 u = c) →
      (∀ p ∈ Pt, ∀ i : U64, i.val < 512 → peAF p i ≠ peAF q j → L.mem s3 (peAF p i) = L.mem s1 (peAF p i)) →
      L.ksb s3 = L.ksb s1 → L.cpu s3 = L.cpu s1 →
      (∀ p ao, p ≠ extSlotObjX sl → (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj ao) →
        (extSlotWriteX σ2 sl pte).kheap p = some (.archObj ao)) →
      UnmPtSpecA st Z m OS s3 (extSlotWriteX σ2 sl pte))
    (fin : ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
      J7A st (J7R2A st ar nA) Z H OS s3 (extSlotWriteX σ2 sl pte) m) :
    Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (([] : List Fl4SpecA64.Data), extSlotWriteX σ2 sl pte) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
        (.map newSC cte pte sl) (stUpdA σ σ.curThread x .restart)).1 ∧
      ∃ Ac' : Set U64, JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a3 (extSlotWriteX σ2 sl pte) m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) (extSlotWriteX σ2 sl pte) := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  obtain ⟨x', hk', -, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  obtain rfl : x' = x := by
    rw [hk] at hk'
    injection hk' with h
    injection h with h
    exact h.symm
  have hperf : (([] : List Fl4SpecA64.Data), extSlotWriteX σ2 sl pte) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
      (.map newSC cte pte sl) (stUpdA σ σ.curThread x' .restart)).1 := by
    unfold Fl4SpecA64.performExtVSpace
    have hst : (Fl4SpecA64.storeExtSlot (Z := Unit) sl pte >>= fun _ => pure ([] : List Fl4SpecA64.Data)) σ2 =
        ({([], extSlotWriteX σ2 sl pte)}, False) := by
      rw [nd_bind_oneD (storeExtSlot_runX hsl pte)]; rfl
    exact ⟨((), σ2), hσ2, by dsimp only; rw [hst]; rfl⟩
  refine ⟨hset, hperf, ?_⟩
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  have hs1m : ∀ b, Aligned b → b ≠ stA (L.curW s) → L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) b = L.mem s b :=
    fun b hb hn => by
      have : WritesIn st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) (fun w => w = stA (L.curW s)) := by
        refine writesIn_wr ?_
        have hc := J.sr.core.tcbs _ J.sr.curT
        exact field_aligned hc (by simp) (by simp)
      exact this.mem_eq hb hn
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hsc J1 hOS1 hks hcpu hs1m
  have c1 : capA st s1 (cslotAddrA cte) = .Frame fp sz rt dev mp e0 asid0 va0 := (hOS1.capA hx).trans hcap
  have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .Frame fp sz rt dev mp e0 asid0 va0 := c1
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  obtain ⟨mp', e', a', v', ec, hbn⟩ := hc
  have hM : MapAlikeA c (.Frame fp sz rt dev mp e0 asid0 va0) := by rw [ec]; exact .frame ..
  have hcn : c ≠ .Null := by rw [ec]; intro h; cases h
  have hirq : CapOkA (stUpdA σ σ.curThread x' .restart).interruptIrqNode cte (.archObjectCap newSC) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x' .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧ CapRelA (capAtA (L.mem s1) (cslotAddrA cte)) ac := by
      obtain ⟨o, idx⟩ := cte
      obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hab
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk, -, hr⟩ := J1.j.1.st.cnode p _ hc
        obtain ⟨ac, hac, hrel⟩ := hr idx rfl
        exact ⟨_, ac, hk, hac, hrel⟩
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk, hr⟩ := J1.j.1.st.tcb p ht
        obtain ⟨ac, hac, hrel⟩ := hr i hi
        refine ⟨_, ac, hk, hac, ?_⟩
        unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel
    obtain ⟨o, ac, hko, hco, hrel⟩ := obj
    rw [e] at hko
    rw [c1'] at hrel
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco with rfl | ⟨_, _, _, rfl⟩
    · cases e0 <;> cases hrel.2
    · cases e0 <;> cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap newSC) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun pp aa vv e => by
      subst ec
      have h2 : absCapA (.Frame fp sz rt dev mp' e' a' v') = .archObjectCap newSC := hca.2
      cases e
      cases e' <;> simp [absCapA, absFrameE] at h2⟩
  have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
  have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
  have wS := writesIn_setCapA al_x al_x8 hsc
  have wP : WritesIn st s2 s3 (fun b => b = peAF q j) :=
    ⟨hwP.1, hwP.2.1, fun b hb hn => by rw [hwP.2.2 b hb, if_neg (fun h => hn h.symm)]⟩
  have hk31 : L.ksb s3 = L.ksb s1 := wP.1.trans wS.1
  have hcpu31 : L.cpu s3 = L.cpu s1 := wP.2.1.trans wS.2.1
  have hk30 : L.ksb s3 = L.ksb s := hk31.trans hks
  -- the record's typing, from P1's exact frame map at `s`
  have vsT : VsTyR st (L.ksb s3) (PoolSet st Pp s3) ∅ Tb Lv s3 ∧
      utVsPtA st Pp Tb Lv s3 ⊆ utVsPtA st Pp Tb Lv s := by
    have hty : VsTyR st (L.ksb s) (PoolSet st Z.Pp s) ∅ Tb Lv s := by rw [J.pp]; exact J.sys.ent.vs
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, -, -, -, -, -, r2⟩ := J.j7
    obtain ⟨PpJ, TbJ, HrJ, TeJ, KtJ, LvJ, ReJ, bitsJ, R2J, -, -⟩ := r2
    rcases ev Pt PpJ TbJ HrJ TeJ KtJ LvJ ReJ bitsJ R2J Ub vr with e | ⟨tag, f, event⟩
    · subst e; exact ⟨J.sys.ent.vs, Set.Subset.refl _⟩
    have hpools : PoolSet st Z.Pp s ⊆ PoolSet st PpJ s := fun p hp => by
      obtain ⟨-, o, h1, h2, h3, h4, h5⟩ := hp
      rw [← h4]
      exact R2J.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
    obtain ⟨-, -, -, kinds, -, -⟩ := J.sys.sysl.sys.stz.1.1.mdbS
    have ptKs := J.ko.ptAsWG R2J.footprint J.sys.ent.ksw (R2J.footprint.fit J.sys.ent.heap)
    obtain ⟨-, a1, a2⟩ := vsTyR_frameMapA R2J J.sys.ent.heap kinds ptKs hty hpools event
    rw [J.pp] at a1 a2
    exact ⟨a1, a2⟩
  have main := J1.of_capVsFrameA (hpt := fun _ _ _ h => by rw [ec] at h; cases h)
    (hrt := RootSetA.of_noRoot (fun r hk => by
      rw [ec] at hk; rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h))
    (hptw := Or.inl (PtSetA.of_noPt (fun r hk => by rw [ec] at hk; obtain ⟨_, _, _, h⟩ := hk; cases h)))
    (Q := fun s' a' σ'' hw => s' = s3 ∧ a' = a3 ∧ σ'' = extSlotWriteX σ2 sl pte ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul hcn (by rw [c1]; exact fun h => by cases h)
    (c := c) (by rw [c1]; exact hM) hok hirq hsci (PtSrcA.nopt fun _ _ _ _ h => by rw [ec] at h; cases h)
    (fun s2' σ2' hs2 hσ2' HSs w' jx hcx => by
      obtain rfl : s2' = s2 := okinj (hs2.symm.trans hsc)
      obtain rfl : σ2' = σ2 := setCap_detA hσ2' hσ2
      obtain ⟨Ac', hsys, hsy, hbx, hus, hj7⟩ := fin
      obtain ⟨HS2, hdp⟩ := extWrite_vsA σ2' sl pte
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q0⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, b = peAF q j → VsR (L.ksb s) Pt b := fun b hb => by
        rw [hb, ← hks]; exact vsW_pageA link hq.sched hj
      have Psp1 : VsR (L.ksb s1) Pt (peAF q j) := vsW_pageA link hq.sched hj
      have osk3 : OSKeep st OS s2' s3 := osKeep_ofA hO fun b hb hin =>
        wP.mem_eq hb (fun h => vr.os b (by rw [h]; exact Psp1) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have capE3 : ∀ u ∈ OS, capA st s3 u = capA st s2' u := fun u hu => osk3.capA hu
      have hbk : ∀ u ∈ OS, ∀ c, capA st s3 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
          capA st s1 u = c := fun u hu c0 hc0 hn => by
        by_cases e : u = cslotAddrA cte
        · subst e
          rw [capE3 _ hx, hcx', ec] at hc0
          exact absurd hc0.symm (hn _ _ _ _ _ _ _ _)
        · rw [capE3 u hu, hco u hu e] at hc0
          exact hc0
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2' u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx', c1]; exact hM
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w'
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2' (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem s3 (wa t K) = L.mem s2' (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine wP.mem_eq (field_aligned hta (by omega) h8) (fun h => ?_)
        have hth : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
        have := (q0.omega (wa t K) (vr.om (wa t K) (by rw [h]; exact Psp1))).2.1 t hth
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2' s3 t := fun t ht => by
        refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
        · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
        · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
      have hj7' := hj7
      obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
      have hBw : ∀ b, (SlotWordA (cslotAddrA cte) b ∨ b = peAF q j) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hsl' | hb
        · have hal' : Aligned b := by rcases hsl' with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal' (Or.inr ⟨slotWord_inOS hO hx hsl', Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
        · exact Or.inl (Or.inl (vr.om b (by rw [hb]; exact Psp1)))
      have hsp : ∀ p, SchedPageA st Z OS s3 p → SchedPageA st Z OS s1 p := fun p h => SchedPageA.backA hbk h
      have hword : ∀ p ∈ Pt, ∀ i : U64, i.val < 512 → peAF p i ≠ peAF q j →
          L.mem s3 (peAF p i) = L.mem s1 (peAF p i) := fun p hp i hi hne => by
        have hv : VsR (L.ksb s1) Pt (peAF p i) := Or.inl ⟨p, hp, core.num.U64.wrapping_mul i 8#u64,
          (wm8_offA hi).1, (wm8_offA hi).2, rfl⟩
        have hbal : Aligned (peAF p i) := vr.al _ hv
        have hns : ¬ SlotWordA (cslotAddrA cte) (peAF p i) := fun h => vr.os _ hv (slotWord_inOS hO hx h)
        exact (wP.mem_eq hbal hne).trans (wS.mem_eq hbal hns)
      have hset' : ∀ p ao, p ≠ extSlotObjX sl → (stUpdA σ σ.curThread x' .restart).kheap p = some (.archObj ao) →
          (extSlotWriteX σ2' sl pte).kheap p = some (.archObj ao) := fun p ao hp h => by
        rw [kheap_writeX hp]
        exact HSs.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
      refine ⟨s3, a3, extSlotWriteX σ2' sl pte, Z.hw, fun b => b = peAF q j, Ac',
        ⟨wP, fun Pt'' Ub'' vr'' link'' b h => by rw [h]; exact vsW_pageA link'' hq.sched hj,
          fun b h hbuf => J1.bufOff.page b hbuf q hq.sched (core.num.U64.wrapping_mul j 8#u64)
            (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega) (by rw [h]; rfl),
          HS2, rfl, hdp, J3, ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk31]; exact J1.sys.ent.ksw⟩, hsys⟩,
          UtVsOkA.zeroStepA hk30 vsT.2 J.vsOk, bufVs_subA J.bufVs hk30 vsT.2, W7.inv_of_capw J1.sq (wS.trans wP) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, hj7, hsy⟩, rfl, rfl, rfl, rfl⟩
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st (fun t ht => (J1.j.1.thT t).2 ht)
          HSs ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e'' a'' v'' h => by
          by_cases e1 : sbWordA t = cslotAddrA cte
          · rw [e1, capE3 _ hx, hcx', ec] at h
            cases h
            exact hbn.resolve_right (fun k => k t ht e1)
          · rw [capE3 _ (sbS t ht), hco _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · exact hunm s1 hOS1 hks hcpu J1 Pt link hbk hword hk31 hcpu31 hset'
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk31]; exact J1.bufOff.vs b hb,
          fun b hb p hp => J1.bufOff.page b hb p (hsp p hp), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨_, _, s3', a3', σ3', hw, P, Ac', -, hσk, HSsk, HSvk, -, -, Jf, e1, e2, e3, e4⟩ := main
  subst e1 e2 e3 e4
  exact ⟨Ac', Jf, (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩

end

end

end Fl4ProofsA64.P3
