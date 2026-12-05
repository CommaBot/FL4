/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMPageTableUnmap` arm of a final unmapped page-table cap**
(`pt_unmapU_decJA`'s arm). The arm is the caller's Restart followed by the in-place cap write that clears the map data
(no VSpace word is written), so the closure is `of_restartCurA` then `of_capFrame`, as `frameUnmapUA`.

The old and the new cap are unmapped tables of the same `ptr`: J9 (`unmPt`) for the new cap is the old cap's
(`UnmPtSpecA.ofUnmPtA`), the IPC-buffer fields and the buffer placement are derived. An unmapped `PageTable` cap is
read by R2 and its `asid` / `va` are not canonical (`CapRt.EncWf` bounds them only), so **J7 is not derived**: the arm
hypothesis `fin` is `SysL` and J7 at the final state (Option A / X, owed by T3).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmFrUnmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **An unmapped table cap rewritten as an unmapped table cap of the same table** at slot `x`, the other `OS` slots and
the kernel base kept. -/
structure UnmPtWrA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) (x p a v : U64) : Prop where
  hx : x ∈ OS
  old : capA st s x = .PageTable p false a v
  new : capA st s' x = .PageTable p false 0#u64 0#u64
  keep : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y
  ksb : L.ksb s' = L.ksb s

namespace UnmPtWrA
variable {OS : Set U64} {s s' : S} {x p a v : U64}

theorem alike (W : UnmPtWrA st OS s s' x p a v) : ∀ y ∈ OS, MapAlikeA (capA st s' y) (capA st s y) :=
  fun y hy => by
    by_cases h : y = x
    · subst h; rw [W.new, W.old]; exact .pt ..
    · rw [W.keep y hy h]; exact .refl _

/-- A cap that is no unmapped table is at the same slot before and after. -/
theorem back (W : UnmPtWrA st OS s s' x p a v) {y : U64} (hy : y ∈ OS) {c : capability.Cap}
    (h : capA st s' y = c) (hc : ∀ q a v, c ≠ .PageTable q false a v) : capA st s y = c := by
  by_cases e' : y = x
  · subst e'; exact absurd (h.symm.trans W.new) (hc _ _ _)
  · rw [← W.keep y hy e']; exact h

/-- An unmapped table cap after is one of the same table before. -/
theorem backPt (W : UnmPtWrA st OS s s' x p a v) {y : U64} (hy : y ∈ OS) {q a' v' : U64}
    (h : capA st s' y = .PageTable q false a' v') : ∃ a'' v'', capA st s y = .PageTable q false a'' v'' := by
  by_cases e' : y = x
  · subst e'
    rw [W.new] at h
    injection h with h1
    subst h1
    exact ⟨a, v, W.old⟩
  · exact ⟨a', v', by rw [← W.keep y hy e']; exact h⟩

theorem schedPage (W : UnmPtWrA st OS s s' x p a v) {Z : XSetsA} {q : U64}
    (h : SchedPageA st Z OS s' q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, ?_⟩))))))
    rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, e'⟩ | ⟨y, a', h, e'⟩
    · cases m with
      | false =>
        obtain ⟨a'', v'', h'⟩ := W.backPt hu h
        exact Or.inl ⟨false, a'', v'', h'⟩
      | true => exact Or.inl ⟨true, a', v', W.back hu h fun _ _ _ f => by cases f⟩
    · exact Or.inr (Or.inl ⟨m, a', W.back hu h fun _ _ _ f => by cases f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a', v', W.back hu h fun _ _ _ f => by cases f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q', a', v', W.back hu h (fun _ _ _ f => by cases f), e'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a', W.back hu h (fun _ _ _ f => by cases f), e'⟩)))

end UnmPtWrA

/-- **J9 across an unmapped-table cap rewrite.** -/
theorem UnmPtSpecA.ofUnmPtA {Z : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {x p a v : U64}
    (W : UnmPtWrA st OS s s' x p a v) (HS : SpecSlotA σ σ') (hcpu : L.cpu s' = L.cpu s)
    {Pt : Set U64} (mem : VsKeep st (L.ksb s) Pt s s') (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
  have word : ∀ q ∈ Pt, ∀ i : U64, i.val < 512 → L.mem s' (peAF q i) = L.mem s (peAF q i) := fun q hq i hi =>
    mem _ (Or.inl ⟨q, hq, core.num.U64.wrapping_mul i 8#u64, by rw [wm8_valA hi]; omega,
      by rw [wm8_valA hi]; omega, rfl⟩)
  have kk : ∀ q ao, σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao) := fun q ao h =>
    HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have tab : ∀ ty q, q ∈ Pt → UnmTabA st Z m s σ ty q → UnmTabA st Z m s' σ' ty q := fun ty q hq h => by
    obtain ⟨t, k1, k2, k3⟩ := h.spec
    exact ⟨fun i hi => by rw [word q hq i hi]; exact h.inv i hi, ⟨t, kk _ _ k1, k2, k3⟩,
      h.off.of_ksA W.ksb hcpu⟩
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · obtain ⟨a'', v'', o⟩ := W.backPt hu hc
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) (h.pt u hu q a'' v'' o)
  · have o := W.back hu hc (fun _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (h.vs u hu q asid o)
  · have o := W.back hu hc (fun _ _ _ f => by cases f)
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun i hi => ?_, es, kk _ _ k1, k2⟩
    by_cases hlo : i.val < 512
    · rw [word q l0 i hlo]; exact h0.inv i hi
    · obtain ⟨j, hj, ej⟩ := peAF_hiA q i (by omega) hi
      have := h0.inv i hi
      rw [ej] at this ⊢
      rw [word _ l1 j hj]; exact this
  · have o := W.back hu hc (fun _ _ _ f => by cases f)
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    exact ⟨fun i hi => by rw [word _ l1 i hi]; exact h0.inv i hi, l, kk _ _ k1, k2⟩

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across the `ARMPageTableUnmap` arm of a final unmapped page-table cap** (module docstring): FL4's
decode succeeds, the spec takes the Restart and l4v's `perform_pt_inv_unmap` (the `None` arm and the cap write), and
the record holds at the final state. The final-state facts owed at T3 (`SysL`, J7) are the arm hypothesis `fin`. -/
theorem JStage3A.ptUnmapUA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (length buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64) (hcap : capA st s (cslotAddrA cte) = .PageTable ptr false asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (fin : ∀ s2 (σ2 : Fl4SpecA64.State Unit),
      obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART)
        (.PageTable ptr false 0#u64 0#u64) = ok s2 →
      SysL st H Z.Cs OS ia ie s2 ∧ SymL st H Z.Cs s2 ∧ J7A st (J7R2A st ar nA) Z H OS s2 σ2 m) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr false asid va) buf ex = ok (core.result.Result.Ok (), s2, a) ∧
      ((), σ2) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit)
        (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have c1 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte) =
      .PageTable ptr false asid va := (hOS1.capA hx).trans hcap
  have c1' : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte) =
      .PageTable ptr false asid va := c1
  have hEnc0 : CapRt.EncWf (capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte)) :=
    CapRt.decodeF_encWf _ _
  rw [c1'] at hEnc0
  simp only [CapRt.EncWf] at hEnc0
  have hEnc : CapRt.EncWf (.PageTable ptr false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hEnc0.1, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.PageTable ptr false 0#u64 0#u64)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) :=
    ⟨show (0#u64 : U64).val < 2 ^ 16 by simp, rfl⟩
  have hok : CapObjOkA Z (.PageTable ptr false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = .Null :=
    J1.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hirq : CapOkA (stUpdA σ σ.curThread x .restart).interruptIrqNode cte
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧
        CapRelA (capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte)) ac := by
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
    · cases hrel.2
    · cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  obtain ⟨s2, σ2, hs2, hσ2, HSsk, -, J2⟩ := J1.of_capFrame (hpt := fun _ _ _ h => by cases h) RS.sub
    (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .PageTable ptr false 0#u64 0#u64) (hptw := Or.inl (PtSetA.unm (by rw [capAtA_eq, c1])))
    (by rw [c1]; exact .pt ..) hok hirq hsci (PtSrcA.unmPtA (J.j.1.vsu.out _ (hab.isSlot J.j.1.place) ptr asid va ((capAtA_eq (st := st) _ _).trans hcap)))
    (fun s2 σ2 hs2 hσ2 HS w jx hc2 => by
      obtain ⟨hcx, hco⟩ := capA_setCapA hO hx hEnc hs2
      have W : UnmPtWrA st OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 (cslotAddrA cte) ptr asid va :=
        ⟨hx, c1, hcx, hco, w.1⟩
      have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub
          (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) Pt →
          VsKeep st (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) Pt
            (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 := fun Pt Ub vr =>
        VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      have wA : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2
          (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (ibWordA t) :=
        fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have R1 := J1.j.1.st
      have R2 := jx.1.st
      obtain ⟨hsl, hsy, hj7⟩ := fin s2 σ2 hs2
      refine
        { sysl := hsl
          symL := hsy
          unmPt := UnmPtSpecA.ofUnmPtA W HS w.2.1 (vk Pt Ub vr) link J1.unmPt
          bufOff := ?_
          bufCover := BufCover.mapA J1.bufCover J1.bufNative R1 R2 (fun t ht => (J1.j.1.thT t).2 ht) HS ib
            (fun t ht => W.alike _ (sbS t ht))
          bufNative := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
            by_cases e1 : sbWordA t = cslotAddrA cte
            · rw [e1, hcx] at h; cases h
            · rw [hco _ (sbS t ht) e1] at h
              have hn := J1.bufNative t ht
              rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
              exact hn)
          j7 := hj7 }
      exact ⟨J1.bufOff.os, fun b hb => by rw [W.ksb]; exact J1.bufOff.vs b hb,
        fun b hb q hq => J1.bufOff.page b hb q (W.schedPage hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e =>
            ⟨ht, hO, r, x1, x2, x3, x4, by rw [hco _ hO (fun e1 => by rw [e1, c1] at e; cases e)]; exact e⟩⟩)
  obtain ⟨cg, hcg, heqg⟩ := getCap_eqA E1.j.1.st hab
  change CapEqA (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte)) cg at heqg
  rw [c1] at heqg
  have hcg' : cg = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) := heqg.symm
  subst hcg'
  have hget : (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none), stUpdA σ σ.curThread x .restart) ∈
      (getCap (Z := Unit) cte (stUpdA σ σ.curThread x .restart)).1 := by rw [hcg]; rfl
  refine ⟨x, s2, σ2, hk, hset, ?_, perfPtUnmapU_memA hget hσ2, J2,
    Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσ2).2.2⟩
  rw [pt_unmapU_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, heq, bind_ok, hs2, bind_ok]

end

end

end Fl4ProofsA64.P3
