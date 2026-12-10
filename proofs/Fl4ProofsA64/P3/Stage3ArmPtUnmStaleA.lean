/-
P3 (AArch64, vsinv RO3): **the stale Stage-2 table unmap shrink** — `JStage3A.ptUnmapT2StaleA`, the `ARMPageTableUnmap` arm
of a final mapped page-table cap of a Stage-2 table `ptr ∈ Z.T2` whose ASID names no Stage-2 root (kind none after
`delete_asid`, or Stage-1). It is `ptUnmapS1A`'s run and spec (the Stage-1 / stale unmap, the cache clean) with
`ptUnmapT2A`'s tail: `T2` shrinks to `T2 \ {ptr}` after the zero and before the cap write (`setcap_core2TA`).
The `hUniq` premise of `ptUnmapT2A` is replaced by `VsUniqA.no_reach_stale` (`P3/VsUniqStaleA`). No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmPtUnmT2A
import Fl4ProofsA64.P3.VsUniqStaleA
import Fl4ProofsA64.P3.Stage3ArmPtUnmMA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMPageTableUnmap` arm of a final mapped page-table cap of a Stage-2 table whose ASID names no
Stage-2 root** (`ptr ∈ Z.T2`, kind none after `delete_asid`, or Stage-1): the run is the Stage-1 / stale unmap (a no-op on
the tracked descriptors), the spec performs `pageTableUnmap` (512 invalid `storePte`s, the cache clean, the cap write),
and the record holds at the final state with the ghost `T2` shrunk to `Z.T2 \ {ptr}`. **No named premise**: that no
reachable valid descriptor names `ptr` comes from `VsUniqA.t2` (`VsUniqA.no_reach_stale`). -/
theorem JStage3A.ptUnmapT2StaleA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (ptr asid va : U64)
    (hpT : ptr ∈ Z.T2)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (a' : A),
      σ.kheap σ.curThread = some (.tcb x) →
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') →
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) { Z with T2 := Z.T2 \ {ptr} } H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with T2 := Z.T2 \ {ptr} } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  have hp4 : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (J.j.1.ext.tal ptr hpT)
  have hT' : Z.T2 \ {ptr} ⊆ Z.T2 := fun _ hx => hx.1
  have hxp : XqA Z ptr := Or.inl (Or.inl hpT)
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks hcpu
  have c1 : capA st s1 (cslotAddrA cte) = .PageTable ptr true asid va := (hOS1.capA hx).trans hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA J1.j.1.st hab
  have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr true asid va := c1
  rw [c1'] at hrel0
  obtain ⟨h16a, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s1) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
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
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hpOS := VsPgOffOSA.of_apA E1.ap
  have hirq : CapOkA (stUpdA σ σ.curThread x .restart).interruptIrqNode cte
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some o ∧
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
    · cases hrel.2
    · cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  have hno1 : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s1 y ≠ .PageTable ptr mp a0 v0 :=
    fun y hy e mp a0 v0 h => hno y hy e mp a0 v0 ((hOS1.capA hy).symm.trans h)
  have main := J1.of_capVsFrameGA (hS := fun _ _ _ _ _ _ _ h => h)
    (hptw := PtSetE.unmapHolder (by rw [capAtA_eq]; exact c1) (fun y hy hne mp a v => hno1 y (RS.sub y hy) hne mp a v))
    (hT2 := fun y hy e p0 a0' v0' hc hp0 => ⟨hp0, fun h => by
      have e0 := Set.mem_singleton_iff.1 h
      subst e0
      exact hno1 y (RS.sub y hy) e true a0' v0' hc⟩)
    (hpt := fun _ _ _ h => by cases h) (S1' := Z.S1) (T2' := Z.T2 \ {ptr}) (Zl' := Z.Lv) (Sh2' := Z.Sh2)
    (Tb' := Tb) (Lv' := Lv)
    (Q := fun s' a' σ' hw => vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length
        (cslotAddrA cte) (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s', a') ∧
      ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .PageTable ptr false 0#u64 0#u64) (by rw [c1]; exact .pt ..) hok hirq hsci (Pj := False) (fun h => h.elim)
    (fun s2 σ2 hs2 hσ2 HSs w jxP hst2 hcx => by
      have hS1' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = none ∨
          Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some .stage1 := by
        rw [asidRootKind_stUpdA hk]; exact hS1
      have hU := unmap_page_tableA (ar := ar) (a := a) E1.j.1.vs (by rw [hks]; exact hK)
        (fun p hp i hi => by rw [hks]; exact hT p i hi (Or.inr (Or.inr (Or.inl hp)))) E1.j.2.2.1.obj h16
        (hs1_ofE hS1') va ptr
      obtain ⟨s2u, fa, σu, hfa, hu, hσu, J2, hk2, hks2, hcpu2, UQ, hcase⟩ := unmap_post2A
        (unmapPageTable_kmA _ _ _) (unmapPageTable_unQ _ _ _) E1.j (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl)
        (fun q hq => (hTO q hq).of_ksA hks hcpu) E1.sys.ent.os hpOS hU
      have hks2' : L.ksb s2u = L.ksb s := hks2.trans hks
      have hcpu2' : L.cpu s2u = L.cpu s := hcpu2.trans hcpu
      have hN2 : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2u c o) :=
        fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact hN c hc o h1 h2
      obtain ⟨t', hty', hinv', hrun0, hz0, J5, hk3, hks3, hcpu3⟩ := zero_post2A J2
        (FootA.aligned J2.1 hN2 E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks2' hcpu2')
        (hEO.of_ksA hks2' hcpu2') (by rw [hks2']; exact hK) (by rw [hks2']; exact hT) hO hpOS (Or.inr hpT)
      have UQz : UnQ σu (ptSetA σu (specPtr ptr) t') := by
        have hm0 := OutQ.mapMx UnQ.refl trQ (fun sl => storePte_unQ .normalPtT sl)
          (Fl4SpecA64.uptoEnumStep (specPtr ptr) (specPtr ptr + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu ((), ptSetA σu (specPtr ptr) t')
        rw [hrun0] at hm0
        exact hm0 (Set.mem_singleton _)
      have UQzz : UnQ (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := UQ.trans UQz
      have Q5 : QvA (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := UQzz.1
      have I5 : InvXA (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := UQzz.2.toX
      obtain ⟨a', hfa', hAR⟩ : ∃ a', fa = ok a' ∧ AR a' Z.hw := by
        rcases hfa with rfl | rfl
        · exact ⟨a, rfl, J5.1.ar⟩
        · exact spec_ex_fd (K.invAsid a Z.hw asid J5.1.ar)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      have Psp : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → VsR (L.ksb s1) Pt b :=
        fun b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link hq.sched hj
      have hzGz : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          VsZ st (L.ksb s1) Pt' s1 (L.zr s2u ptr 4096#u64) := fun Pt' hal b hb => by
        have hb1 := hal b hb
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨q, hqS, j, hj, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF q j = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hrelZ : ∀ q, XqA Z q → ∀ j : U64, j.val < 512 →
          L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = L.mem s1 (peAF q j) ∨ L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = 0#u64 := fun q hq j hj =>
        hzGz Pt vr.al _ (Or.inl ⟨q, link q hq.sched, core.num.U64.wrapping_mul j 8#u64,
          by rw [wm8_valA hj]; omega, by rw [wm8_valA hj]; omega, rfl⟩)
      have hs5Z : ∀ q, XqA Z q → ∀ j : U64, j.val < 512 →
          L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = 0#u64 ∨ L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = L.mem s2u (peAF q j) := by
        intro q hq j hj
        have hv : VsR (L.ksb s1) Pt (peAF q j) := Psp _ ⟨q, j, hq, hj, rfl⟩
        have hb1 := vr.al _ hv
        exact zr_caseA (st := st) (s := s2u) hp4 hb1
      have hATz : (ptSetA σu (specPtr ptr) t').archState.armAsidTable = σ.archState.armAsidTable := by
        exact Q5.asidTable
      have hpoolZ : ∀ (p : U64) f, (ptSetA σu (specPtr ptr) t').kheap (specPtr p) = some (.archObj (.asidPool f)) →
          σ.kheap (specPtr p) = some (.archObj (.asidPool f)) := fun p f hk6 => by
        have h1 := hk6
        have h2 : (stUpdA σ σ.curThread x .restart).kheap (specPtr p) = some (.archObj (.asidPool f)) := by
          rcases I5 (specPtr p) with e | ⟨o, o', a0, b0, hn⟩
          · exact e.symm.trans h1
          · rw [h1] at b0
            have e2 : o' = .asidPool f := by
              have := Option.some.inj b0
              injection this with h4
              exact h4.symm
            subst e2
            exact (ArchInvA.notPool hn).elim
        exact stUpd_back h2 (fun y e => by cases e)
      have hActZ : ∀ r, ActiveS2RootA Z.Pp Z.X (ptSetA σu (specPtr ptr) t') r → ActiveS2RootA Z.Pp Z.X σ r :=
        fun r ⟨hr, asid', p, f, h0, hp, ht, hk6, hf'⟩ =>
          ⟨hr, asid', p, f, h0, hp, by rw [← hATz]; exact ht, hpoolZ p f hk6, hf'⟩
      have hMqZ : ∀ q ∈ S2PgE Z.X Z.T2, ∀ j : U64, j.val < 512 → L.mem (L.zr s2u ptr 4096#u64) (peAF q j) ≠ 0#u64 →
          L.mem s1 (peAF q j) = L.mem (L.zr s2u ptr 4096#u64) (peAF q j) := fun q hq j hj hne => by
        rcases hrelZ q (Or.inl hq) j hj with e | e
        · exact e.symm
        · exact absurd e hne
      have hzd0 : dBitA (0#u64) 0 = false := by unfold dBitA; rfl
      have hno5Z : ∀ w, S2EntryA Z.Pp Z.X (Z.T2 \ {ptr}) Z.Sh2 (L.mem (L.zr s2u ptr 4096#u64)) (ptSetA σu (specPtr ptr) t') w →
          dBitA (L.mem (L.zr s2u ptr 4096#u64) w) 0 = true → dBitA (L.mem (L.zr s2u ptr 4096#u64) w) 1 = true → dTabA (L.mem (L.zr s2u ptr 4096#u64) w) ≠ ptr := by
        intro w hw hb0 hb1' hn
        have M5ne : L.mem (L.zr s2u ptr 4096#u64) w ≠ 0#u64 := fun h0 => by rw [h0, hzd0] at hb0; cases hb0
        have key : ∃ q j : U64, q ∈ S2PgE Z.X Z.T2 ∧ j.val < 512 ∧ w = peAF q j ∧
            S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s1) σ w := by
          rcases hw with ⟨r, i, hact, hi, hwe⟩ | ⟨t, i, hreach, ht', h12, hi, hwe⟩
          · obtain ⟨q, j, hq, hj, e⟩ := rootWordE (J.j.1.ext.xal r hact.1)
              (show i.val < 1024 by have := s2GeomNumE.2.2.1; omega)
            exact ⟨q, j, Or.inr ⟨r, hact.1, hq⟩, hj, hwe.trans e, Or.inl ⟨r, i, hActZ r hact, hi, hwe⟩⟩
          · refine ⟨t, i, Or.inl ht'.1, hi, hwe, Or.inr ⟨t, i, ?_, ht'.1, h12, hi, hwe⟩⟩
            exact S2ReachA.backE hT' J.j.1.ext.xal hActZ (fun q hq j hj hne => hMqZ q hq j hj hne) hreach
        obtain ⟨q, j, hXq, hj, hwq, hent⟩ := key
        have M5q : L.mem (L.zr s2u ptr 4096#u64) (peAF q j) ≠ 0#u64 := by rw [← hwq]; exact M5ne
        have e1 : L.mem s1 w = L.mem (L.zr s2u ptr 4096#u64) w := by rw [hwq]; exact hMqZ q hXq j hj M5q
        have hentS : S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s1) (stUpdA σ σ.curThread x .restart) w :=
          S2EntryA.of_frame (Y := Z.Y) (σ' := σ) (σ := stUpdA σ σ.curThread x .restart) J1.j.1.ext.xal (fun _ _ => rfl) rfl
            (fun p hp => by
              obtain ⟨g, hkg, -⟩ := J.j.1.vs.pool p hp
              have hn' : specPtr p ≠ σ.curThread := fun e => by rw [e, hk] at hkg; cases hkg
              simp [stUpdA, setObjA, Function.update_of_ne hn']) hent
        have hsl : IsSlotA Z.th (cslotAddrA cte) := hab.isSlot J1.j.1.place
        exact absurd (by rw [e1]; exact hn) (VsUniqA.no_reach_stale J1.j.1.vsu J1.j.1.ext hsl
          (show capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr true asid va from c1) hpT hS1' w hentS
          (by rw [e1]; exact (and3_bits_sh _).2 ⟨hb0, hb1'⟩))
      have ER' := ExtVsRelA.shrinkT2E J5.1.ext hno5Z
      have J4s := J5.shrinkT2A hT' ER'
      obtain ⟨-, ⟨⟨⟨⟩, σ5⟩, h5⟩, h5m⟩ := doMachineOp_okA (mop := Fl4SpecA64.cleanCacheRange_PoU (specPtr ptr)
        (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT)) (Fl4SpecA64.addrFromPPtr (specPtr ptr)))
        (machineOpLift_okA _) (ptSetA σu (specPtr ptr) t')
      have hm5 := h5m _ h5
      have J5' := J4s.of_msA (σ' := σ5) hm5
      have UQc : UnQ (ptSetA σu (specPtr ptr) t') σ5 := doMachineOp_unQ _ _ ((), σ5) h5
      have UQ5 : UnQ (stUpdA σ σ.curThread x .restart) σ5 := UQ.trans (UQz.trans UQc)
      have Q5m : QvA (stUpdA σ σ.curThread x .restart) σ5 := UQ5.1
      have I5m : InvXA (stUpdA σ σ.curThread x .restart) σ5 := UQ5.2.toX
      have hk5 : (σ5.kheap : _) = (ptSetA σu (specPtr ptr) t').kheap := by
        obtain ⟨ms, e⟩ := hm5
        have e' : σ5 = _ := e
        rw [e']
      have hok' : CapObjOkA { Z with T2 := Z.T2 \ {ptr} } (.PageTable ptr false 0#u64 0#u64) :=
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by cases h), trivial⟩
      obtain ⟨s5, σ6, hsc, ⟨c', heq', hg⟩, hσ6, HSu, J6, T6⟩ := setcap_core2TA hT' E0 RS J5' 
        ((hOS1.trans' hk2).trans' hk3) (hks3.trans hks2') (hcpu3.trans hcpu2') cte hab hcap hEnc hca
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok' (fun h => by cases h) (fun h => by cases h) hTr0 hnul0
        (PtSrcA.unmPtA ⟨fun hS => (E0.j.1.ext.pgd ptr (Or.inl hpT)).1 (Or.inr (Or.inl hS)), fun h => h.2 rfl⟩)
        (hptw := PtSetE.unmapHolder (by rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA hx, hcap]) (fun y hy hne mp a v => by
          rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA (RS.sub y hy)]; exact hno y (RS.sub y hy) hne mp a v))
      obtain ⟨asid', va', rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp heq'
      have hperf : ((), σ6) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
          .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 :=
        perfPtUnmapN_memA (p := specPtr ptr) (asid := BitVec.ofNat 16 asid.val) (v := va.bv) (cte := cte)
          (σz := ptSetA σu (specPtr ptr) t') (ac := .pageTableCap (specPtr ptr) .normalPtT (some (asid', va'))) hσu hrun0 h5 hg rfl hσ6
      have J6' := J6.of_arA hAR
      have hdec' : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
          (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s5, a') := by
        rw [pt_unmap_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, heq, bind_ok]
        refine (then_setcapA (then_zeroA hu ptr) hsc).trans ?_
        rw [hfa', bind_ok]
      obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x s5 σ6 a' hk hdec' hperf
      have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
      have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
      obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
      have hpl : ptr.val < 2 ^ 64 := ptr.bv.isLt
      have hfit : ptr.val + (4096#u64 : U64).val ≤ 2 ^ 64 := by
        show ptr.val + 4096 ≤ 2 ^ 64; simp only [Nat.reducePow] at hpl ⊢; omega
      have wU : WritesIn st s1 s2u (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) := by
        rcases hcase with rfl | ⟨q, hqS, j, hj, hal, rfl⟩
        · exact WritesIn.refl _ _
        · exact (writesIn_wr hal).mono fun b hb => ⟨q, j, Or.inr (Or.inr hqS), hj, hb⟩
      have wZ : WritesIn st s2u (L.zr s2u ptr 4096#u64) (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) :=
        WritesIn.monoA (writesIn_zrV (st := st) (s := s2u) (show ptr.val % 8 = 0 by omega) (by simp) hfit) fun b hb h => by
          obtain ⟨i, hi, e⟩ := peAF_ofRangeA hp4 hb h.1 h.2
          exact ⟨ptr, i, hxp, hi, e⟩
      have wV := wU.trans1 wZ
      have wS := writesIn_setCapA al_x al_x8 hsc
      have w2 := WritesIn.setCapCommA al_x al_x8 hen hs2 hsc wV
      have hk3' : L.ksb s5 = L.ksb s1 := wS.1.trans (hks3.trans hks2)
      have hcpu5 : L.cpu s5 = L.cpu s1 := wS.2.1.trans (hcpu3.trans hcpu2)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → VsR (L.ksb s1) Pt b :=
        fun b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link hq.sched hj
      have hzG : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          (∀ b, VsR (L.ksb s1) Pt' b → ¬ InOS OS b) → VsZ st (L.ksb s1) Pt' s1 s5 := fun Pt' hal hos b hb => by
        have hb1 := hal b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => hos b hb (slotWord_inOS hO hx h)
        rw [wS.mem_eq hb1 hns]
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨q, hqS, j, hj, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF q j = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsK : ∀ b, AsW (L.ksb s1) b → L.mem s5 b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j := fun ⟨q, j, hq, hj, e⟩ =>
          hq.offAs hT hj (by rw [← e, ← hks]; exact hb)
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
        exact (wS.mem_eq (vo.al b (Or.inr hb)) hns).trans (wV.mem_eq (vo.al b (Or.inr hb)) hnP)
      have vsT := VsTyR.zeroStepA hk3' hAsK (hzG _ vo.al vo.os) J1.sys.ent.vs
      have osk3 : OSKeep st OS s2 s5 :=
        osKeep_ofA hO fun w' hw' hin => w2.mem_eq hw' (fun hp => vr.os w' (Psp w' hp) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have capE3 : ∀ u ∈ OS, capA st s5 u = capA st s2 u := fun u hu => osk3.capA hu
      have hnew : capA st s5 (cslotAddrA cte) = .PageTable ptr false 0#u64 0#u64 := by rw [capE3 _ hx, hcx]
      have hkeep : ∀ u ∈ OS, u ≠ cslotAddrA cte → capA st s5 u = capA st s1 u := fun u hu e => by
        rw [capE3 u hu, hco u hu e]
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx, c1]; exact .pt ..
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have HS2 : VsSpecA σ2 σ6 := (VsSpecA.of_invX Q5m I5m).setCapCommA hσ2 hσ6
      have offT : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → ∀ t ∈ Z.T,
          b.val < t.val ∨ t.val + 4096 ≤ b.val := fun b hb t ht => by
        have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
        have := (q.omega b (vr.om b (Psp b hb))).2.1 t hth
        omega
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem s5 (wa t K) = L.mem s2 (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine w2.mem_eq (field_aligned hta (by omega) h8) (fun h => ?_)
        have := offT _ h t ht
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2 s5 t := fun t ht => by
        refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
        · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
        · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
      have hj7' := hj7
      obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
      have hBw : ∀ b, ((∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) ∨ SlotWordA (cslotAddrA cte) b) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hp | hsl
        · exact Or.inl (Or.inl (vr.om b (Psp b hp)))
        · have hal : Aligned b := by rcases hsl with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal (Or.inr ⟨slotWord_inOS hO hx hsl, Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
      have hsp : ∀ q', SchedPageA st { Z with T2 := Z.T2 \ {ptr} } OS s5 q' → SchedPageA st Z OS s1 q' :=
        fun q' h => SchedPageA.backPtT2A (Z := Z) hnew hkeep hpT hT' h
      have G := JStage3A.keepGhostA (hw := Z.hw) (s' := s5) J1 hk3' hcpu5
      -- the new cap's table
      have hz5 : ∀ i : U64, i.val < 512 → L.mem s5 (peAF ptr i) = 0#u64 := fun i hi => by
        have hv : VsR (L.ksb s1) Pt (peAF ptr i) := vsW_pageA link hxp.sched hi
        rw [wS.mem_eq (vr.al _ hv) (fun h => vr.os _ hv (slotWord_inOS hO hx h))]
        exact hz0 i hi
      have htab : UnmTabA st { Z with T2 := Z.T2 \ {ptr} } m s5 σ6 .normalPtT ptr := by
        refine ⟨fun i hi => by rw [hz5 i hi]; unfold dBitA; rfl, ⟨t', ?_, hty', hinv'⟩,
          (TabOffA.ofExtT2 hEO E1.j.1.ext J.j.1.vs.yal hpT).of_ksA (hk3'.trans hks) (hcpu5.trans hcpu)⟩
        have h1 : (σ5).kheap (specPtr ptr) = some (.archObj (.pageTable t')) := by
          rw [hk5, ptSetA_kheap, if_pos rfl]
        exact HSu.keep h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
      refine ⟨s5, a', σ6, Z.hw, fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j, Ac',
        ⟨w2, fun Pt'' Ub'' vr'' link'' b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link'' hq.sched hj,
          fun b ⟨q, j, hq, hj, e⟩ hbuf => J1.bufOff.page b hbuf q hq.sched
            (core.num.U64.wrapping_mul j 8#u64) (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J6', ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk3']; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk3' vsT.2 J1.vsOk, bufVs_subA J1.bufVs hk3' vsT.2,
          W7.inv_of_capw J1.sq (wV.trans wS) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, hj7,
          fun h p0 bytes hp0 => h p0 bytes (JointObjectA.shrinkT2A (Z := Z) hT' hp0),
          fun h => ⟨h.vcpu, h.reply, h.asid, h.tvcpu, h.vcDeadRun, h.replyTcb⟩,
          fun h => ⟨fun u hu q0 b0 fi hc p0 bytes hp0 =>
            h.obj u hu q0 b0 fi hc p0 bytes (JointObjectA.shrinkT2A (Z := Z) hT' hp0), h.ks, h.idle, h.sep⟩,
          fun h => h,
          ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, G.1.vs, fun b hb => G.1.ext b (ExtFootE.shrinkT2A hT' hb)⟩,
          J1.s1, J1.ptH, SetsInHA.shrinkT2A (Z := Z) hT' G.2.2.1, G.2.2.2.1,
          fun q hq => TabOffA.shrinkT2A (Z := Z) hT' (G.2.2.2.2.1 q hq),
          ExtTabOffA.shrinkT2A (Z := Z) hT' G.2.2.2.2.2, hsy⟩, hdec', hperf, rfl⟩
      · rw [setCap_archA hσ6, setCap_archA hσ2]; exact Q5m.asidTable
      · intro p dv pg h
        have h1 : (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj (.dataPage dv pg)) :=
          HSs.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
        have h2 : (σ5).kheap p = some (.archObj (.dataPage dv pg)) := by
          rcases I5m p with e | ⟨o, o', a0, b0, hn⟩
          · exact e.trans h1
          · rw [h1] at a0
            have h3 : o = .dataPage dv pg := by
              have := Option.some.inj a0
              injection this with h4
              exact h4.symm
            subst h3
            exact absurd hn (by simp [ArchInvA])
        exact HSu.keep h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st hst2 (fun t ht => (J1.j.1.thT t).2 ht)
          HSs ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
          by_cases e1 : sbWordA t = cslotAddrA cte
          · rw [e1, hnew] at h; cases h
          · rw [hkeep _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · exact UnmPtSpecA.ofPtUnmMA (Z := { Z with T2 := Z.T2 \ {ptr} }) (Pt := Pt) hnew hkeep
          (fun q' hq i hi => hzG Pt vr.al vr.os _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
            by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
          (fun q hq => link q (SchedPageA.shrinkT2A st hT' hq)) hk3' hcpu5 I5m
          (fun q' ao h => HSu.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
          htab (J1.unmPt.shrinkT2A hT')
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk3']; exact J1.bufOff.vs b hb,
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨s2, σ2, s3, a3, σ3, hw, P, Ac', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, hdec, hperf, hhw⟩ := main
  subst hhw
  exact ⟨x, s3, a3, σ3, Ac', hk, hset, hdec, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩



end arm

end

end Fl4ProofsA64.P3
