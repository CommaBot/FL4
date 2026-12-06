/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMPageTableUnmap` arm of a final page-table cap mapped on an
FL4 root** (`pt_unmap_decJA`'s arm: a high window, or a Stage-2 root), for a table of the relation's Stage-1 tables
(`ptr ∈ Z.S1`, the first branch of `PtCapInA`). The shape is `P3/Stage3ArmPtUnmMA`'s: FL4's Ext unmap writes a zero
into one table page word (`unmap_post2JA`) or nothing, the 512 words of the table are zeroed, then the slot is
rewritten; the spec's `extUnmapTable` invalidates one entry of an arch object (`InvXA`), the 512 `store_pte`s are
`UnQ` steps, then the cap write. `S1` shrinks to `Z.S1 \ {ptr}` (E5: the high-window hit lemma `unmap_page_table_hitXA` shows no reachable
descriptor names `ptr` afterwards).

* `ArchInvA.trans`, `InvXA.trans`; `perform_tabUnmapXB`: `perform_tabUnmapXA` with the spec step shown `QvA` and
  `InvXA`.
* **`JStage3A.ptUnmapXA`**: arm hypotheses as `ptUnmapS1A` (`SysL`, `BXI` at some `Ac'`, `UserOK`, J7 at the final
  state).

Not covered: `ptr ∈ Z.T2` (Architect ruling 20:03Z: shrink `T2` through the generalised `of_capVsA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmPtUnmMA
import Fl4ProofsA64.P3.Stage3ArmFrUnmXA
import Fl4ProofsA64.P3.VsUnmapHitXA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem ArchInvA.trans {a b c : Fl4SpecA64.ArchKernelObj} (h1 : ArchInvA a b) (h2 : ArchInvA b c) :
    ArchInvA a c := by
  cases a with
  | asidPool f => cases b <;> exact absurd h1 (by simp [ArchInvA])
  | pageTable t =>
    obtain ⟨t', rfl, ty1, ap1⟩ := ArchInvA.pt h1
    obtain ⟨t'', rfl, ty2, ap2⟩ := ArchInvA.pt h2
    exact ⟨ty2.trans ty1, fun i => (ap2 i).elim (fun h => (ap1 i).imp (h.trans ·) (h.trans ·)) Or.inr⟩
  | dataPage dv sz => cases b <;> exact absurd h1 (by simp [ArchInvA])
  | vcpu v => cases b <;> exact absurd h1 (by simp [ArchInvA])
  | ext x =>
    cases x with
    | stage2Root e =>
      obtain ⟨e', rfl, ap1⟩ := ArchInvA.s2 h1
      obtain ⟨e'', rfl, ap2⟩ := ArchInvA.s2 h2
      exact fun j => (ap2 j).elim (fun h => (ap1 j).imp (h.trans ·) (h.trans ·)) Or.inr
    | highVSpace e =>
      obtain ⟨e', rfl, ap1⟩ := ArchInvA.hi h1
      obtain ⟨e'', rfl, ap2⟩ := ArchInvA.hi h2
      exact fun j => (ap2 j).elim (fun h => (ap1 j).imp (h.trans ·) (h.trans ·)) Or.inr

theorem InvXA.trans {a b c : Fl4SpecA64.State Unit} (h1 : InvXA a b) (h2 : InvXA b c) : InvXA a c := fun q => by
  rcases h1 q with e1 | ⟨o, o', a1, b1, i1⟩
  · rcases h2 q with e2 | ⟨u, u', a2, b2, i2⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨u, u', e1.symm.trans a2, b2, i2⟩
  · rcases h2 q with e2 | ⟨u, u', a2, b2, i2⟩
    · exact Or.inr ⟨o, o', a1, e2.trans b1, i1⟩
    · rw [b1] at a2
      have e : o' = u := by
        have h3 := Option.some.inj a2
        injection h3
      subst e
      exact Or.inr ⟨o, u', a1, b2, ArchInvA.trans i1 i2⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

set_option maxHeartbeats 2000000 in
/-- **`perform_tabUnmapXA` with the spec step shown to invalidate entries only** (module docstring). -/
theorem perform_tabUnmapXB {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) (k : Fl4SpecA64.ExtRootKind)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k) (hk1 : k ≠ .stage1)
    (slot : Fl4SpecA64.CslotPtr) :
    ∃ σu fk, ArchFlE ar a fk ∧
      Fl4SpecA64.performExtVSpace (Z := Unit)
          (.tableUnmap k (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) slot) σ =
        (Fl4Spec.NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
            (Fl4SpecA64.uptoEnumStep (specPtr pt) (specPtr pt + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
              (specPtr pt + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) >>= fun _ => do
          Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.updateMapData
            (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) none)) slot
          return ([] : List Fl4SpecA64.Data)) σu ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk (vspace.unmap_page_table st ar s a asid va pt) ({((), σu)}, False) ∧
      QvA σ σu ∧ InvXA σ σu := by
  rcases unmap_page_tableXGE R E hK hT hX hIpa h16 va pt with ⟨hn, -, -⟩ | ⟨k', fk, -, hfk, hF, hU⟩
  · rcases hn with h | h <;> rw [h] at hk
    · cases hk
    · exact (hk1 (Option.some.inj hk).symm).elim
  have hz := perform_tabUnmapZA (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv) (p := specPtr pt)
    (slot := slot) k .normalPtT
  have e : extUnmapTableStX σ k' (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) =
      extUnmapTableStX σ k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) :=
    sing_stA (hF.symm.trans (fl4FinaliseCap_pt_runX hk hk1))
  refine ⟨_, fk, hfk, hz, ?_, extUnmapTableStX_invX σ k _ _ _⟩
  rw [extUnmapTable_runX, e] at hU
  exact hU

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMPageTableUnmap` arm of a final page-table cap of a Stage-1 table mapped on an FL4 root**
(module docstring): FL4's decode succeeds, the spec performs `performExtVSpace`'s `tableUnmap`, and the record holds at
the final state. The final-state facts owed at T3 (`SysL`, `BXI` at some `Ac'`, `UserOK`, J7) are the arm hypothesis
`fin`. -/
theorem JStage3A.ptUnmapXA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (ptr asid va : U64)
    (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
    (k : Fl4SpecA64.ExtRootKind) (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hkR1 : k ≠ .stage1)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (a' : A),
      σ.kheap σ.curThread = some (.tcb x) →
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') →
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with S1 := Z.S1 \ {ptr} } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  have hp4 : ptr.val % 4096 = 0 := J.j.1.vs.al_mod hpS.1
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
  have hS' : Z.S1 \ {ptr} ⊆ Z.S1 := fun _ h => h.1
  have hlv : Z.Lv ptr ≠ 0 := Nat.pos_iff_ne_zero.1 hpS.2
  have hok' : CapObjOkA { Z with S1 := Z.S1 \ {ptr} } (.PageTable ptr false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have main := J1.of_capVsFrameGA
    (hS := fun y hy e p0 a0' v0' hc hq => ⟨⟨hq.1, fun h => by
      have e0 := Set.mem_singleton_iff.1 h
      subst e0
      exact hno1 y (RS.sub y hy) e true a0' v0' hc⟩, hq.2⟩)
    (hptw := PtSetE.unmapHolder (by rw [capAtA_eq]; exact c1) (fun y hy hne mp a v => by
      rw [capAtA_eq, hOS1.capA (RS.sub y hy)]; exact hno y (RS.sub y hy) hne mp a v))
    (hT2 := fun _ _ _ _ _ _ _ h => h)
    (hpt := fun _ _ _ h => by cases h) (S1' := Z.S1 \ {ptr}) (T2' := Z.T2) (Zl' := Z.Lv) (Sh2' := Z.Sh2)
    (Tb' := Tb) (Lv' := Lv)
    (Q := fun s' a' σ' hw => vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length
        (cslotAddrA cte) (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s', a') ∧
      (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .PageTable ptr false 0#u64 0#u64) (by rw [c1]; exact .pt ..) hok hirq hsci (Pj := False) (fun h => h.elim)
    (fun s2 σ2 hs2 hσ2 HSs w jxP hst2 hcx => by
      have hkR' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some k := by
        rw [asidRootKind_stUpdA hk]; exact hkR
      obtain ⟨σu, fk, hfk, hperfE, hU, QU, IU⟩ := perform_tabUnmapXB (ar := ar) (a := a) E1.j.1.vs E1.j.1.ext
        (by rw [hks]; exact hK) (by rw [hks]; exact hT) E1.j.2.2.1.obj hIpa h16 va ptr k hkR' hkR1 cte
      obtain ⟨s2u, fa, hfl, hu, J2, hk2, hks2, hcpu2, hcase⟩ := unmap_post2JA hfk E1.j
        (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks hcpu)
        (hEO.of_ksA hks hcpu) E1.sys.ent.os hpOS hU
      have hks2' : L.ksb s2u = L.ksb s := hks2.trans hks
      have hcpu2' : L.cpu s2u = L.cpu s := hcpu2.trans hcpu
      have hN2 : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2u c o) :=
        fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact hN c hc o h1 h2
      obtain ⟨t', hty', hinv', hrun0, hz0, J5, hk3, hks3, hcpu3⟩ := zero_post2A J2
        (FootA.aligned J2.1 hN2 E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks2' hcpu2')
        (hEO.of_ksA hks2' hcpu2') (by rw [hks2']; exact hK) (by rw [hks2']; exact hT) hO hpOS (Or.inl hpS)
      obtain ⟨a', hfa', hAR⟩ := spec_ex_fd (hfl.arA K J5.1.ar)
      have hpl : ptr.val < 2 ^ 64 := ptr.bv.isLt
      have hfit : ptr.val + (4096#u64 : U64).val ≤ 2 ^ 64 := by
        show ptr.val + 4096 ≤ 2 ^ 64; simp only [Nat.reducePow] at hpl ⊢; omega
      have wU : WritesIn st s1 s2u (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) := by
        rcases hcase with rfl | ⟨q, j, hq, hj, hal, rfl⟩
        · exact WritesIn.refl _ _
        · exact (writesIn_wr hal).mono fun b hb => ⟨q, j, hq, hj, hb⟩
      have wZ : WritesIn st s2u (L.zr s2u ptr 4096#u64) (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) :=
        WritesIn.monoA (writesIn_zrV (st := st) (s := s2u) (show ptr.val % 8 = 0 by omega) (by simp) hfit) fun b hb h => by
          obtain ⟨i, hi, e⟩ := peAF_ofRangeA hp4 hb h.1 h.2
          exact ⟨ptr, i, Or.inr (Or.inr hpS.1), hi, e⟩
      have wV := wU.trans1 wZ
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → VsR (L.ksb s1) Pt b :=
        fun b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link hq.sched hj
      have hTO1 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s1 q := fun q hq => (hTO q hq).of_ksA hks hcpu
      have hEO1 : ExtTabOffA (L := L) Z m s1 := hEO.of_ksA hks hcpu
      have hpoolPage : ∀ p' ∈ Z.Pp, ∀ lo : U64, lo.val < 512 → ∀ q' j' : U64, XqA Z q' → j'.val < 512 →
          peAF p' lo ≠ peAF q' j' := fun p' hp' lo hl q' j' hq' hj' e => by
        rcases hq' with h | ⟨y, hy, e'⟩ | h
        · exact hEO1.mem q' (Or.inl h) j' hj' (by rw [← e]; exact .nslot _ (.vs _ (.pool p' lo hp' hl)))
        · exact hEO1.mem q' (Or.inr ⟨y, hy, e'⟩) j' hj' (by rw [← e]; exact .nslot _ (.vs _ (.pool p' lo hp' hl)))
        · exact (hTO1 q' h).mem j' hj' (by rw [← e]; exact .nslot _ (.vs _ (.pool p' lo hp' hl)))
      have hzGz : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          VsZ st (L.ksb s1) Pt' s1 (L.zr s2u ptr 4096#u64) := fun Pt' hal b hb => by
        have hb1 := hal b hb
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨q, j, hq, hj, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF q j = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsKz : ∀ b, AsW (L.ksb s1) b → L.mem (L.zr s2u ptr 4096#u64) b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j := fun ⟨q, j, hq, hj, e⟩ =>
          hq.offAs hT hj (by rw [← e, ← hks]; exact hb)
        exact wV.mem_eq (vo.al b (Or.inr hb)) hnP
      have hVsR : ∀ t, S1TabA Z.S1 Z.Y t → ∀ i : U64, i.val < 512 → VsR (L.ksb s1) Pt (peAF t i) := fun t ht i hi => by
        rcases ht with ht | ⟨y, hy, rfl⟩
        · exact vsW_pageA link (Or.inr (Or.inl ht)) hi
        · exact vsW_pageA link (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))))))) hi
      have hZ5 := hzGz Pt vr.al
      have hm5z : ∀ b, S1EntryA Z.Pp Z.S1 Z.Y (L.mem (L.zr s2u ptr 4096#u64)) (L.ksb s1) b →
          L.mem (L.zr s2u ptr 4096#u64) b = L.mem s1 b ∨ NotTabA (L.mem (L.zr s2u ptr 4096#u64) b) := by
        rintro b ⟨tag, sh, t, i, -, htb, -, hi, rfl⟩
        rcases hZ5 _ (hVsR t htb i hi) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h]; decide)
      have hA5z : ∀ b, AsidWordsA Z.Pp (L.ksb s1) b → L.mem (L.zr s2u ptr 4096#u64) b = L.mem s1 b := by
        rintro b (⟨hi', hh, rfl⟩ | ⟨p', lo, hp', hl, rfl⟩)
        · exact hAsKz _ (atAF_asWA hh)
        · have hv' : VsR (L.ksb s1) Pt (peAF p' lo) := vsW_pageA link (Or.inl hp') hl
          exact wV.mem_eq (vr.al _ hv') (fun ⟨q', j', hq', hj', e⟩ => hpoolPage p' hp' lo hl q' j' hq' hj' e)
      have hks4 : L.ksb (L.zr s2u ptr 4096#u64) = L.ksb s1 := hks3.trans hks2
      have hnoZ : ∀ w', S1EntryA Z.Pp (Z.S1 \ {ptr}) Z.Y (L.mem (L.zr s2u ptr 4096#u64)) (L.ksb (L.zr s2u ptr 4096#u64)) w' →
          (L.mem (L.zr s2u ptr 4096#u64) w' &&& 3#u64) = 3#u64 → dTabA (L.mem (L.zr s2u ptr 4096#u64) w') ≠ ptr := by
        intro w' hw' hv hd
        have hT1 : Z.S1 \ {ptr} ⊆ Z.S1 := fun _ h => h.1
        rw [hks4] at hw'
        obtain ⟨tag, sh, t, i, hpath5, htb, h12, hi, hwe⟩ := hw'.monoS1 hT1
        subst hwe
        have hent5 : S1EntryA Z.Pp Z.S1 Z.Y (L.mem (L.zr s2u ptr 4096#u64)) (L.ksb s1) (peAF t i) :=
          ⟨tag, sh, t, i, hpath5, htb, h12, hi, rfl⟩
        have hpath1 : VsPathA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s1) tag sh t := hpath5.shrink hA5z hm5z
        have hf : L.mem (L.zr s2u ptr 4096#u64) (peAF t i) = L.mem s1 (peAF t i) := eqOfValidA (hm5z _ hent5) hv
        have hv1 : (L.mem s1 (peAF t i) &&& 3#u64) = 3#u64 := by rw [← hf]; exact hv
        have hd1 : dTabA (L.mem s1 (peAF t i)) = ptr := by rw [← hf]; exact hd
        have hent1 : S1EntryA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s1) (peAF t i) :=
          ⟨tag, sh, t, i, hpath1, htb, h12, hi, rfl⟩
        obtain ⟨raw, hact, hrest⟩ := J1.j.1.vsu.s1 (cslotAddrA cte) (hab.isSlot J.j.1.place) ptr asid va c1' hpS.1
          tag sh t i hpath1 htb h12 hi hv1 hd1
        have hvr := vspaceForAsid_of_activeA J1.j.1.vs h16 hact
        rcases hrest with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
        · exfalso
          obtain ⟨t0, hk0, -⟩ := J1.j.1.vs.pt raw hr
          rw [untagA_of h0] at hvr
          have hkk := asidRootKind_ofE hvr
          rw [rootKind_ptA hk0, hkR'] at hkk
          exact hkR1 (Option.some.inj hkk)
        · obtain ⟨l1, hk1, -⟩ := J1.j.1.vs.high (untagA raw) hy2
          have hkh : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some .high := by
            rw [asidRootKind_ofE hvr, rootKind_highA hk1]
          have hit := unmap_page_table_hitXA (ar := ar) (s := s1) (a := a) E1.j.1.vs E1.j.1.ext J1.j.1.vsu.forest
            E1.j.2.2.1.obj h16 hkh va ptr hpS.1 hact h2 hy2 hws hent1 hv1 hd1
          have h1 : (do let a1 ← ar.invalidate_high_vspace a (untagA raw); ok (L.wr s1 (peAF t i) 0#u64, a1) : Result (S × A)) =
              ok (s2u, a') := by
            rw [← hit, hu, hfa', bind_ok]
          obtain ⟨a1, -, h2'⟩ := bind_eq_ok h1
          have hs2u : L.wr s1 (peAF t i) 0#u64 = s2u := congrArg Prod.fst (okinj h2')
          have hal := peAF_alignedA (S1TabA.mod4k J1.j.1.vs htb) hi
          have e5 : L.mem (L.zr s2u ptr 4096#u64) (peAF t i) = 0#u64 := by
            rcases zr_caseA (st := st) (s := s2u) hp4 hal with e | e
            · exact e
            · rw [e, ← hs2u]; exact L.mem_wr_same hal
          rw [e5] at hv
          exact absurd hv (by decide)
      have J5s := J5.shrinkS1A hlv hnoZ
      have UQz : UnQ σu (ptSetA σu (specPtr ptr) t') := by
        have hm0 := OutQ.mapMx UnQ.refl trQ (fun sl => storePte_unQ .normalPtT sl)
          (Fl4SpecA64.uptoEnumStep (specPtr ptr) (specPtr ptr + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu ((), ptSetA σu (specPtr ptr) t')
        rw [hrun0] at hm0
        exact hm0 (Set.mem_singleton _)
      have Q5 : QvA (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := QU.trans UQz.1
      have I5 : InvXA (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := IU.trans UQz.2.toX
      obtain ⟨s5, σ6, hsc, -, hσ6, HSu, J6, T6⟩ := setcap_core2SA hS' E0 RS J5s
        ((hOS1.trans' hk2).trans' hk3) (hks3.trans hks2') (hcpu3.trans hcpu2') cte hab hcap hEnc hca
        (hptw := PtSetE.unmapHolder (by rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA hx, hcap]) (fun y hy hne mp a v => by
          rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA (RS.sub y hy)]; exact hno y (RS.sub y hy) hne mp a v))
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok' (fun h => by cases h) (fun h => by cases h) hTr0 hnul0
        (PtSrcA.unmPtA ⟨fun h => h.2 rfl, fun h => (E0.j.1.ext.pgd ptr (Or.inl h)).1 (Or.inr (Or.inl hpS.1))⟩)
      have hperf : (([] : List Fl4SpecA64.Data), σ6) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k
          (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte)
          (stUpdA σ σ.curThread x .restart)).1 := by
        rw [hperfE, nd_bind_oneD hrun0]
        exact ⟨((), σ6), hσ6, rfl⟩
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
      have wS := writesIn_setCapA al_x al_x8 hsc
      have w2 := WritesIn.setCapCommA al_x al_x8 hen hs2 hsc wV
      have hk3' : L.ksb s5 = L.ksb s1 := wS.1.trans (hks3.trans hks2)
      have hcpu5 : L.cpu s5 = L.cpu s1 := wS.2.1.trans (hcpu3.trans hcpu2)
      have hzG : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          (∀ b, VsR (L.ksb s1) Pt' b → ¬ InOS OS b) → VsZ st (L.ksb s1) Pt' s1 s5 := fun Pt' hal hos b hb => by
        have hb1 := hal b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => hos b hb (slotWord_inOS hO hx h)
        rw [wS.mem_eq hb1 hns]
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨q, j, hq, hj, hal', rfl⟩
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
      have HS2 : VsSpecA σ2 σ6 := (VsSpecA.of_invX Q5 I5).setCapCommA hσ2 hσ6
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
      have hsp : ∀ q', SchedPageA st { Z with S1 := Z.S1 \ {ptr} } OS s5 q' → SchedPageA st Z OS s1 q' := fun q' h =>
        SchedPageA.backPtA hnew hkeep hpS.1 (SchedPageA.shrinkS1A st hS' h)
      have G := JStage3A.keepGhostA (hw := Z.hw) (s' := s5) J1 hk3' hcpu5
      -- the new cap's table
      have hz5 : ∀ i : U64, i.val < 512 → L.mem s5 (peAF ptr i) = 0#u64 := fun i hi => by
        have hv : VsR (L.ksb s1) Pt (peAF ptr i) := vsW_pageA link (Or.inr (Or.inl hpS.1)) hi
        rw [wS.mem_eq (vr.al _ hv) (fun h => vr.os _ hv (slotWord_inOS hO hx h))]
        exact hz0 i hi
      have htab : UnmTabA st { Z with S1 := Z.S1 \ {ptr} } m s5 σ6 .normalPtT ptr := by
        refine ⟨fun i hi => by rw [hz5 i hi]; unfold dBitA; rfl, ⟨t', ?_, hty', hinv'⟩,
          (TabOffA.shrinkS1A (hTO ptr hpS.1)).of_ksA (hk3'.trans hks) (hcpu5.trans hcpu)⟩
        have h1 : (ptSetA σu (specPtr ptr) t').kheap (specPtr ptr) = some (.archObj (.pageTable t')) := by
          rw [ptSetA_kheap, if_pos rfl]
        exact HSu.keep h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
      refine ⟨s5, a', σ6, Z.hw, fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j, Ac',
        ⟨w2, fun Pt'' Ub'' vr'' link'' b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link'' hq.sched hj,
          fun b ⟨q, j, hq, hj, e⟩ hbuf => J1.bufOff.page b hbuf q hq.sched
            (core.num.U64.wrapping_mul j 8#u64) (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J6', ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk3']; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk3' vsT.2 J1.vsOk, bufVs_subA J1.bufVs hk3' vsT.2,
          W7.inv_of_capw J1.sq (wV.trans wS) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, J7A.shrinkS1A hS' (fun _ h => h) hj7,
          fun h p0 bytes hp0 => h p0 bytes (JointObjectA.monoS1A hS' hp0),
          fun h => { h with },
          fun h => ⟨fun u hu q0 b0 fi hc p0 bytes hp0 =>
            h.obj u hu q0 b0 fi hc p0 bytes (JointObjectA.monoS1A hS' hp0), h.ks, h.idle, h.sep⟩,
          fun h => h,
          ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, fun b hb => G.1.vs b (VsFootA.monoS1 hS' hb), G.1.ext⟩,
          fun _ h => J1.s1 h.1, fun q hq => J1.ptH q (by rcases hq with h | h; exact Or.inl h; exact Or.inr h.1),
          SetsInHA.shrinkS1A hS' G.2.2.1, fun b hb => G.2.2.2.1 b (VsFootA.monoS1 hS' hb),
          fun q hq => TabOffA.shrinkS1A (G.2.2.2.2.1 q hq.1), ExtTabOffA.shrinkS1A G.2.2.2.2.2, hsy⟩, hdec', hperf, rfl⟩
      · rw [setCap_archA hσ6, setCap_archA hσ2]; exact Q5.asidTable
      · intro p dv pg h
        have h1 : (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj (.dataPage dv pg)) :=
          HSs.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
        have h2 : (ptSetA σu (specPtr ptr) t').kheap p = some (.archObj (.dataPage dv pg)) := by
          rcases I5 p with e | ⟨o, o', a0, b0, hn⟩
          · exact e.trans h1
          · rw [h1] at a0
            have h3 : o = .dataPage dv pg := by
              have := Option.some.inj a0
              injection this with h4
              exact h4.symm
            subst h3
            exact absurd hn (by simp [ArchInvA])
        exact HSu.keep h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st (fun t ht => (J1.j.1.thT t).2 ht)
          HSs ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
          by_cases e1 : sbWordA t = cslotAddrA cte
          · rw [e1, hnew] at h; cases h
          · rw [hkeep _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · exact UnmPtSpecA.ofPtUnmMA (Z := { Z with S1 := Z.S1 \ {ptr} }) (Pt := Pt) hnew hkeep
          (fun q' hq i hi => hzG Pt vr.al vr.os _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
            by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
          (fun q hq => link q (SchedPageA.shrinkS1A st hS' hq)) hk3' hcpu5 I5 (fun q' ao h => HSu.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
          htab J1.unmPt.shrinkS1A
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk3']; exact fun h' => J1.bufOff.vs b hb (VsFootA.monoS1 hS' h'),
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨s2, σ2, s3, a3, σ3, hw, P, Ac', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, hdec, hperf, hhw⟩ := main
  subst hhw
  exact ⟨x, s3, a3, σ3, Ac', hk, hset, hdec, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩


end

end

end Fl4ProofsA64.P3