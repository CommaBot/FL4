/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMPageUnmap` arm of a mapped frame cap on an FL4 root**
(`page_unmap_decJA`: a Stage-2 root, or a high window; FL4's `ept::unmap` / `unmap_page` against `performExtVSpace`'s
`extUnmapPage`, then the cap write). The shape is `P3/Stage3ArmFrUnmMA`'s: the Ext unmap writes a zero into one table
page word (a Stage-2 page, a window's level-1 page, or a Stage-1 table) or nothing, and the cap write commutes with it.

* `perform_pgUnmapXB`: `perform_pgUnmapXA` with the spec step shown to be `QvA` and `InvXA`
  (`P3/Stage3UnmapExtSpecA`: the Ext slot write invalidates one entry of an arch object).
* `unmap_post2JA`: `unmap_postJA` with the written word exported.
* **`JStage3A.frameUnmapXA`**: the arm; arm hypotheses as `frameUnmapS1A` (`SysL`, `BXI` at some `Ac'`, `UserOK`, J7 at
  the final state).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmFrUnmZA
import Fl4ProofsA64.P3.Stage3UnmapExtSpecA
import Fl4ProofsA64.P3.ExtVsPerfA
import Fl4ProofsA64.P3.UnmapDecJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The tables an Ext unmap may write: a Stage-2 page, a window's level-1 page, a Stage-1 table. -/
def XqA (Z : XSetsA) (q : U64) : Prop :=
  q ∈ S2PgE Z.X Z.T2 ∨ (∃ y ∈ Z.Y, q = wa y 4096#u64) ∨ q ∈ Z.S1

/-- Such a page is a scheduler-or-VSpace page. -/
theorem XqA.sched {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {OS : Set U64} {s : S} {q : U64}
    (h : XqA Z q) : SchedPageA st Z OS s q := by
  unfold SchedPageA
  rcases h with (h | ⟨r, hr, rfl | rfl⟩) | ⟨y, hy, rfl⟩ | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))))))
  · exact Or.inr (Or.inl h)

theorem XqA.offAs {Z : XSetsA} {kb : U64} (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 kb) {q j : U64} (hj : j.val < 512)
    (h : XqA Z q) : ¬ AsW kb (peAF q j) := by
  refine hT q j hj ?_
  rcases h with h | ⟨y, hy, e⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr ⟨y, hy, e⟩))
  · exact Or.inr (Or.inr (Or.inl h))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **`unmap_postJA` with the written word exported** (module docstring). -/
theorem unmap_post2JA {ar : machine.Arch A} {fk : S → Result (S × A)} (hfk : ArchFlE ar a fk) {u : Result (S × A)}
    {σu : Fl4SpecA64.State Unit} (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) (hpOS : VsPgOffOSA Z OS)
    (h : ExtUnmapRelE Z.Pp Z.S1 Z.Lv Z.X Z.Y Z.T2 Z.Sh2 σ st s a fk u ({((), σu)}, False)) :
    ∃ (s2 : S) (fa : Result A), FlushE ar a fa ∧ u = (do let a1 ← fa; ok (s2, a1)) ∧
      JAtZAX (L := L) AR Z s2 a σu m ∧ OSKeep st OS s s2 ∧ L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧
      (s2 = s ∨ ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ Aligned (peAF q j) ∧ s2 = L.wr s (peAF q j) 0#u64) := by
  rcases h with ⟨hu, hW⟩ | ⟨w, σ', hu, hW, hR, hE, hw⟩
  · obtain rfl := sing_stA hW
    exact ⟨s, ok a, Or.inl rfl, by rw [hu, bind_ok], J, fun y _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩
  · obtain rfl := sing_stA hW
    have J1 := J.of_extClearA hfa hTO hEO hw hR hE
    obtain ⟨⟨q, j, hj, rfl, hq4, hq⟩, -⟩ := hw
    have hal' : Aligned (peAF q j) := peAF_alignedA (Nat.mod_eq_zero_of_dvd hq4) hj
    obtain ⟨fa, hfl, hfa'⟩ := hfk (L.wr s (peAF q j) 0#u64)
    exact ⟨_, fa, hfl, hu.trans hfa', J1, osKeep_ofA hO fun w' hw' hin => by
        rw [L.mem_wr _ _ _ _ hal' hw', if_neg fun (e : peAF q j = w') => hpOS q j hj hq (e ▸ hin)],
      L.ksb_wr _ _ _, L.cpu_wr _ _ _, Or.inr ⟨q, j, hq, hj, hal', rfl⟩⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

set_option maxHeartbeats 2000000 in
/-- **`perform_pgUnmapXA` with the spec step shown to invalidate entries only** (module docstring). -/
theorem perform_pgUnmapXB {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights) (dev : Bool)
    (k : Fl4SpecA64.ExtRootKind)
    (hk : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (slot : Fl4SpecA64.CslotPtr) :
    ∃ σu fk, ArchFlE ar a fk ∧
      Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) slot) σ =
        (do Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.extUnmappedFrame (absFrameE isEpt (specPtr pptr)
              Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))) slot
            return ([] : List Fl4SpecA64.Data)) σu ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
        (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
          else vspace.unmap_page st ar s a sz asid va pptr) ({((), σu)}, False) ∧
      QvA σ σu ∧ InvXA σ σu := by
  rcases unmap_frameXGE R E hK hT hX hIpa h16 sz va pptr isEpt hVa Rt dev true with
    ⟨he, hn, -, -⟩ | ⟨σ', fk, hfk, hF, hU⟩
  · obtain ⟨hs, hk1⟩ := hk he
    rcases hn with h | h <;> rw [h] at hs
    · cases hs
    · exact (hk1 (Option.some.inj hs).symm).elim
  refine ⟨σ', fk, hfk, ?_, hU, ?_⟩
  · cases isEpt with
    | true =>
      rw [show absFrameE true (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
        .ext (.stage2FrameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) from rfl,
        perform_pgUnmapS2A k]
      rw [show absFrameE true (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
        .ext (.stage2FrameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) from rfl,
        fl4FinaliseCap_s2frame_runX] at hF
      rw [sing_stA hF]
    | false =>
      obtain ⟨hs, hk1⟩ := hk rfl
      rw [show absFrameE false (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
        .frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) from rfl,
        perform_pgUnmapFrA k]
      rw [show absFrameE false (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
        .frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) from rfl] at hF
      cases k with
      | stage1 => exact (hk1 rfl).elim
      | stage2 =>
        rw [if_neg (by decide), sing_stA (hF.symm.trans (fl4FinaliseCap_frame_s2X hs))]
      | high =>
        rw [if_pos rfl, sing_stA (hF.symm.trans (fl4FinaliseCap_frame_runX hs))]
  · cases isEpt with
    | true =>
      rw [show absFrameE true (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
        .ext (.stage2FrameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) from rfl,
        fl4FinaliseCap_s2frame_runX] at hF
      have h1 := sing_stA hF
      first | (rw [← h1]; exact extUnmapPageStX_invX _ _ _ _ _ _) | (rw [h1]; exact extUnmapPageStX_invX _ _ _ _ _ _)
    | false =>
      obtain ⟨hs, hk1⟩ := hk rfl
      rw [show absFrameE false (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) =
        .frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)) from rfl] at hF
      cases k with
      | stage1 => exact (hk1 rfl).elim
      | stage2 =>
        have h1 := sing_stA (hF.symm.trans (fl4FinaliseCap_frame_s2X hs))
        first | (rw [h1]; exact ⟨QvA.refl _, InvXA.refl _⟩) | (rw [← h1]; exact ⟨QvA.refl _, InvXA.refl _⟩)
      | high =>
        have h1 := sing_stA (hF.symm.trans (fl4FinaliseCap_frame_runX hs))
        first | (rw [h1]; exact extUnmapPageStX_invX _ _ _ _ _ _) | (rw [← h1]; exact extUnmapPageStX_invX _ _ _ _ _ _)

end


section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMPageUnmap` arm of a mapped frame cap on an FL4 root** (module docstring). -/
theorem JStage3A.frameUnmapXA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (fp rt asid va : U64) (sz : capability.FrameSize)
    (dev isEpt : Bool) (h0 : asid ≠ 0#u64)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va) (k : Fl4SpecA64.ExtRootKind)
    (hkA : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (a' : A),
      σ.kheap σ.curThread = some (.tcb x) →
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') →
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
        (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
        (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  have hcap0 : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va := hcap
  have hVa : isEpt = false → VaOkE va := fun he' => by
    subst he'; exact J.j.1.vaOkE (hab.isSlot J.j.1.place) hcap0
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks hcpu
  have c1 : capA st s1 (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va := (hOS1.capA hx).trans hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA J1.j.1.st hab
  have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va := c1
  rw [c1'] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨h16a, -⟩, hov⟩, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s1) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [c1'] at hEnc0
  have hcan : CapRt.Canonical fp ∧ rt.val < 4 := by
    cases isEpt <;> (simp only [CapRt.EncWf] at hEnc0; exact ⟨hEnc0.1, hEnc0.2.1⟩)
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hcan.1, hcan.2, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64) (.archObjectCap (Fl4SpecA64.extUnmappedFrame (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, by cases isEpt <;> rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hpOS := VsPgOffOSA.of_apA E1.ap
  have hirq : CapOkA (stUpdA σ σ.curThread x .restart).interruptIrqNode cte (.archObjectCap (Fl4SpecA64.extUnmappedFrame (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))) := by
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
    · cases isEpt <;> cases hrel.2
    · cases isEpt <;> cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (Fl4SpecA64.extUnmappedFrame (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => by cases isEpt <;> simp [Fl4SpecA64.extUnmappedFrame, absFrameE, Fl4SpecA64.updateMapData] at e⟩
  have main := J1.of_capVsFrameA (hpt := fun _ _ _ h => by cases h)
    (Q := fun s' a' σ' hw => vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s', a') ∧
      (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
        (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .Frame fp sz rt dev false false 0#u64 0#u64) (by rw [c1]; exact .frame ..) hok hirq hsci (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    (fun s2 σ2 hs2 hσ2 HSs w jx hcx => by
      have hk' : isEpt = false → Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart)
          (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1 := fun he' => by
        rw [asidRootKind_stUpdA hk]; exact hkA he'
      obtain ⟨σu, fk, hfk, hperf, hU, QU, IU⟩ := perform_pgUnmapXB (ar := ar) (a := a) E1.j.1.vs E1.j.1.ext
        (by rw [hks]; exact hK) (by rw [hks]; exact hT) E1.j.2.2.1.obj hIpa h16 sz va fp isEpt hVa
        (vmRightsOfA rt) dev k hk' cte
      obtain ⟨s2u, fa, hfl, hu, J2, hk2, hks2, hcpu2, hcase⟩ := unmap_post2JA hfk E1.j
        (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks hcpu)
        (hEO.of_ksA hks hcpu) E1.sys.ent.os hpOS hU
      obtain ⟨s3, σ3, hsc, -, hσ3, HSu, J3, T3⟩ := setcap_core2A E0 RS J2 (hOS1.trans' hk2)
        (hks2.trans hks) (hcpu2.trans hcpu) cte hab hcap hEnc hca (UA.of_shapeA rfl fun h => by cases h) hok
        (fun h => by cases h) (fun h => by cases h) hTr0 hnul0 (PtSrcA.nopt fun _ _ _ _ h => by cases h)
      obtain ⟨a', hfa', hAR⟩ := spec_ex_fd (hfl.arA K J3.1.ar)
      have J3' := J3.of_arA hAR
      have hdec' : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
          (.Frame fp sz rt dev true isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') := by
        rw [page_unmap_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev isEpt call buf ex h0, heq, bind_ok]
        refine (then_setcapA hu hsc).trans ?_
        rw [hfa', bind_ok]
      have hperf' : (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
          (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
            (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 := by
        rw [hperf]; exact ⟨((), σ3), hσ3, rfl⟩
      obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x s3 σ3 a' hk hdec' hperf'
      have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
      have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
      obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
      have wU : WritesIn st s1 s2u (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) := by
        rcases hcase with rfl | ⟨q, j, hq, hj, hal, rfl⟩
        · exact WritesIn.refl _ _
        · exact (writesIn_wr hal).mono fun b hb => ⟨q, j, hq, hj, hb⟩
      have wS := writesIn_setCapA al_x al_x8 hsc
      have w2 := WritesIn.setCapCommA al_x al_x8 hen hs2 hsc wU
      have hk3 : L.ksb s3 = L.ksb s1 := wS.1.trans hks2
      have hcpu3 : L.cpu s3 = L.cpu s1 := wS.2.1.trans hcpu2
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q0⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → VsR (L.ksb s1) Pt b :=
        fun b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link hq.sched hj
      have hzG : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          (∀ b, VsR (L.ksb s1) Pt' b → ¬ InOS OS b) → VsZ st (L.ksb s1) Pt' s1 s3 := fun Pt' hal hos b hb => by
        have hb1 := hal b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => hos b hb (slotWord_inOS hO hx h)
        rw [wS.mem_eq hb1 hns]
        rcases hcase with rfl | ⟨q, j, hq, hj, hal', rfl⟩
        · exact Or.inl rfl
        · by_cases e : peAF q j = b
          · subst e; exact Or.inr (L.mem_wr_same hal')
          · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsK : ∀ b, AsW (L.ksb s1) b → L.mem s3 b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j := fun ⟨q, j, hq, hj, e⟩ =>
          hq.offAs hT hj (by rw [← e, ← hks]; exact hb)
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
        exact (wS.mem_eq (vo.al b (Or.inr hb)) hns).trans (wU.mem_eq (vo.al b (Or.inr hb)) hnP)
      have vsT := VsTyR.zeroStepA hk3 hAsK (hzG _ vo.al vo.os) J1.sys.ent.vs
      have osk3 : OSKeep st OS s2 s3 :=
        osKeep_ofA hO fun w' hw' hin => w2.mem_eq hw' (fun hp => vr.os w' (Psp w' hp) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have capE3 : ∀ u ∈ OS, capA st s3 u = capA st s2 u := fun u hu => osk3.capA hu
      have hbk : ∀ u ∈ OS, ∀ c, capA st s3 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
          capA st s1 u = c := fun u hu c hc hn => by
        by_cases e : u = cslotAddrA cte
        · subst e
          rw [capE3 _ hx, hcx] at hc
          exact absurd hc.symm (hn _ _ _ _ _ _ _ _)
        · rw [capE3 u hu, hco u hu e] at hc
          exact hc
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx, c1]; exact .frame ..
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have HS2 : VsSpecA σ2 σ3 := (VsSpecA.of_invX QU IU).setCapCommA hσ2 hσ3
      have offT : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → ∀ t ∈ Z.T,
          b.val < t.val ∨ t.val + 4096 ≤ b.val := fun b hb t ht => by
        have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
        have := (q0.omega b (vr.om b (Psp b hb))).2.1 t hth
        omega
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem s3 (wa t K) = L.mem s2 (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine w2.mem_eq (field_aligned hta (by omega) h8) (fun h => ?_)
        have := offT _ h t ht
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2 s3 t := fun t ht => by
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
      have hsp : ∀ q', SchedPageA st Z OS s3 q' → SchedPageA st Z OS s1 q' := fun q' h => SchedPageA.backA hbk h
      refine ⟨s3, a', σ3, Z.hw, fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j, Ac',
        ⟨w2, fun Pt'' Ub'' vr'' link'' b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link'' hq.sched hj,
          fun b ⟨q, j, hq, hj, e⟩ hbuf => J1.bufOff.page b hbuf q hq.sched
            (core.num.U64.wrapping_mul j 8#u64) (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J3', ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk3]; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk3 vsT.2 J1.vsOk, bufVs_subA J1.bufVs hk3 vsT.2,
          W7.inv_of_capw J1.sq (wU.trans wS) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, hj7, hsy⟩, hdec', hperf', rfl⟩
      · rw [setCap_archA hσ3, setCap_archA hσ2]; exact QU.asidTable
      · intro p dv pg h
        have h1 : (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj (.dataPage dv pg)) :=
          HSs.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
        have h2 : σu.kheap p = some (.archObj (.dataPage dv pg)) := by
          rcases IU p with e | ⟨o, o', a0, b0, hn⟩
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
          · rw [e1, capE3 _ hx, hcx] at h; cases h; rfl
          · rw [capE3 _ (sbS t ht), hco _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · exact UnmPtSpecA.ofFrUnmMA (Pt := Pt) hbk
          (fun q' hq i hi => hzG Pt vr.al vr.os _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
            by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
          link hk3 hcpu3 IU (fun q' ao h => HSu.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)) J1.unmPt
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk3]; exact J1.bufOff.vs b hb,
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨s2, σ2, s3, a3, σ3, hw, P, Ac', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, hdec, hperf, hhw⟩ := main
  subst hhw
  exact ⟨x, s3, a3, σ3, Ac', hk, hset, hdec, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩

end

end

end Fl4ProofsA64.P3
