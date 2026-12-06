/-
P3 (AArch64, Stage 4 line vsx-A): **`JStage3A` across a successful Stage-2 `ARMPageMap`** (`JStage3A.frameMapS2A`, at
`vspace::decode_page_map` with an `Ept` extra cap, i.e. `ept::map_frame`): the Stage-2 sibling of
`Stage3ArmFrMapHiA`. It inverts the code (`ept_map_invA`), takes the spec decode from `s2_map_frame_jA` / `s2At_memA`,
the lookup from `ept_lookup_slot_mapA`, the leaf descriptor from `s2_leaf_relA`, P1's `ept.map_frame.exactEffect` and
`frameMapExtCoreA` (cap write + one descriptor write into a Stage-2 table or root page), and J9 across the valid write
from `UnmPtSpecA.ofS2WrA` (words of unmapped caps are zero at the final state, P1's `unmZ`). The rights-denied branch
(`vm = kernel-only`, descriptor `0`) leaves the cap an unmapped plain frame.

Named premises: the arm's decode-site facts (`hrt`, `hres`, `hCn`); [P] `P0.ArchTotal`, `ArchPlat`, `S2IpaE`,
`ArchKeepsA`; `fin` (final-state facts owed at T3). The mapped cap's slot is a CNode slot (`hCn`, as for CNode Copy):
it is not a TCB's IPC-buffer slot, which keeps `BufNativeA`. No new premise kind. New module.
-/
import Fl4ProofsA64.P3.VsLeafShrA
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3MapExtCoreA
import Fl4ProofsA64.P3.Stage3MapS2UnmA
import Fl4ProofsA64.P3.CnSlotSbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}


private theorem s2IpaLimit_lt48A : s2IpaLimit.toNat < 2 ^ 48 := by
  unfold s2IpaLimit s2IpaBitsOf
  split_ifs <;> decide

private theorem mem_when_negD {P : Prop} [Decidable P] {e : SyscallError} {s s' : State Unit} {u : Unit}
    (h : (Except.ok u, s') ∈ ((NonDetE.whenE P (NonDetE.throwError e)).run s).1) : ¬ P := by
  unfold NonDetE.whenE at h
  split at h
  · have := Set.mem_singleton_iff.1 h
    simp at this
  · assumption

/-- **What a successful `decodeS2PageMapAt` checked**: an unmapped frame's last byte is inside the IPA space without
wrapping, a mapped frame's saved address is the one asked for. -/
private theorem s2At_boundA {cte : CslotPtr} {p : Fl4SpecA64.ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool}
    {mapped : Option (Asid × Fl4SpecA64.VSpaceRef)} {r : Fl4SpecA64.ObjRef} {asid : Asid} {va rm attr : Data}
    {σ σ' : State Unit} {iv : ExtVSpaceInvocation}
    (h : (Except.ok iv, σ') ∈ ((decodeS2PageMapAt (Z := Unit) cte p R sz dev mapped r asid va rm attr).run σ).1) :
    (mapped = none → ¬ (va + mask (pageBitsForSize sz) > s2IpaLimit ∨ va + mask (pageBitsForSize sz) < va)) ∧
    (∀ a v, mapped = some (a, v) → v = va) := by
  unfold decodeS2PageMapAt at h
  obtain ⟨u0, s0, h0, g⟩ := mem_bind_invD h
  obtain rfl := checkAlign_keepA h0
  cases mapped with
  | some w =>
    obtain ⟨a', v'⟩ := w
    dsimp only at g
    obtain ⟨u1, s1, h1, g1⟩ := mem_bind_invD g
    obtain rfl := mem_when_invD h1
    obtain ⟨u2, s2, h2, g2⟩ := mem_bind_invD g1
    have hn := mem_when_negD h2
    exact ⟨(fun h => by cases h), (fun a v e => by cases e; exact not_not.1 hn)⟩
  | none =>
    dsimp only at g
    obtain ⟨u1, s1, h1, g1⟩ := mem_bind_invD g
    exact ⟨(fun _ => mem_when_negD h1), (fun a v e => by cases e)⟩

private theorem s2SlotOkA {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {x : U64} {sl : ExtSlot} {sh : Nat}
    (h : SlotRelE (G2E T2 Sh2) (TopS2E X) x sl sh) : ExtSlotOkX σ sl := by
  rcases h with ⟨t, i, ⟨ht, -⟩, hi, rfl, rfl⟩ | ⟨r, j, hr, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, -⟩ := E.s2pt t ht
    cases pt with
    | vsRootPT _ => cases hty
    | normalPT f =>
      obtain ⟨hal, hb, -⟩ := slot_geomA .normalPtT (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hi
      exact ⟨hal, f, by rw [hb]; exact hk⟩
  · obtain ⟨es, hk, -⟩ := E.s2root r hr
    exact ⟨.stage2Root es, extObjAt_someX.2 hk⟩

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across a successful Stage-2 `ARMPageMap`** (module docstring). -/
theorem JStage3A.frameMapS2A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR) (hA : Fl4ProofsA64.P0.ArchTotal ar) (hPl : ArchPlat ar) (hIpa : S2IpaE ar a)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (hCn : ∃ pc, cte.1 = specPtr pc ∧ Z.th pc = some (.cnode cte.2.length))
    (fp rt asid va : U64) (sz : capability.FrameSize)
    (dev mp e : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (FP : FrPlA sz fp mp asid) (hemp : e = mp) (p1 asid1 va1 : U64) (mp1 : Bool) (h16 : asid1.val < 2 ^ 16)
    {x0 : U64} (hx0 : x0 ∈ OS) (hx0c : capA st s x0 = .Ept p1 0#u64 mp1 asid1 va1)
    (hrt : ept.root st s (.Ept p1 0#u64 mp1 asid1 va1) 1#u64 = ok (core.result.Result.Ok (p1, asid1)))
    (vaddr rightsMask vm attr : U64)
    (hvmRange : vm = capability.VM_KERNEL_ONLY ∨ vm = capability.VM_READ_ONLY ∨ vm = capability.VM_READ_WRITE)
    (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageMapAt (Z := Unit) cte (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va) (specPtr p1) (asidOfA asid1) vaddr.bv rightsMask.bv attr.bv)).run σ)
    {dc : capability.Cap} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (d : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s dc ex)
    {s3 : S} {a3 : A}
    (hres : ept.map_frame st ar s a p1 asid1 vaddr vm attr fp sz rt dev asid va (cslotAddrA cte) =
      ok (core.result.Result.Ok (), s3, a3))
    (fin : ∀ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) → (.ok (.extVSpace iv), σ) ∈ D.1 →
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have E0 := J.toJEntA
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hTr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hcap0 : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va := by rw [← capAtA_eq]; exact hcap
  obtain ⟨c0', -, hrel0⟩ := StateRelA.getAbsA E0.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨has16, hmz0, hmz1, _⟩, hov⟩, -⟩ := hrel0
  have hcanP : CapRt.Canonical fp := by
    have := CapRt.decodeF_encWf (L.mem s (cslotAddrA cte)).bv (L.mem s (wa (cslotAddrA cte) 8#u64)).bv
    change CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) at this
    rw [hcap] at this
    cases e <;> exact this.1
  -- the code
  obtain ⟨shift, ipaB, lu, cr, pa, ew, s1, s2', hsh, hib, hlu, hlsh, hcr, hpa, hew, hst1, hsc1, hinst⟩ :=
    ept_map_invA hres
  have h16_of_mp : mp = true → va.val < 2 ^ 48 := by
    intro hmp
    have he1 : e = true := hemp.trans hmp
    have := CapRt.decodeF_encWf (L.mem s (cslotAddrA cte)).bv (L.mem s (wa (cslotAddrA cte) 8#u64)).bv
    change CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) at this
    rw [hcap, he1] at this
    exact this.2.2.2
  have hshE : sz.bits = ok (psA sz) := by cases sz <;> rfl
  rw [hshE] at hsh
  obtain rfl := ok_inj_ff hsh
  rw [rights_readableA] at hcr
  have ecr := ok_inj_ff hcr
  have epa : core.num.U64.wrapping_sub fp layout.PPTR_BASE = pa := ok_inj_ff hpa
  subst epa
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => let ⟨es, hk, _⟩ := E0.j.1.ext.s2root r hr; ⟨es, hk⟩
  have hr0 := ept_rootA E0.j.1.vs hX p1 asid1 va1 1#u64 mp1 (lt_of_lt_of_eq h16 (by norm_num))
  rw [hrt] at hr0
  obtain ⟨-, hrX, ha1nz, hchk⟩ := (WP.spec_ok _).1 hr0
  have hactR := activeS2RootA_of_vspaceForAsid E0.j.1.vs hrX (vspaceForAsid_of_checkExtRootA (by decide) hchk)
  obtain ⟨nIpa, hnIpa, hnvIpa⟩ := hIpa
  obtain rfl : ipaB = nIpa := ok_inj_ff (hib.symm.trans hnIpa)
  -- the spec decode
  have h3 := s2_map_frame_jA K E0 RS hTO hEO hK hT ⟨ipaB, hnIpa, hnvIpa⟩ hTr hnul cte hab hos fp rt asid va sz dev mp e
    hcap FP hemp p1 asid1 vaddr vm attr hrX hactR ha1nz h16 hvmRange hvmEq hD
  rw [hres] at h3
  obtain ⟨inv, ⟨hmem, -⟩, -⟩ := (WP.spec_ok _).1 h3
  have hmem0 := hmem
  rw [hD] at hmem
  unfold NonDetE.liftME at hmem
  obtain ⟨iv, s4, hm1, hm2⟩ := mem_bind_invD hmem
  have einv : inv = .extVSpace iv := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.1 hm2)).1
  have hiv := s2At_memA hm1
  -- the lookup
  have hc1 := ept_lookup_slot_mapA E0.j.1.ext hrX hactR hnvIpa vaddr
  rw [hlu] at hc1
  obtain ⟨hlsh', hslR⟩ := (WP.spec_ok _).1 hc1
  have hsl : SlotRelE (G2E Z.T2 Z.Sh2) (TopS2E Z.X) lu.slot
      (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).shift :=
    hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)
  have hpsEq : (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).shift = pageBitsForSize (frameSizeOfA sz) := by
    rw [← hlsh', hlsh, pbfs_eqA]
  -- the descriptor, the new cap and the invocation, in one shape for both vm cases
  have hipa48 : vaddr.val < 2 ^ 48 := by
    have hb := s2At_boundA hm1
    cases mp
    · have hn := hb.1 rfl
      have h3 := s2IpaLimit_lt48A
      have a1 := BitVec.le_def.1 (BitVec.not_lt.1 (fun h => hn (Or.inl h)))
      have a2 := BitVec.le_def.1 (BitVec.not_lt.1 (fun h => hn (Or.inr h)))
      show vaddr.bv.toNat < 2 ^ 48
      omega
    · have hv : va.bv = vaddr.bv := hb.2 _ _ rfl
      have : va = vaddr := UScalar.eq_of_val_eq (congrArg BitVec.toNat hv)
      rw [← this]; exact h16_of_mp rfl
  obtain ⟨newC, newSC, pte, hEnc, hca, hnn, hUA, hok, hbn, hsc1', hinvEq, hpte, hnotPt, hewcase⟩ :
      ∃ (newC : capability.Cap) (newSC : Fl4SpecA64.ArchCap) (pte : PTE), CapRt.EncWf newC ∧
        CapRelA newC (.archObjectCap newSC) ∧ newC ≠ .Null ∧ UA newC (.Frame fp sz rt dev mp e asid va) ∧
        CapObjOkA Z newC ∧
        (∃ mp' e' a' v', newC = .Frame fp sz rt dev mp' e' a' v' ∧
          (e' = false ∨ ∀ t ∈ Z.T, sbWordA t ≠ cslotAddrA cte)) ∧
        obj.Slot.set_cap st (cslotAddrA cte) s1 newC = ok s2' ∧
        iv = .map newSC cte pte (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot ∧
        (DescRelE (G2E Z.T2 Z.Sh2) (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).shift ew pte ∧
          S2AttrE (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).shift ew pte) ∧
        (∀ ppn, pte ≠ .pageTablePTE ppn) ∧ (ew ≠ 0#u64 ∨ (ew = 0#u64 ∧ pte = .invalidPTE)) := by
    rcases hvmRange with rfl | hvm23
    · have hew0 : ew = 0#u64 := ok_inj_ff (hew.symm.trans (make_s2_leaf_zeroA _ _ _ _ _
        (by unfold capability.VM_KERNEL_ONLY capability.VM_READ_WRITE; decide)
        (by unfold capability.VM_KERNEL_ONLY capability.VM_READ_ONLY; decide)))
      subst hew0
      have hvmEmpty : maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv) = ∅ := by
        rw [← hvmEq]; unfold capability.VM_KERNEL_ONLY vmRightsOfA; rfl
      have hiv' := ((s2At_memA hm1).resolve_right (fun h => h.1 hvmEmpty)).2
      refine ⟨.Frame fp sz rt dev false false 0#u64 0#u64,
        .frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none, .invalidPTE, ?_, ?_, (by intro h; cases h),
        UA.of_shapeA rfl (by simp [isUtA]), ?_, ⟨_, _, _, _, rfl, Or.inl rfl⟩, ?_, hiv', ⟨descRelE_zero _ _, trivial⟩,
        (fun _ h => by cases h), Or.inr ⟨rfl, rfl⟩⟩
      · simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by decide, Or.inl (fun _ _ _ => by simp)⟩
      · exact ⟨⟨hr1, hr3, ⟨by decide, fun _ => rfl, by simp, by simp⟩, hov⟩, rfl⟩
      · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by cases h), fun h _ => (by cases h)⟩
      · simpa using hsc1
    · have hvmNE : maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv) ≠ ∅ := by
        rw [← hvmEq]
        intro h
        have hm : Rights.allowRead ∈ (∅ : Set Rights) := by
          rw [← h]
          rcases hvm23 with rfl | rfl <;> simp [vmRO_litA, vmRW_litA, vmRightsOfA, vmReadOnly, vmReadWrite]
        simp at hm
      have hiv' := ((s2At_memA hm1).resolve_left (fun h => hvmNE h.1)).2
      have hm := make_s2_leaf_valA (core.num.U64.wrapping_sub fp layout.PPTR_BASE) vm attr (psA sz) cr hvm23.symm
      rw [hew] at hm
      have hewv := (WP.spec_ok _).1 hm
      obtain ⟨hne0, hDesc, hAttr⟩ := s2_leaf_relA (G := G2E Z.T2 Z.Sh2) (R := vmRightsOfA rt) ecr.symm hvm23.symm hewv
        FP.al FP.pa
      have hpaSpec : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv = addrFromPPtr (specPtr fp) :=
        (addr_specA fp).symm
      rw [hpaSpec, ← hlsh, hlsh'] at hDesc hAttr
      have hsb : ∀ t ∈ Z.T, sbWordA t ≠ cslotAddrA cte := fun t ht =>
        cnSlot_ne_sbA J.j.1.place hCn.choose_spec.1 hCn.choose_spec.2 ((J.j.1.thT t).2 ht)
      have hb : (ew != 0#u64) = true := bne_iff_ne.2 hne0
      refine ⟨.Frame fp sz rt dev true true asid1 vaddr,
        .ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (asidOfA asid1, vaddr.bv))),
        makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) (vmRightsOfA vm) (vmRightsOfA rt)
          (frameSizeOfA sz), ?_, ?_, (by intro h; cases h), UA.of_shapeA rfl (by simp [isUtA]), ?_,
        ⟨_, _, _, _, rfl, Or.inr hsb⟩, ?_, ?_, ⟨hDesc, hAttr⟩, (fun _ h => by unfold makeUserPte at h; cases h),
        Or.inl hne0⟩
      · simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by omega, hipa48⟩
      · exact ⟨⟨hr1, hr3, ⟨h16, by simp, fun _ => ha1nz, fun _ => rfl⟩, hov⟩, rfl⟩
      · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · simp only [hb, if_neg hne0] at hsc1; exact hsc1
      · rw [hiv', ← hvmEq]
  -- the restart, the cap write and the install
  obtain ⟨x, s2, σ2, hk, hst, hset, hsc, hσ2, HSs, hksb2, -, hcpu2, -, hJ2, -⟩ :=
    restart_setcapJA E0 RS cte hab hos hEnc hca
      (hrt := RootSetA.of_noRoot (fun r hk => by
        obtain ⟨_, _, _, _, hc, -⟩ := hbn; rw [hc] at hk
        rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h))
      (hpt := Or.inl (PtSetA.of_noPt (fun r hk => by
        obtain ⟨_, _, _, _, hc, -⟩ := hbn; rw [hc] at hk
        obtain ⟨_, _, _, h⟩ := hk; cases h)))
  have es1 := ok_inj_ff (hst.symm.trans hst1)
  subst es1
  have es2 := ok_inj_ff (hsc.symm.trans hsc1')
  subst es2
  obtain ⟨J2, -⟩ := hJ2 hTr hnul hnn (by rw [hcap0]; intro h; cases h) (by rw [hcap0]; exact hUA) hok
    (PtSrcA.nopt fun _ _ _ _ h => by
      obtain ⟨_, _, _, _, e, -⟩ := hbn
      rw [e] at h; cases h)
  have hSlotAl : Aligned lu.slot := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
    · rw [hluEq]; exact peAF_alignedA (Nat.mod_eq_zero_of_dvd (E0.j.1.ext.tal t ht)) hi
    · rw [hluEq]; exact E0.j.1.ext.foot_alignedE E0.j.1.vs.yal _ (rootFootE hr0 (E0.j.1.ext.xal r0 hr0) (by
        have := s2GeomNumE.2.2.1; omega))
  have hI := install_s2_leaf_mapA (st := st) (s := s2) K J2.1.ar lu ew p1 asid1 vaddr fp attr dev hSlotAl
  rw [hinst] at hI
  obtain ⟨hW, hAR'⟩ := (WP.spec_ok _).1 hI
  have hExtOk : ExtSlotOkX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot := s2SlotOkA J2.1.ext hsl
  have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
    FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E0.sys.ent.bxi c hc o h1 h2)
      E0.scAl E0.ap.vcAl
  have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
  have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
  have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
  have hT2 : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
  -- J7's exact frame map
  have ev : ∀ (Pt Pp' Tb' Hr Te Kt : Set U64) (Lv' Re bits : U64 → Nat),
      S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits hPl.ipa s →
      (Ub : Set U64) → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      s3 = s ∨ ∃ tag f, S1aFrameMap st OS Pt Pp' hPl.ipa tag s s3 (cslotAddrA cte) f := by
    intro Pt Pp' Tb' Hr Te Kt Lv' Re bits R2 Ub vr
    have hp := ept.root.path R2 (.Ept p1 0#u64 mp1 asid1 va1) 1#u64
    rw [hrt] at hp
    have path : S1aPath st Pp' hPl.ipa s 1#u64 asid1 (s1aTopShift 1#u64 hPl.ipa) 0 p1 :=
      (WP.spec_ok _).1 hp (p1, asid1) rfl
    have h := ept.map_frame.exactEffect (ar := ar) (a := a) hA hPl R2 vr J.sys.ent.os hos d
      { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := e, asid := asid, vaddr := va }
      hcanP (by show rt.val < 4; omega) (fun sh hsh => by
        rw [hshE] at hsh
        obtain rfl := ok_inj_ff hsh
        have hal := FP.al
        have h12 : (psA sz).val = 12 ∨ (psA sz).val = 21 ∨ (psA sz).val = 30 := psA_valA sz
        dsimp only
        rcases h12 with h | h | h <;> rw [h, ws_valA] at hal <;> rw [h] <;> omega)
      (fun hne => by
        have hmp : mp = true := FP.mz.2 hne
        exact ⟨hemp.trans hmp, h16_of_mp hmp⟩) path vaddr vm attr
    rw [hres] at h
    rcases (WP.spec_ok _).1 h with e | e
    · exact Or.inl e
    · exact Or.inr ⟨_, _, e⟩
  have fin' : ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
      J7A st (J7R2A st ar hPl.ipa) Z H OS s3
        (extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte) m := by
    refine fin x iv _ hk (einv ▸ hmem0) ?_
    rw [hinvEq]
    unfold Fl4SpecA64.performExtVSpace
    have hst' : (Fl4SpecA64.storeExtSlot (Z := Unit) (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte >>=
        fun _ => pure ([] : List Fl4SpecA64.Data)) σ2 =
        ({([], extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte)}, False) := by
      rw [nd_bind_oneD (storeExtSlot_runX hExtOk pte)]; rfl
    exact ⟨((), σ2), hσ2, by dsimp only; rw [hst']; rfl⟩
  have hj7f := fin'.choose_spec.2.2.2.2
  have hz : ∀ u ∈ OS, ∀ (p : U64) (n : Nat), UnmCap (capA st s3 u) p n →
      ∀ k : U64, k.val < n → k.val % 8 = 0 → L.mem s3 (wa p k) = 0#u64 := by
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, r2f⟩ := hj7f
    obtain ⟨_, _, _, _, _, _, _, _, R2f, -, -⟩ := r2f
    exact fun u hu p n hu' k hk' h8 => R2f.core.lookup.zr u hu p n hu' k hk' h8
  have coreK := fun (q j : U64) (hq : XqA Z q) (hj : j.val < 512) (hal : Aligned (peAF q j))
      (hW' : ExtWordWriteA (st := st) s2 s3 (peAF q j) ew)
      (hJ3 : JAtZAX (L := L) AR Z s3 a3
        (extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte) m) hunm =>
    J.frameMapExtCoreA (s3 := s3) (a3 := a3) RS hnvm hK hT cte hab hcap0 (c := newC) hbn hEnc hca hok hq hj hal
      (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte hk hsc hσ2 hW' hJ3 hExtOk ev hunm
      fin'
  have hobjAt : ∀ s1 : S, JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s1 a (stUpdA σ σ.curThread x .restart) m →
      ∀ u ∈ OS, CapObjOkA Z (capA st s1 u) :=
    fun s1 J1 u hu => by
      by_cases h : IsSlotA Z.th u
      · exact J1.j.capObj h
      · rw [J1.j5.2.2 u hu h]; exact CapObjOkA.null Z
  have done : ∀ (pr : Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (([] : List Fl4SpecA64.Data), extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) (.map newSC cte pte
          (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot) (stUpdA σ σ.curThread x .restart)).1 ∧
      ∃ Ac' : Set U64, JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3
        (extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte) m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart)
          (extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte)),
      ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 :=
    fun ⟨h0, hp, Ac', Jf, Kf⟩ => ⟨x, iv, _, Ac', hk, hset, einv ▸ hmem0, by rw [hinvEq]; exact hp, Jf, Kf⟩
  rcases hsl with ⟨t, i, ⟨ht, hst'⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, hshEq⟩
  · -- a Stage-2 table
    have hW' : ExtWordWriteA (st := st) s2 s3 (peAF t i) ew := by rw [← hluEq]; exact hW
    have hpte' := hpte
    rw [← hst'] at hpte'
    have hta : t.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (E0.j.1.ext.tal t ht)
    have hsl' : extSlotObjX (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot = specPtr t := by
      rw [hslEq]; exact slotObjPtE hta hi
    have hJ3 : JAtZAX (L := L) AR Z s3 a3
        (extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte) m := by
      rw [hslEq]
      have hE3 := J2.1.ext.of_ptWriteMapE J2.1.vs.yal ht hi hpte' hW'.2.2 (fun ppn h => absurd h (hnotPt ppn))
      have hV3 := J2.1.vs.of_s2WriteE (mem' := L.mem s3) J2.1.ext (Or.inl ht) (J2.1.ext.tal t ht) hi
        (hT2 t i hi (Or.inl (Or.inl ht))) hK2 (fun b hb hne => by rw [hW'.2.2 b hb, if_neg (Ne.symm hne)])
        (Or.inl ht) (slotObjPtE hta hi) pte
      have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inl (Or.inl ht)) hW'.1 hW'.2.1
        (fun w hw hne => by rw [hW'.2.2 w hw, if_neg (Ne.symm (hne i hi))])
        (Or.inr (Or.inr (Or.inl ht))) (fun p hp =>
          kheap_writeX (by rw [slotObjPtE hta hi]; exact hp))
        (hshr_oneA (q := t) (i := i) (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) (fun w hw hne => by rw [hW'.2.2 w hw, if_neg (Ne.symm hne)])
          (fun h => by
            obtain ⟨pt0, hk0, -, -⟩ := J2.1.ext.s2pt t ht
            refine h.notTab_of_rel hE3 rfl ht hi (pt := Fl4SpecA64.ptUpd pt0 i.bv pte) ?_ (fun ppn e => hnotPt ppn ?_)
            · rw [extPtSetE hk0 (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi]; simp [ptSetA, setObjA]
            · rw [ptApply_updA pt0 hi hi, if_pos rfl] at e; exact e)
          (fun h => (s1Entry_offA J2.1.vs (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi
            (fun m => (J2.1.ext.pgd t (Or.inl ht)).1 (Or.inr (Or.inl m)))
            (fun y hy e => (J2.1.ext.pgd t (Or.inl ht)).1 (Or.inr (Or.inr ⟨y, hy, e⟩))) h).elim))
        (by rw [hW'.1]; exact hV3) hE3
      exact hJ'.of_arA hAR'
    have main := coreK t i (Or.inl (Or.inl ht)) hi (peAF_alignedA hta hi) hW' hJ3
      (fun s1 hOS1 hks hcpu J1 Pt link hbk hword hk31 hcpu31 hset' => by
        have hpgd := E0.j.1.ext.pgd t (Or.inl ht)
        refine UnmPtSpecA.ofS2WrA (Z := Z) (Pt := Pt) (o := specPtr t) (q := t) (j := i) hi hta hpgd
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))))))))
          (fun y hy e => hpgd.2 (specPtr_inj e ▸ hy)) (fun p hp => E0.j.1.vs.al_mod hp) E0.j.1.vs.yal
          (hobjAt s1 J1) hbk hz link hword hk31 hcpu31
          (fun x' ao hne h => hset' x' ao (by rw [hsl']; exact hne) h)
          (fun u hu p a' v hc ⟨es, k1, k2⟩ => by
            have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
            have hpX : p ∈ Z.X := (hobjAt s1 J1 u hu).2.1 p 0#u64 false a' v old
            have hne : specPtr p ≠ specPtr t := fun e' => (E0.j.1.ext.t2x t ht p hpX).1 (specPtr_inj e').symm
            exact ⟨es, hset' _ _ (by rw [hsl']; exact hne) k1, k2⟩)
          J1.unmPt)
    exact done ⟨main.1, main.2.1, main.2.2⟩
  · -- a Stage-2 root page
    have hj1k : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
    obtain ⟨q, j', hq, hj', hpeq⟩ := rootWordE (E0.j.1.ext.xal r0 hr0) hj1k
    have hqa : 4096 ∣ q.val := by
      rcases hq with h | h <;> rw [h]
      · exact al4kE (E0.j.1.ext.xal r0 hr0)
      · exact al4kHiE (E0.j.1.ext.xal r0 hr0)
    have hqm : q.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd hqa
    have hW0 : ExtWordWriteA (st := st) s2 s3 (peAF r0 j0) ew := by rw [← hluEq]; exact hW
    have hW' : ExtWordWriteA (st := st) s2 s3 (peAF q j') ew := by rw [← hpeq]; exact hW0
    have hpte' := hpte
    rw [hshEq] at hpte'
    have hsl' : extSlotObjX (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot = specPtr r0 := by
      rw [hslEq]; rfl
    have hJ3 : JAtZAX (L := L) AR Z s3 a3
        (extSlotWriteX σ2 (extLookupSlot σ s2Geom (specPtr p1) vaddr.bv).slot pte) m := by
      rw [hslEq]
      have hE3 := J2.1.ext.of_rootWriteMapE J2.1.vs.yal hr0 hj1k hpte' hW0.2.2 (fun ppn h => absurd h (hnotPt ppn))
      have hV3 := J2.1.vs.of_s2WriteE (mem' := L.mem s3) J2.1.ext (Or.inr ⟨r0, hr0, hq⟩) hqa hj'
        (hT2 q j' hj' (Or.inl (Or.inr ⟨r0, hr0, hq⟩))) hK2
        (fun b hb hne => by rw [hW0.2.2 b hb, if_neg (by rw [hpeq]; exact Ne.symm hne)])
        (Or.inr ⟨r0, hr0, Or.inl rfl⟩) (sl := .root (specPtr r0) j0.val) rfl pte
      have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inl (Or.inr ⟨r0, hr0, hq⟩)) hW'.1 hW'.2.1
        (fun w hw hne => by rw [hW0.2.2 w hw, if_neg (by rw [hpeq]; exact Ne.symm (hne j' hj'))])
        (Or.inl hr0) (fun p hp => kheap_writeX (sl := .root (specPtr r0) j0.val) (pte := pte) hp)
        (hshr_oneA (q := q) (i := j') (by
            rcases hq with h | h <;> rw [h]
            exacts [Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (J2.1.ext.xal r0 hr0)),
              waWin_modA (J2.1.ext.xal r0 hr0)] : q.val % 4096 = 0) (fun w hw hne => by rw [hW0.2.2 w hw, if_neg (by rw [hpeq]; exact Ne.symm hne)])
          (fun h => by
            obtain ⟨es0, hk0, -⟩ := J2.1.ext.s2root r0 hr0
            refine h.notTab_of_relRoot hE3 hpeq.symm hr0 hj1k hj0 (extRootSetE hk0 j0.val pte) (fun ppn e => hnotPt ppn ?_)
            simpa using e)
          (fun h => (s1Entry_offA J2.1.vs (by
            rcases hq with h | h <;> rw [h]
            exacts [Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (J2.1.ext.xal r0 hr0)),
              waWin_modA (J2.1.ext.xal r0 hr0)] : q.val % 4096 = 0) hj'
            (fun m => (J2.1.ext.pgd q (Or.inr ⟨r0, hr0, hq⟩)).1 (Or.inr (Or.inl m)))
            (fun y hy e => (J2.1.ext.pgd q (Or.inr ⟨r0, hr0, hq⟩)).1 (Or.inr (Or.inr ⟨y, hy, e⟩))) h).elim))
        (by rw [hW0.1]; exact hV3) hE3
      exact hJ'.of_arA hAR'
    have main := coreK q j' (Or.inl (Or.inr ⟨r0, hr0, hq⟩)) hj' (peAF_alignedA hqm hj') hW' hJ3
      (fun s1 hOS1 hks hcpu J1 Pt link hbk hword hk31 hcpu31 hset' => by
        have hpgd := E0.j.1.ext.pgd q (Or.inr ⟨r0, hr0, hq⟩)
        have hr0Y := (E0.j.1.ext.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).2
        refine UnmPtSpecA.ofS2WrA (Z := Z) (Pt := Pt) (o := specPtr r0) (q := q) (j := j') hj' hqm hpgd
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, hr0, rfl⟩)))))
          (fun y hy e => hr0Y (specPtr_inj e ▸ hy)) (fun p hp => E0.j.1.vs.al_mod hp) E0.j.1.vs.yal
          (hobjAt s1 J1) hbk hz link hword hk31 hcpu31
          (fun x' ao hne h => hset' x' ao (by rw [hsl']; exact hne) h)
          (fun u hu p a' v hc ⟨es, k1, k2⟩ => by
            have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
            have hpX : p ∈ Z.X := (hobjAt s1 J1 u hu).2.1 p 0#u64 false a' v old
            by_cases hpr : p = r0
            · rcases hewcase with hne0 | ⟨hew0, hpte0⟩
              · exfalso
                have hal0 : Aligned (peAF r0 j0) := by rw [hpeq]; exact peAF_alignedA hqm hj'
                have hb : L.mem s3 (peAF r0 j0) = ew := by
                  have := hW0.2.2 _ hal0
                  rw [if_pos rfl] at this
                  exact this
                have hc' : capA st s3 u = .Ept r0 0#u64 false a' v := hpr ▸ hc
                have wm : (core.num.U64.wrapping_mul j0 8#u64).val = j0.val * 8 := by
                  simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
                have hz0 := hz u hu r0 8192 (Or.inr ⟨rfl, a', v, hc'⟩) (core.num.U64.wrapping_mul j0 8#u64)
                  (by rw [wm]; omega) (by rw [wm]; omega)
                exact hne0 (hb.symm.trans hz0)
              · have k1' : σ2.kheap (specPtr r0) = some (.archObj (.ext (.stage2Root es))) :=
                  HSs.keep (hpr ▸ k1) (fun _ _ e => by cases e) (fun _ e => by cases e)
                refine ⟨fun j => if j.val = j0.val then pte else es j, ?_, fun i' => ?_⟩
                · rw [hpr, hslEq]; exact extRootSetE k1' j0.val pte
                · by_cases h : i'.val = j0.val
                  · simp only [h, if_true]; exact hpte0
                  · simp only [h, if_false]; exact k2 i'
            · have hne : specPtr p ≠ specPtr r0 := fun e' => hpr (specPtr_inj e')
              exact ⟨es, hset' _ _ (by rw [hsl']; exact hne) k1, k2⟩)
          J1.unmPt)
    exact done ⟨main.1, main.2.1, main.2.2⟩

end

end

end Fl4ProofsA64.P3
