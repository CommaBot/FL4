/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms): **`JStage3A` across a successful high-window `ARMPageMap`**
(`JStage3A.frameMapHiA`, at `vspace::decode_high_page_map`): `hi_map_invA`, the relation after the write (as in
`hi_map_frame_jA`'s finish), P1's `vspace.decode_high_page_map.exactEffect` and `frameMapExtCoreA`. Decode-site
hypotheses: the mapped `ArmHighVSpace` extra cap in an `OS` slot, `DecPre` (T3 adapter), [P] `P0.ArchTotal`. The
final-state facts owed at T3 are `fin`. No named [J]. New module.
-/
import Fl4ProofsA64.P3.VsLeafShrA
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3MapExtCoreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem hiTail_memA {B : Prop} [Decidable B] {e : SyscallError} {r : Fl4SpecA64.ObjRef}
    {va : Fl4SpecA64.VSpaceRef} {sh : Nat} {cap : ArchCap} {cte : CslotPtr} {pte : PTE} {σ σ' : State Unit}
    {x : ExtVSpaceInvocation}
    (h : (Except.ok x, σ') ∈ (((do
        NonDetE.whenE B (NonDetE.throwError e)
        let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s highGeom r va)
        NonDetE.unlessE (pos.shift = sh)
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        NonDetE.returnOk (.map cap cte pte pos.slot)) : SEMonad Unit ExtVSpaceInvocation).run σ).1) :
    ¬ B ∧ x = .map cap cte pte (extLookupSlot σ highGeom r va).slot := by
  obtain ⟨_, s1, h1, g1⟩ := mem_bind_invD h
  have hB : ¬ B := fun b => by
    unfold NonDetE.whenE at h1
    rw [if_pos b] at h1
    have := Set.mem_singleton_iff.1 h1
    simp at this
  obtain rfl := mem_when_invD h1
  obtain ⟨pos, s2, h2, g2⟩ := mem_bind_invD g1
  obtain ⟨e2', rfl⟩ := mem_gets_invD h2
  subst e2'
  obtain ⟨_, s3, h3, g3⟩ := mem_bind_invD g2
  obtain rfl := mem_unless_invD h3
  exact ⟨hB, Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.1 g3)).1⟩

/-- **The successful outcome of `decodeHighPageMap`**: a `map` of the looked-up slot. -/
theorem hiMap_memA {cte : CslotPtr} {p : Fl4SpecA64.ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool}
    {mapped : Option (Asid × Fl4SpecA64.VSpaceRef)} {vcap : Fl4SpecA64.Cap} {r : Fl4SpecA64.ObjRef} {asid : Asid}
    {va rm attr : Data} {σ σ' : State Unit} {iv : ExtVSpaceInvocation}
    (hchk : (checkExtRoot (Z := Unit) .high vcap 1).run σ = ({(.ok (r, asid), σ)}, False))
    (h : (Except.ok iv, σ') ∈
      ((decodeHighPageMap (Z := Unit) cte (.frameCap p R sz dev mapped) vcap va rm attr).run σ).1) :
    ¬ (va < highVSpaceBase ∨ va + mask (pageBitsForSize sz) ≥ highVSpaceTop ∨ va + mask (pageBitsForSize sz) < va) ∧
    iv = .map (.frameCap p R sz dev (some (asid, va))) cte
      (makeUserPte (addrFromPPtr p) (attribsFromWord attr) (maskVmRights R (dataToRights rm)) R sz)
      (extLookupSlot σ highGeom r va).slot := by
  unfold decodeHighPageMap at h
  dsimp only at h
  rw [run_bind_okA hchk] at h
  obtain ⟨u0, s0, h0, g⟩ := mem_bind_invD h
  clear h hchk
  obtain rfl := checkAlign_keepA h0
  cases mapped with
  | some w =>
    obtain ⟨asid', va'⟩ := w
    dsimp only at g
    obtain ⟨u1, s1, h1, g1⟩ := mem_bind_invD g
    obtain rfl := mem_when_invD h1
    obtain ⟨u2, s2, h2, g2⟩ := mem_bind_invD g1
    obtain rfl := mem_when_invD h2
    exact hiTail_memA g2
  | none =>
    dsimp only at g
    first
      | exact hiTail_memA g
      | (obtain ⟨u1, s1, h1, g1⟩ := mem_bind_invD g
         obtain rfl : s1 = _ := (Prod.mk.inj (Set.mem_singleton_iff.1 h1)).2
         exact hiTail_memA g1)

private theorem hiSlotOkA {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {x : U64} {sl : ExtSlot} {sh : Nat}
    (h : SlotRelE (G1E Tb Lv) (TopHiE Y) x sl sh) : ExtSlotOkX σ sl := by
  rcases h with ⟨t, i, ⟨ht, h1, -⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, -⟩ := R.pt t ht
    have hty' : ptType pt = .normalPtT := by rw [hty]; unfold ptTyA; rw [if_neg (by omega)]
    cases pt with
    | vsRootPT _ => cases hty'
    | normalPT f =>
      obtain ⟨hal, hb, -⟩ := slot_geomA .normalPtT (R.al_mod ht) hi
      exact ⟨hal, f, by rw [hb]; exact hk⟩
  · obtain ⟨l1, hk, -⟩ := R.high y hy
    exact ⟨.highVSpace l1, extObjAt_someX.2 hk⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across a successful high-window `ARMPageMap`** (module docstring). -/
theorem JStage3A.frameMapHiA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR) (hA : Fl4ProofsA64.P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (fp rt asid va : U64) (sz : capability.FrameSize)
    (dev mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid va)
    (FP : FrPlA sz fp mp asid) (p1 asid1 : U64) (mp1 : Bool) (h16 : asid1.val < 2 ^ 16)
    {x0 : U64} (hx0 : x0 ∈ OS) (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1)
    (vaddr rightsMask vm attr : U64)
    (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageMap (Z := Unit) cte (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1))
        vaddr.bv rightsMask.bv attr.bv)).run σ)
    {dc : capability.Cap} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (d : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s dc ex)
    {s3 : S} {a3 : A}
    (hres : vspace.decode_high_page_map st ar s a (cslotAddrA cte)
      { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid, vaddr := va }
      (.HighVSpace p1 mp1 asid1) vaddr vm attr = ok (core.result.Result.Ok (), s3, a3))
    (fin : ∀ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) → (.ok (.extVSpace iv), σ) ∈ D.1 →
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have E0 := J.toJEntA
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hTr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hcap0 : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp false asid va := by rw [← capAtA_eq]; exact hcap
  obtain ⟨c0', -, hrel0⟩ := StateRelA.getAbsA E0.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨has16, -, hmz1, _⟩, hov⟩, -⟩ := hrel0
  have hcanP : CapRt.Canonical fp := by
    have := CapRt.decodeF_encWf (L.mem s (cslotAddrA cte)).bv (L.mem s (wa (cslotAddrA cte) 8#u64)).bv
    change CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) at this
    rw [hcap] at this
    exact this.1
  -- the code
  obtain ⟨root, asid', shift, lu, cr, pa, ew, s1, s2', hchkv, hsh, hlu, hlsh, hcr, hpa, hew, hst1, hsc1, hinst⟩ :=
    hi_map_invA hres
  rw [page_shift_eqA] at hsh
  obtain rfl := ok_inj_ff hsh
  rw [rights_readableA] at hcr
  have ecr := ok_inj_ff hcr
  have epa : core.num.U64.wrapping_sub fp layout.PPTR_BASE = pa := ok_inj_ff hpa
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => let ⟨es, hk, _⟩ := E0.j.1.ext.s2root r hr; ⟨es, hk⟩
  have hc0 := check_high_vspaceA E0.j.1.vs hX p1 asid1 1#u64 mp1 (lt_of_lt_of_eq h16 (by norm_num))
  rw [hchkv] at hc0
  obtain ⟨hv, hrY, has1nz, hchk⟩ := (WP.spec_ok _).1 hc0
  simp only [Prod.mk.injEq] at hv
  obtain ⟨e1, e2⟩ := hv
  subst root asid'
  have hmp1 : mp1 = true := by
    cases mp1
    · simp [vspace.check_high_vspace, error.invalid_cap] at hchkv
    · rfl
  -- the spec decode
  have h3 := hi_map_frame_jA K E0 RS hTO hEO hK hT hTr hnul cte hab hos fp rt asid va sz dev mp hcap FP p1 asid1 mp1
    h16 vaddr rightsMask vm attr hvmEq hD
  rw [hres] at h3
  obtain ⟨inv, ⟨hmem, -⟩, -⟩ := (WP.spec_ok _).1 h3
  have hmem0 := hmem
  rw [hD] at hmem
  unfold NonDetE.liftME at hmem
  obtain ⟨iv, s4, hm1, hm2⟩ := mem_bind_invD hmem
  have einv : inv = .extVSpace iv := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.1 hm2)).1
  have hiv := hiMap_memA hchk hm1
  -- the lookup
  have hactY := activeHighRootA_of_vspaceForAsid E0.j.1.vs hX hrY (vspaceForAsid_of_checkExtRootA (by decide) hchk)
  obtain ⟨hbnd, hiv⟩ := hiv
  have hbase : 18446743936270598144 ≤ vaddr.val := by
    have : ¬ vaddr.bv < highVSpaceBase := fun h => hbnd (Or.inl h)
    have e : (highVSpaceBase : BitVec 64).toNat = 18446743936270598144 := by unfold highVSpaceBase; decide
    have := BitVec.le_def.1 (BitVec.not_lt.1 this)
    rw [e] at this
    exact this
  have htop : vaddr.val < 18446744056529682432 := by
    have a1 := Nat.lt_of_not_le fun h => hbnd (Or.inr (Or.inl (BitVec.le_def.2 h)))
    have a2 := Nat.le_of_not_lt fun h => hbnd (Or.inr (Or.inr (BitVec.lt_def.2 h)))
    have h1 : vaddr.bv < highVSpaceTop := BitVec.lt_def.2 (Nat.lt_of_le_of_lt a2 a1)
    have e : (highVSpaceTop : BitVec 64).toNat = 18446744056529682432 := by unfold highVSpaceTop; decide
    have := BitVec.lt_def.1 h1
    rw [e] at this
    exact this
  have h39 : idxA vaddr 39#u64 = 511#u64 := by
    apply UScalar.eq_of_val_eq
    have h2 : vaddr.val < 2 ^ 64 := vaddr.bv.isLt
    rw [idxA_val]
    show (vaddr.val / 2 ^ 39) % 512 = 511
    omega
  have hcanV : CapRt.Canonical vaddr := by
    right
    intro j hj hj47
    show vaddr.val.testBit j = true
    have h2 : vaddr.val < 2 ^ 64 := vaddr.bv.isLt
    have : vaddr.val / 2 ^ j = 2 ^ (64 - j) - 1 := by
      have hle : (2 ^ (64 - j) - 1) * 2 ^ j = 2 ^ 64 - 2 ^ j := by
        rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h47 : 2 ^ 47 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj47
      have a1 : 2 ^ (64 - j) - 1 ≤ vaddr.val / 2 ^ j :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (by omega)
      have a2 : vaddr.val / 2 ^ j < 2 ^ (64 - j) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        exact h2
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, this]
    obtain ⟨k, hk⟩ : ∃ k, 64 - j = k + 1 := ⟨63 - j, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hk, Nat.pow_succ]
    simp only [decide_eq_true_eq]
    omega
  have hc1 := lookup_pt_slot_hiA E0.j.1.vs E0.j.1.ext hrY hactY h39
  rw [hlu] at hc1
  obtain ⟨-, hslR⟩ := (WP.spec_ok _).1 hc1
  -- the restart, the cap write and the install
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev true false asid1 vaddr) := by
    simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by omega, hcanV⟩
  have hca : CapRelA (.Frame fp sz rt dev true false asid1 vaddr)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (asidOfA asid1, vaddr.bv)))) :=
    ⟨⟨hr1, hr3, ⟨h16, by simp, fun _ => has1nz, by simp⟩, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev true false asid1 vaddr) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), fun _ _ => Or.inr ⟨hbase, htop⟩⟩
  obtain ⟨x, s2, σ2, hk, hst, hset, hsc, hσ2, -, hksb2, -, hcpu2, -, hJ2, -⟩ :=
    restart_setcapJA E0 RS cte hab hos hEnc hca
  have es1 := ok_inj_ff (hst.symm.trans hst1)
  subst es1
  have es2 := ok_inj_ff (hsc.symm.trans hsc1)
  subst es2
  obtain ⟨J2, -⟩ := hJ2 hTr hnul (by intro h; cases h) (by rw [hcap0]; intro h; cases h)
    (by rw [hcap0]; exact UA.of_shapeA rfl (by simp [isUtA])) hok (PtSrcA.nopt fun _ _ _ _ h => by cases h)
  have hSlotAl : Aligned lu.slot := by
    rcases hslR with ⟨t, i, ⟨⟨ht, -⟩, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, -, hj, hluEq, -, -⟩
    · rw [hluEq]; exact peAF_alignedA (E0.j.1.vs.al_mod ht) hi
    · rw [hluEq]; exact peAF_alignedA (waWin_modA (E0.j.1.vs.yal y hy)) hj
  have hI := install_page_hiA (st := st) (s := s2) K J2.1.ar lu ew 0#u64 asid1 vaddr attr
    { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid, vaddr := va }
    hSlotAl
  rw [hinst] at hI
  obtain ⟨hW, hAR'⟩ := (WP.spec_ok _).1 hI
  have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
    FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E0.sys.ent.bxi c hc o h1 h2)
      E0.scAl E0.ap.vcAl
  have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
  have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
  have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
  have hT2 : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
  obtain ⟨pte, epte⟩ : ∃ pte, pte = makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv)
      (vmRightsOfA vm) (vmRightsOfA rt) (frameSizeOfA sz) := ⟨_, rfl⟩
  have einv' : iv = .map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (some (asidOfA asid1, vaddr.bv))) cte pte (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot := by
    rw [hiv, epte, hvmEq]
  have hnotPt : ∀ ppn, pte ≠ .pageTablePTE ppn := fun ppn h => by rw [epte] at h; unfold makeUserPte at h; cases h
  have hpaSpec : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv = addrFromPPtr (specPtr fp) :=
    (addr_specA fp).symm
  have hm := mup_specA pa vm attr (psA sz) cr
  rw [hew] at hm
  have hewv := (WP.spec_ok _).1 hm
  have hPteAt (k : Nat) (hk1 : 0 < k) (hk3 : k ≤ 3) (hshk : shiftA k = (psA sz).val) :
      PteRelA Z.S1 Z.Lv k ew pte := by
    have hkEq : decide (k = 3) = decide (psA sz = 12#u64) := by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
        cases sz <;> simp [shiftA, psA] at hshk ⊢
    have hsmEq : decide (frameSizeOfA sz = .armSmallPage) = decide (k = 3) := by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
        cases sz <;> simp [shiftA, psA, frameSizeOfA] at hshk ⊢
    have h1 := pteRel_mupA (Tb := Z.S1) (Lv := Z.Lv) hk1 hk3 (R := vmRightsOfA rt) ecr.symm
      (by rw [hkEq, epa]; exact hewv) (by rw [hshk]; exact FP.al) FP.pa
    rw [epte]
    unfold makeUserPte
    rw [hsmEq, ← hpaSpec]
    exact h1
  have hsh1 : lu.shift.val = (psA sz).val := by rw [hlsh]
  have hsh2 : (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).shift = lu.shift.val := by
    have hc2 := lookup_pt_slot_hiA E0.j.1.vs E0.j.1.ext hrY hactY h39
    rw [hlu] at hc2
    exact ((WP.spec_ok _).1 hc2).1.symm
  -- J7's exact frame map and the unmapped-root uniqueness
  have ev : ∀ (Pt Pp' Tb' Hr Te Kt : Set U64) (Lv' Re bits : U64 → Nat),
      S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits nA s →
      (Ub : Set U64) → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      s3 = s ∨ ∃ tag f, S1aFrameMap st OS Pt Pp' nA tag s s3 (cslotAddrA cte) f := by
    intro Pt Pp' Tb' Hr Te Kt Lv' Re bits R2 Ub vr
    have h := vspace.decode_high_page_map.exactEffect (ar := ar) (a := a) hA R2 vr J.sys.ent.os hos d
      { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid, vaddr := va }
      hcanP (by show rt.val < 4; omega) (fun sh hsh => by
        rw [show capability.FrameSize.bits sz = ok (psA sz) by cases sz <;> rfl] at hsh
        obtain rfl := ok_inj_ff hsh
        have hal := FP.al
        have h12 : (psA sz).val = 12 ∨ (psA sz).val = 21 ∨ (psA sz).val = 30 := psA_valA sz
        dsimp only
        rcases h12 with h | h | h <;> rw [h, ws_valA] at hal <;> rw [h] <;> omega) (fun _ => rfl) hx0 (.HighVSpace p1 mp1 asid1) hx0c vaddr vm attr
    rw [hres] at h
    rcases (WP.spec_ok _).1 h with e | e
    · exact Or.inl e
    · exact Or.inr ⟨_, _, e⟩
  have fin' : ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
      J7A st (J7R2A st ar nA) Z H OS s3 (extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte) m := by
    refine fin x iv _ hk (einv ▸ hmem0) ?_
    rw [einv']
    unfold Fl4SpecA64.performExtVSpace
    have hExtOk : ExtSlotOkX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot :=
      hiSlotOkA J2.1.vs (hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE))
    have hst' : (Fl4SpecA64.storeExtSlot (Z := Unit) (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte >>=
        fun _ => pure ([] : List Fl4SpecA64.Data)) σ2 =
        ({([], extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte)}, False) := by
      rw [nd_bind_oneD (storeExtSlot_runX hExtOk pte)]; rfl
    exact ⟨((), σ2), hσ2, by dsimp only; rw [hst']; rfl⟩
  have hExtOk : ExtSlotOkX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot :=
    hiSlotOkA J2.1.vs (hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE))
  have uniq : ∀ y, ActiveHighRootA (L.mem s) (L.ksb s) Z.Pp y → ∀ u ∈ OS, ∀ a', capA st s u = .HighVSpace y false a' →
      False := by
    intro y ⟨asid0, raw, ⟨hi, lo, hhi, hlo, hasid, pool, hpool, hpne, htab, hw, hrne⟩, htag, hun⟩ u hu a' hc'
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, r2⟩ := J.j7
    obtain ⟨PpJ, _, _, _, _, _, _, _, R2, -, -⟩ := r2
    have hksF : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by
      have := J.sr.ksFit
      unfold ksSizeA at this
      omega
    have hP : pool ∈ PoolSet st Z.Pp s := PoolSet.ofActiveA hpool ⟨hpne, hi, hhi, htab⟩ hksF
    have hP7 : pool ∈ PoolSet st PpJ s := by
      obtain ⟨-, o, h1, h2, h3, h4, h5⟩ := hP
      rw [← h4]
      have hty : VsTyR st (L.ksb s) (PoolSet st Z.Pp s) ∅ Tb Lv s := by rw [J.pp]; exact J.sys.ent.vs
      exact R2.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
    have act : ActiveAsidRoot st PpJ s asid0 raw := by
      have h127 : (hi &&& 127#u64) = hi := UScalar.eq_of_val_eq (by
        rw [and_maskA hi 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
      have hat : wa (L.ksb s) (AtOff hi) = atAF (L.ksb s) hi := by unfold AtOff atAF; rw [h127]
      have ho : (core.num.U64.wrapping_mul lo 8#u64).val = 8 * lo.val := wm8_valA hlo
      exact ⟨hi, core.num.U64.wrapping_mul lo 8#u64, hhi, by omega, by omega, by omega, pool, hP7,
        by rw [hat]; exact htab, hw, hrne⟩
    obtain ⟨x', hx', cap⟩ := R2.core.root.backed asid0 raw act
    have t2 : raw &&& 3#u64 = 2#u64 := UScalar.eq_of_val_eq (by rw [and3_valA]; exact htag)
    rcases cap with ⟨bad, -⟩ | ⟨bad, -⟩ | ⟨-, cap⟩
    · rw [t2] at bad; exact absurd bad (by decide)
    · rw [t2] at bad; exact absurd bad (by decide)
    have er : raw &&& ~~~3#u64 = y := hun
    rw [er] at cap
    have e := R2.capRefs.unique u hu x' hx' (3, y) (by rw [hc']; rfl) (by rw [cap]; rfl) (by rw [hc']; rfl)
    rw [e, hc'] at cap
    cases cap
  have core := fun (q j : U64) (hq : XqA Z q) (hj : j.val < 512) (hal : Aligned (peAF q j))
      (hW' : ExtWordWriteA (st := st) s2 s3 (peAF q j) ew)
      (hJ3 : JAtZAX (L := L) AR Z s3 a3 (extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte) m)
      hunm =>
    J.frameMapExtCoreA (s3 := s3) (a3 := a3) RS hnvm hK hT cte hab hcap0 (c := .Frame fp sz rt dev true false asid1 vaddr)
      ⟨_, _, _, _, rfl, Or.inl rfl⟩ hEnc hca hok hq hj hal (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte
      hk hsc hσ2 hW' hJ3 hExtOk ev hunm fin'
  have done : (∃ Ac' : Set U64, JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a3 (extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte) m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) (extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte)) ∧
      (([] : List Fl4SpecA64.Data), extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 := by
    rw [einv']
    rcases hslR with ⟨t, i, ⟨⟨ht, h1t, hst'⟩, hreach⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hyr, hj, hluEq, hslEq, hshEq⟩
    · have h3t : Z.Lv t ≤ 3 := E0.j.1.vs.lv t ht
      have hshk : shiftA (Z.Lv t) = (psA sz).val := by unfold shiftA; rw [← hst', hsh2, hsh1]
      have hW' : ExtWordWriteA (st := st) s2 s3 (peAF t i) ew := by rw [← hluEq]; exact hW
      have hJ3 : JAtZAX (L := L) AR Z s3 a3 (extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte) m := by
        rw [hslEq]
        have hV3 := J2.1.vs.of_ptWriteMapE hK2 ht h1t hi (hT2 t i hi (Or.inr (Or.inr (Or.inl ht))))
          (hPteAt (Z.Lv t) (by omega) h3t hshk) hW'.2.2 (fun _ h => (hnotPt _ h).elim)
        have hE3 := J2.1.ext.of_vsWriteE (mem' := L.mem s3) J2.1.vs.yal (Or.inr (Or.inl ht)) (J2.1.vs.al t ht) hi
          (fun b hb hne => by rw [hW'.2.2 b hb, if_neg (Ne.symm hne)]) (Or.inl ht)
          (fun hp => by obtain ⟨_, h1, -⟩ := J2.1.vs.pool t hp; obtain ⟨_, h2, -⟩ := J2.1.vs.pt t ht; rw [h1] at h2; cases h2)
          (slotObjPtE (J2.1.vs.al_mod ht) hi) pte
        have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inr (Or.inr ht)) hW'.1 hW'.2.1
          (fun w hw hne => by rw [hW'.2.2 w hw, if_neg (Ne.symm (hne i hi))])
          (Or.inr (Or.inr (Or.inr ht))) (fun p hp =>
            kheap_writeX (by rw [slotObjPtE (J2.1.vs.al_mod ht) hi]; exact hp))
          (hshr_oneA (q := t) (i := i) (J2.1.vs.al_mod ht) (fun w hw hne => by rw [hW'.2.2 w hw, if_neg (Ne.symm hne)])
            (fun h => (s2Entry_offA J2.1.ext (J2.1.vs.al_mod ht) hi (Or.inr (Or.inl ht)) h).elim)
            (fun h => by
              obtain ⟨pt0, hk0, -, -⟩ := J2.1.vs.pt t ht
              refine h.notTab_of_rel hV3 rfl ht hi (pt := Fl4SpecA64.ptUpd pt0 i.bv pte) ?_ (fun ppn e => hnotPt ppn ?_)
              · rw [extPtSetE hk0 (J2.1.vs.al_mod ht) hi]; simp [ptSetA, setObjA]
              · rw [ptApply_updA pt0 hi hi, if_pos rfl] at e; exact e))
          (by rw [hW'.1]; exact hV3) hE3
        exact hJ'.of_arA hAR'
      have R1 := E0.j.1.vs
      have main := core t i (Or.inr (Or.inr ht)) hi (peAF_alignedA (R1.al_mod ht) hi) hW' hJ3
        (fun s1 hOS1 hks hcpu J1 Pt link hbk hword hk31 hcpu31 hset => by
          have hsl' : extSlotObjX (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot = specPtr t := by
            rw [hslEq]; exact slotObjPtE (R1.al_mod ht) hi
          have hty : VsTyR st (L.ksb s) (PoolSet st Z.Pp s) ∅ Tb Lv s := by rw [J.pp]; exact J.sys.ent.vs
          have hksF : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by
            have := J.sr.ksFit
            unfold ksSizeA at this
            omega
          obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, r2⟩ := J.j7
          obtain ⟨PpJ, _, _, _, _, _, _, _, R2J, -, -⟩ := r2
          have hpools : PoolSet st Z.Pp s ⊆ PoolSet st PpJ s := fun q hq => by
            obtain ⟨-, o, h1, h2, h3, h4, h5⟩ := hq
            rw [← h4]
            exact R2J.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
          have hrec := recReach_pathA R1 E0.j.1.ext hty hksF hreach.choose_spec.choose_spec.2
          have hJR := vsReach_bridgeA hty R2J.core.stage1 hpools hrec.1
          have hobj : ∀ u ∈ OS, CapObjOkA Z (capA st s1 u) := fun u hu => by
            by_cases h : IsSlotA Z.th u
            · exact J1.j.capObj h
            · rw [J1.j5.2.2 u hu h]; exact CapObjOkA.null Z
          have hJ : ∀ u ∈ OS, ∀ q a' v, capA st s1 u = .PageTable q false a' v → q ≠ t ∧ q.val % 4096 = 0 := by
            intro u hu q a' v hc
            rw [hOS1.capA hu] at hc
            have hunm : UnmCap (capA st s u) q 4096 := Or.inl ⟨rfl, a', v, hc⟩
            refine ⟨fun h => R2J.core.lookup.unmR1 hu hunm (h ▸ ⟨hJR.2.2.1, hJR.1⟩), ?_⟩
            obtain ⟨z, hz, hH⟩ := R2J.core.lookup.vh.1 u hu q 4096 hunm
            have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hz.symm.trans (by norm_num))
            have := J.sys.ent.heap.align q _ hH
            rw [hz12] at this
            exact this
          obtain ⟨tp, kp, -⟩ := J1.j.1.vs.pt t ht
          exact UnmPtSpecA.ofLeafWrA (Pt := Pt) (p := t) (i := i) (R1.al_mod ht) hi ht (by omega)
            (fun h => (J.j.1.ext.pgd t h).1 (Or.inr (Or.inl ht))) R1.ytb R1.yal J1.j.1.ext.xal
            (fun q hq => R1.al_mod hq) hobj hJ hbk hword link hk31 hcpu31
            (fun q ao hq h => hset q ao (by rw [hsl']; exact hq) h) ⟨tp, kp⟩ J1.unmPt)
      exact ⟨main.2.2, main.2.1⟩
    · have hshk : shiftA 1 = (psA sz).val := by
        have : (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).shift = 30 := hshEq
        rw [hsh2, hsh1] at this; unfold shiftA; omega
      have hW' : ExtWordWriteA (st := st) s2 s3 (peAF (wa y 4096#u64) j) ew := by rw [← hluEq]; exact hW
      have hJ3 : JAtZAX (L := L) AR Z s3 a3 (extSlotWriteX σ2 (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot pte) m := by
        rw [hslEq]
        have hV3 := J2.1.vs.of_hiRootWriteMapE hK2 hy hj (hT2 (wa y 4096#u64) j hj (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))))
          (hPteAt 1 (by omega) (by omega) hshk) (J2.1.ext.ypp y hy) hW'.2.2 (fun _ h => (hnotPt _ h).elim)
        have hE3 := J2.1.ext.of_vsWriteE (mem' := L.mem s3) J2.1.vs.yal (Or.inr (Or.inr ⟨y, hy, rfl⟩))
          (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y hy))) hj
          (fun b hb hne => by rw [hW'.2.2 b hb, if_neg (Ne.symm hne)]) (sl := .root (specPtr y) j.val) (Or.inr hy)
          (fun hp => J2.1.ext.ypg y hy (Or.inl hp)) rfl pte
        have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inr (Or.inl ⟨y, hy, rfl⟩)) hW'.1 hW'.2.1
          (fun w hw hne => by rw [hW'.2.2 w hw, if_neg (Ne.symm (hne j hj))])
          (Or.inr (Or.inl hy)) (fun p hp => kheap_writeX (sl := .root (specPtr y) j.val) (pte := pte) hp)
          (hshr_oneA (q := core.num.U64.wrapping_add y 4096#u64) (i := j) (waWin_modA (J2.1.vs.yal y hy)) (fun w hw hne => by rw [hW'.2.2 w hw, if_neg (Ne.symm hne)])
            (fun h => (s2Entry_offA J2.1.ext (waWin_modA (J2.1.vs.yal y hy)) hj (Or.inr (Or.inr ⟨y, hy, rfl⟩)) h).elim)
            (fun h => by
              obtain ⟨l1, hk0, -⟩ := J2.1.vs.high y hy
              refine h.notTab_of_relHi hV3 rfl hy hj (extRootSetE hk0 j.val pte) (fun ppn e => hnotPt ppn ?_)
              simpa using e))
          (by rw [hW'.1]; exact hV3) hE3
        exact hJ'.of_arA hAR'
      have R1 := E0.j.1.vs
      have hym : (wa y 4096#u64).val % 4096 = 0 := waWin_modA (R1.yal y hy)
      have main := core (wa y 4096#u64) j (Or.inr (Or.inl ⟨y, hy, rfl⟩)) hj (peAF_alignedA hym hj) hW' hJ3
        (fun s1 hOS1 hks hcpu J1 Pt link hbk hword hk31 hcpu31 hset => by
          have hsl' : extSlotObjX (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot = specPtr y := by
            rw [hslEq]; rfl
          refine UnmPtSpecA.ofFootWrA (Pt := Pt) (b := peAF (wa y 4096#u64) j) (o := specPtr y)
            (.nslot _ (.vs _ (.high y j hy hj)))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩)))))) hbk hword link hk31 hcpu31
            (fun q ao hq h => hset q ao (by rw [hsl']; exact hq) h) (fun u hu p a' v hc => ?_)
            (fun u hu p a' hc => ?_) J1.unmPt
          · have hpX : p ∈ Z.X := (J1.j.capObj (by
              by_contra h
              rw [J1.j5.2.2 u hu h] at hc; cases hc)).2.1 p 0#u64 false a' v hc
            have pa8 := J1.j.1.ext.xal p hpX
            have g1 := J1.j.1.ext.pgd p (Or.inr ⟨p, hpX, Or.inl rfl⟩)
            have g2 := J1.j.1.ext.pgd (wa p 4096#u64) (Or.inr ⟨p, hpX, Or.inr rfl⟩)
            refine ⟨fun k hk' => ⟨peAF_ne_tabA hym (by have := al4kE pa8; omega) hj hk'
              (fun e => g1.1 (Or.inr (Or.inr ⟨y, hy, e⟩))), peAF_ne_tabA hym (by have := al4kHiE pa8; omega) hj hk'
              (fun e => g2.1 (Or.inr (Or.inr ⟨y, hy, e⟩)))⟩, fun e => g1.2 (specPtr_inj e ▸ hy)⟩
          · have hpY : p ∈ Z.Y := (J1.j.capObj (by
              by_contra h
              rw [J1.j5.2.2 u hu h] at hc; cases hc)).2.2.1 p false a' hc
            have ne : p ≠ y := fun e => uniq y hyr u hu a' (by rw [← e, ← hOS1.capA hu]; exact hc)
            refine ⟨fun k hk' => peAF_ne_tabA hym (waWin_modA (R1.yal p hpY)) hj hk' (fun e => ne ?_),
              fun e => ne (specPtr_inj e)⟩
            refine UScalar.eq_of_val_eq ?_
            have := congrArg UScalar.val e
            rw [waWin_valA (R1.yal p hpY), waWin_valA (R1.yal y hy)] at this
            omega)
      exact ⟨main.2.2, main.2.1⟩
  obtain ⟨⟨Ac', Jf, Kf⟩, hperf⟩ := done
  exact ⟨x, iv, _, Ac', hk, hset, einv ▸ hmem0, hperf, Jf, Kf⟩

end

end

end Fl4ProofsA64.P3
