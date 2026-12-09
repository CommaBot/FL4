/-
P3 (AArch64, Stage 4, line vsx-B, CP B1): **`JStage3A` across a successful `ARMPageTableMap` into an
`ArmHighVSpace` window** (`JStage3A.ptMapHiA`, at `vspace::map_high_page_table`). The twin of
`P3/Stage3ArmPtMapA` (Stage-1 root): FL4 restarts the thread, rewrites the invoked cap as mapped and writes one table
descriptor, here into a window page (a level-1 root page of `Z.Y`, or a Stage-1 table of `Z.S1` below it). The new
table joins **`Z.S1`** at depth `n = (39 - (shift - 9)) / 9` (`shift ∈ {30, 21}`: `lu.shift ≠ 39` because the window's
level-0 entry 511 is always a table, `lu.shift ≠ 12` is FL4's `DeleteFirst`).

* `UnmPtSpecA.ofValidWrA`: J9 across one *valid* descriptor write into a footprint word (`ofFootWrA`) when the cap
  rewrite makes an unmapped page-table cap mapped and the ghost sets grow.
* **`JStage3A.ptMapHiA`**: arm hypotheses are `hi_map_pt_jA`'s decode-site facts (`UnmPtA`, `ptr ∉ S2PgE`, `ptr ∉ Y`,
  the window root cap and the spec decode `D`), FL4's `map_high_page_table` succeeds, and `fin`: `SysL`, `BXI` at some
  `Ac'`, `UserOK` and J7 at the final state (the T3 wrapper's `decodeFinA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmPtMapA
import Fl4ProofsA64.P3.Stage3ArmFrMapHiA
import Fl4ProofsA64.P3.Stage3MapExtA
import Fl4ProofsA64.P3.ExtMapPtA
import Fl4ProofsA64.P3.Stage3T3DecEqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **J9 across one valid write into a footprint word while the ghost tables grow** (module docstring): `ofFootWrA`
with the cap rewrite allowed to make an unmapped page-table cap mapped (`hbk` only keeps the unmapped table-root caps)
and the `TabOffA` transfer `hoff` to the grown ghosts `Z'`. -/
theorem UnmPtSpecA.ofValidWrA {Z Z' : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : State Unit} {m : McState}
    {Pt : Set U64} {b : U64} {o : Fl4SpecA64.ObjRef}
    (hfoot : FootA (L := L) { Z with S1 := ∅ } s b) (hobj : RelPA { Z with S1 := ∅ } m o)
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ q a v, c = .PageTable q false a v ∨ c = .Pml4 q false a ∨
      c = .Ept q 0#u64 false a v ∨ c = .HighVSpace q false a → capA st s u = c))
    (hword : ∀ q ∈ Pt, ∀ j : U64, j.val < 512 → peAF q j ≠ b → L.mem s' (peAF q j) = L.mem s (peAF q j))
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt)
    (hoff : ∀ u ∈ OS, ∀ q, ((∃ a v, capA st s' u = .PageTable q false a v) ∨ ∃ a, capA st s' u = .Pml4 q false a) →
      TabOffA (L := L) Z m s q → TabOffA (L := L) Z' m s' q)
    (hset : ∀ q ao, q ≠ o → σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    (hs2 : ∀ u ∈ OS, ∀ p a v, capA st s u = .Ept p 0#u64 false a v →
      (∀ j : U64, j.val < 512 → peAF p j ≠ b ∧ peAF (wa p 4096#u64) j ≠ b) ∧ specPtr p ≠ o)
    (hhv : ∀ u ∈ OS, ∀ p a, capA st s u = .HighVSpace p false a →
      (∀ j : U64, j.val < 512 → peAF (wa p 4096#u64) j ≠ b) ∧ specPtr p ≠ o)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z' m OS s' σ' := by
  have tab : ∀ ty q, q ∈ Pt → TabOffA (L := L) Z' m s' q → UnmTabA st Z m s σ ty q →
      UnmTabA st Z' m s' σ' ty q := fun ty q hq hoq h0 => by
    obtain ⟨t, k1, k2, k3⟩ := h0.spec
    refine ⟨fun j hj => ?_, ⟨t, hset _ _ (h0.off.obj o hobj).symm k1, k2, k3⟩, hoq⟩
    rw [hword q hq j hj (fun e => h0.off.mem j hj (e ▸ hfoot))]
    exact h0.inv j hj
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have old := hbk u hu _ hc q asid va (Or.inl rfl)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, old⟩⟩)))))))) (hoff u hu q (Or.inl ⟨asid, va, hc⟩) (h.pt u hu q asid va old).off)
      (h.pt u hu q asid va old)
  · have old := hbk u hu _ hc q asid 0#u64 (Or.inr (Or.inl rfl))
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, old⟩)⟩)))))))) (hoff u hu q (Or.inr ⟨asid, hc⟩) (h.vs u hu q asid old).off)
      (h.vs u hu q asid old)
  · have old := hbk u hu _ hc q asid va (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨nw, no⟩ := hs2 u hu q asid va old
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, old⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, old, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va old
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun j hj => ?_, es, hset _ _ no k1, k2⟩
    by_cases hlo : j.val < 512
    · rw [hword q l0 j hlo (nw j hlo).1]; exact h0.inv j hj
    · obtain ⟨j', hj', ej⟩ := peAF_hiA q j (by omega) hj
      have := h0.inv j hj
      rw [ej] at this ⊢
      rw [hword _ l1 j' hj' (nw j' hj').2]; exact this
  · have old := hbk u hu _ hc q asid 0#u64 (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨nw, no⟩ := hhv u hu q asid old
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, old, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid old
    obtain ⟨l, k1, k2⟩ := h0.spec
    refine ⟨fun j hj => ?_, l, hset _ _ no k1, k2⟩
    rw [hword _ l1 j hj (nw j hj)]; exact h0.inv j hj

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across a successful `ARMPageTableMap` into a high window** (module docstring). -/
theorem JStage3A.ptMapHiA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s s3 : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {ptr asid0 va0 : U64}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (vp vasid vaddr : U64) (vmp : Bool) (hvwf : CapWfA (.HighVSpace vp vmp vasid))
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .high (specPtr vp) (asidDataA vmp vasid)) vaddr.bv)).run σ)
    (hres : vspace.map_high_page_table st s (cslotAddrA cte) ptr (.HighVSpace vp vmp vasid) vaddr =
      ok (core.result.Result.Ok (), s3))
    (fin : ∀ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) → (.ok (.extVSpace iv), σ) ∈ D.1 →
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
      (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nL : Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } H OS U Ac' Pp Tb' Lv' ia ie N E
        Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have E0 := J.toJEntA
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => ⟨(E0.j.1.ext.s2root r hr).choose, (E0.j.1.ext.s2root r hr).choose_spec.1⟩
  suffices W : vspace.map_high_page_table st s (cslotAddrA cte) ptr (.HighVSpace vp vmp vasid) vaddr ⦃ res =>
      res = (core.result.Result.Ok (), s3) →
      ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
        (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nL : Nat),
        σ.kheap σ.curThread = some (.tcb x) ∧
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
          ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
        (.ok (.extVSpace iv), σ) ∈ D.1 ∧
        (([] : List Fl4SpecA64.Data), σ3) ∈
          (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
        JStage3A st AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } H OS U Ac' Pp Tb' Lv' ia ie N E
          Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 ⦄ by
    rw [hres] at W
    exact (WP.spec_ok _).1 W rfl
  unfold vspace.map_high_page_table
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (check_high_vspaceA E0.j.1.vs hX vp vasid 1#u64 vmp hvwf) fun rchk hchk => ?_
  rcases rchk with ⟨root, asid1⟩ | err
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact fun h => by cases h
  obtain ⟨hpair, hrootY, ha1ne, hchkOk⟩ := hchk
  have h1 : root = vp := congrArg Prod.fst hpair
  have h2 : asid1 = vasid := congrArg Prod.snd hpair
  subst root; subst asid1
  have hactY : ActiveHighRootA (L.mem s) (L.ksb s) Z.Pp vp :=
    activeHighRootA_of_vspaceForAsid E0.j.1.vs hX hrootY (vspaceForAsid_of_checkExtRootA (by decide) hchkOk)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have ha16 : vasid.val < 2 ^ 16 := hvwf
  have hD1 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (vaddr.bv < highVSpaceBase ∨ vaddr.bv ≥ highVSpaceTop) (NonDetE.throwError (.invalidArgument 0))
      let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s highGeom (specPtr vp) vaddr.bv)
      let old ← NonDetE.liftE (NonDet.gets fun s : State Unit => pos.slot.read s)
      NonDetE.whenE (pos.shift = pageBits ∨ old ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, vaddr.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD]; unfold decodeHighPageTableMap
    dsimp only
    apply run_liftME_congr_pt
    exact run_bind_okA hchkOk _
  by_cases hlt : vaddr < fl4_abi.consts.HIGH_VSPACE_BASE
  · simp only [if_pos hlt, error.invalid_arg, bind_ok]
    exact (WP.spec_ok _).2 fun h => by cases h
  simp only [if_neg hlt]
  have hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ vaddr := by scalar_tac
  have hlt' : ¬ (vaddr.bv < highVSpaceBase) := by
    intro h; apply hlt
    show vaddr.val < fl4_abi.consts.HIGH_VSPACE_BASE.val
    have hb : highVSpaceBase.toNat = fl4_abi.consts.HIGH_VSPACE_BASE.val := by
      unfold highVSpaceBase fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact h
  by_cases hge : vaddr >= fl4_abi.consts.HIGH_VSPACE_TOP
  · simp only [if_pos hge, error.invalid_arg, bind_ok]
    exact (WP.spec_ok _).2 fun h => by cases h
  simp only [if_neg hge]
  have hge' : ¬ (vaddr.bv ≥ highVSpaceTop) := by
    intro h; apply hge
    show fl4_abi.consts.HIGH_VSPACE_TOP.val ≤ vaddr.val
    have ht : highVSpaceTop.toNat = fl4_abi.consts.HIGH_VSPACE_TOP.val := by
      unfold highVSpaceTop fl4_abi.consts.HIGH_VSPACE_TOP; rfl
    rw [← ht]; exact h
  let pos := extLookupSlot σ highGeom (specPtr vp) vaddr.bv
  obtain ⟨hwb0, hwb1, hwtab⟩ := E0.j.1.ext.wl0 vp hrootY
  refine WP.spec_bind (spec_andA (lookup_pt_slot_hiA E0.j.1.vs E0.j.1.ext hrootY hactY (hi_idx39_eq_pt vaddr hlo))
    (lookup_walk_hiA E0.j.1.vs hrootY hactY ((and3_bitsA _).2 ⟨hwb0, hwb1⟩) hwtab vaddr
      (hi_idx39_eq_pt vaddr hlo))) fun lu ⟨⟨hlsh, hslR⟩, hwalkF⟩ => ?_
  have hsl : SlotRelE (G1E Z.S1 Z.Lv) (TopHiE Z.Y) lu.slot pos.slot pos.shift :=
    hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE)
  have hD2 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, vaddr.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD1]
    apply run_liftME_congr_pt
    rw [run_bind_okA (by simp only [NonDetE.whenE, if_neg (not_or.2 ⟨hlt', hge'⟩)]; rfl)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => extLookupSlot s highGeom (specPtr vp) vaddr.bv) σ)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => pos.slot.read s) σ)]
  have hpb : vspace.PAGE_BITS = 12#u64 := by unfold vspace.PAGE_BITS; rfl
  by_cases h12 : lu.shift = vspace.PAGE_BITS
  · rw [if_pos h12]
    simp only [WP.spec_ok]
    exact fun h => by cases h
  rw [if_neg h12]
  have hp12 : pos.shift ≠ pageBits := by
    intro h; apply h12; apply UScalar.eq_of_val_eq; rw [hlsh, h, hpb]; rfl
  have hshCases : pos.shift = 30 ∨ pos.shift = 21 := by
    rcases hiLookup_shift_pt σ (specPtr vp) vaddr.bv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hp12 h).elim
  have hlsh' : lu.shift.val = pos.shift := hlsh
  have hneTop : lu.shift ≠ vspace.TOP_LEVEL_SHIFT := by
    intro h
    have hv39 : lu.shift.val = 39 := by rw [h]; unfold vspace.TOP_LEVEL_SHIFT; rfl
    rcases hshCases with h' | h' <;> omega
  rw [if_neg hneTop]
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok]
  simp only [lift, bind_ok, valid_bitA]
  have hDescRead := extSlotRead_of_hiSlot_pt E0.j.1.vs hslR
  by_cases hv : dBitA (L.mem s lu.slot) 0 = true
  · rw [if_pos hv]
    simp only [WP.spec_ok]
    exact fun h => by cases h
  have hvf : dBitA (L.mem s lu.slot) 0 = false := by simpa using hv
  rw [if_neg hv]
  have hInvEq : pos.slot.read σ = .invalidPTE := (descRelE_invA hDescRead).2 hvf
  have hs64 : lu.shift.val < 64 := by rcases hshCases with h | h <;> omega
  have e63 : (lu.shift &&& 63#u64) = lu.shift :=
    UScalar.eq_of_val_eq (by
      rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63, CapRt.shl_u64_eq 1#u64 lu.shift hs64, bind_ok]
  try simp only [lift, bind_ok]
  rw [ws1A lu.shift hs64]
  generalize hbase : vaddr &&& ~~~(⟨BitVec.ofNat 64 (2 ^ lu.shift.val - 1)⟩ : U64) = base
  have hbv : base.bv = vaddr.bv &&& ~~~(Fl4SpecA64.mask pos.shift) := by
    rw [← hbase, ← hlsh, mask_eq_ofNat_pt (by omega)]; rfl
  have hbaseGe : fl4_abi.consts.HIGH_VSPACE_BASE ≤ base := by
    rw [← hbase]; exact hi_base_ge_pt vaddr hlo (by omega)
  have hbv48 : 2 ^ 48 ≤ base.val := by
    have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    have h' : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ base.val := by scalar_tac
    omega
  have hbaseCan : CapRt.Canonical base := by
    rw [← hbase]; exact hi_can_pt _ (hi_base_ge_pt vaddr hlo (by omega))
  have hcanon : CapRt.Canonical ptr := by
    have h : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
    rw [hcap] at h; exact h.1
  have hEnc : CapRt.EncWf (.PageTable ptr true vasid base) := ⟨hcanon, by omega, hbaseCan⟩
  have hca : CapRelA (.PageTable ptr true vasid base)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))) :=
    ⟨ha16, rfl, rfl, Or.inl rfl⟩
  obtain ⟨xc, s2, σ2, hkx, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, hw2, hJ2, hFr2⟩ :=
    restart_setcapJA E0 RS cte hab hx hEnc hca (hpt := Or.inl (PtSetA.map hcap))
  rw [hst, bind_ok, hsc, bind_ok]
  rw [show layout.paddr ptr = ok (core.num.U64.wrapping_sub ptr layout.PPTR_BASE) from rfl, bind_ok]
  have hpaMod : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val % 4096 = 0 := by
    rw [ws_valA]; have := Nat.mod_eq_zero_of_dvd UP.al; omega
  have hpa48 : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 48 := by
    have := UP.pa; omega
  refine WP.spec_bind (s1tab_v _ hpaMod hpa48) fun ew ⟨hv3, hvm⟩ => ?_
  rw [L.write_eq, bind_ok]
  refine (WP.spec_ok _).2 fun hEq => ?_
  have es3 : L.wr s2 lu.slot ew = s3 := (Prod.mk.inj hEq).2
  subst es3
  have hco : capA st s (cslotAddrA cte) = .PageTable ptr false asid0 va0 := by rw [← capAtA_eq, hcap]
  let nL : Nat := (39 - (pos.shift - 9)) / 9
  have hnBounds : 1 ≤ nL ∧ nL ≤ 3 ∧ 39 - 9 * nL = pos.shift - 9 := by
    rcases hshCases with h | h <;> simp [nL, h]
  let S1' : Set U64 := insert ptr Z.S1
  let Zl : U64 → Nat := Function.update Z.Lv ptr nL
  let Z' : XSetsA := { Z with S1 := S1', Lv := Zl }
  let pte : PTE := .pageTablePTE (ppnFromPptr (specPtr ptr))
  obtain ⟨J2, hT2⟩ := hJ2 hTr0 hnul0 (by simp) (by rw [hco]; simp)
    (by rw [hco]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩)
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
    (fun _ _ _ _ e => by cases e; exact Or.inr ⟨UP.nt, fun h => hS2 (Or.inl h)⟩)
  have hmem2 := unm_mem_keep_pt E0.sq.curT
    (fun t ht => by have := (E0.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
    (by rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)) UP hw2
  obtain ⟨tp, hkp, htp, hep⟩ := UP.spec
  have hkp1 : (stUpdA σ σ.curThread xc .restart).kheap (specPtr ptr) = some (.archObj (.pageTable tp)) :=
    stUpd_keep hkx hkp (fun _ h => by cases h)
  have hkp2 := HS.keep hkp1 (fun _ _ h => by cases h) (fun _ h => by cases h)
  have R2Add : VsRelA Z.Pp S1' Zl Z.X Z.Y (L.mem s2) (L.ksb s2) σ2 :=
    J2.1.vs.addPtA UP.nt UP.al UP.ytb (fun i hi => by rw [hmem2 i hi]; exact UP.inv i hi) hkp2 htp hep
      (by omega) hnBounds.2.1
  have E2Add : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s2) σ2 :=
    J2.1.ext.addS1PtE hS2 hY
  have hAlLu : Aligned lu.slot := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
    · rw [hluEq]; exact peAF_alignedA (E0.j.1.vs.al_mod ht) hi
    · rw [hluEq]; exact peAF_alignedA (waWin_modA (E0.j.1.vs.yal y hy)) hj
  have hW := extWordWriteA (st := st) (s := s2) (slot := lu.slot) (word := ew) hAlLu
  have hExtOk : ExtSlotOkX σ2 pos.slot := extSlotOk_of_hiSlot_pt J2.1.vs hsl
  have hInv : D = ({(.ok (.extVSpace (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))
      cte pte pos.slot)), σ)}, False) := by
    rw [hD2]
    apply run_liftME_okA
    have hokW : (NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE)
        (NonDetE.throwError SyscallError.deleteFirst)).run σ = ({(Except.ok (), σ)}, False) := by
      unfold NonDetE.whenE
      rw [if_neg (by rintro (h | h); exact hp12 h; exact h hInvEq)]; rfl
    rw [run_bind_okA hokW, hbv]
    rfl
  have hmemD : (.ok (.extVSpace (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))
      cte pte pos.slot)), σ) ∈ D.1 := by rw [hInv]; exact rfl
  have hperfV : (([] : List Fl4SpecA64.Data), extSlotWriteX σ2 pos.slot pte) ∈
      (Fl4SpecA64.performExtVSpace (Z := Unit) (.map (.pageTableCap (specPtr ptr) .normalPtT
        (some (asidOfA vasid, base.bv))) cte pte pos.slot) (stUpdA σ σ.curThread xc .restart)).1 := by
    unfold Fl4SpecA64.performExtVSpace
    have hst' : (Fl4SpecA64.storeExtSlot (Z := Unit) pos.slot pte >>=
        fun _ => pure ([] : List Fl4SpecA64.Data)) σ2 =
        ({([], extSlotWriteX σ2 pos.slot pte)}, False) := by
      rw [nd_bind_oneD (storeExtSlot_runX hExtOk pte)]; rfl
    exact ⟨((), σ2), hσ2, by dsimp only; rw [hst']; rfl⟩
  have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
    FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E0.sys.ent.bxi c hc o h1 h2)
      E0.scAl E0.ap.vcAl
  have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
  have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
  have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
  have hT2' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
  have hdTab : dTabA ew = ptr := by
    unfold dTabA dAddrA
    have hmask : (281474976706560#u64 : U64) = vspace.ADDR_MASK := by unfold vspace.ADDR_MASK; rfl
    rw [hmask, hvm, ← pptrBase_litA]
    exact wa_ws ptr layout.PPTR_BASE
  have hchEmpty : ∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (dTabA ew) j)) 0 = false ∧
      ∀ t1, σ2.kheap (specPtr (dTabA ew)) = some (.archObj (.pageTable t1)) →
        Fl4SpecA64.ptApply t1 j.bv = .invalidPTE := by
    rw [hdTab]
    intro j hj
    refine ⟨by rw [hmem2 j hj]; exact UP.inv j hj, fun t1 hk1 => ?_⟩
    rw [hkp2] at hk1
    cases hk1
    exact hep j hj
  have hV3 : VsRelA Z.Pp S1' Zl Z.X Z.Y (L.mem (L.wr s2 lu.slot ew)) (L.ksb (L.wr s2 lu.slot ew))
      (extSlotWriteX σ2 pos.slot pte) := by
    rcases hsl with ⟨t, i, ⟨ht, h1t, hst⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, hshEq⟩
    · rw [hluEq] at hW ⊢; rw [hslEq]
      have hne : t ≠ ptr := fun e => UP.nt (e ▸ ht)
      have hLvt : Zl t = Z.Lv t := Function.update_of_ne hne _ _
      have h3t : Z.Lv t < 3 := by omega
      have hnEq : nL = Z.Lv t + 1 := by omega
      have hPte := pteRel_mutA (Tb := S1') (Lv := Zl) (k := Z.Lv t) h3t hv3 hvm UP.pa
        (Set.mem_insert _ _) (by show Function.update Z.Lv ptr nL ptr = Z.Lv t + 1; rw [Function.update_self, hnEq])
      have hV' := R2Add.of_ptWriteMapE hK2 (Set.mem_insert_of_mem _ ht) (by rw [hLvt]; exact h1t) hi
        (hT2' t i hi (Or.inr (Or.inr (Or.inl ht)))) (by rw [hLvt]; exact hPte) hW.2.2
        (fun _ _ => ⟨by rw [hdTab]; exact hne.symm, hchEmpty⟩)
      rw [hW.1]; exact hV'
    · rw [hluEq] at hW ⊢; rw [hslEq]
      have hnEq : nL = 2 := by
        have h30 : pos.shift = 30 := hshEq
        simp [nL, h30]
      have hPte := pteRel_mutA (Tb := S1') (Lv := Zl) (k := 1) (by omega) hv3 hvm UP.pa
        (Set.mem_insert _ _) (by show Function.update Z.Lv ptr nL ptr = 1 + 1; rw [Function.update_self, hnEq])
      have hV' := R2Add.of_hiRootWriteMapE hK2 hy hj
        (hT2' (wa y 4096#u64) j hj (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩)))) hPte (J2.1.ext.ypp y hy) hW.2.2
        (fun _ _ => hchEmpty)
      rw [hW.1]; exact hV'
  have hE3 : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem (L.wr s2 lu.slot ew)) (extSlotWriteX σ2 pos.slot pte) := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, -⟩
    · rw [hluEq] at hW ⊢; rw [hslEq]
      exact E2Add.of_vsWriteE (mem' := L.mem (L.wr s2 (peAF t i) ew)) J2.1.vs.yal
        (Or.inr (Or.inl (Set.mem_insert_of_mem _ ht))) (J2.1.vs.al t ht) hi
        (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
        (Or.inl (Set.mem_insert_of_mem _ ht)) (unm_not_pp_pt J2.1.vs (J2.1.vs.pt t ht).choose_spec.1)
        (slotObjPtE (J2.1.vs.al_mod ht) hi) pte
    · rw [hluEq] at hW ⊢; rw [hslEq]
      exact E2Add.of_vsWriteE (mem' := L.mem (L.wr s2 (peAF (wa y 4096#u64) j) ew)) J2.1.vs.yal
        (Or.inr (Or.inr ⟨y, hy, rfl⟩)) (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y hy))) hj
        (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
        (sl := .root (specPtr y) j.val) (Or.inr hy) (fun hyP => J2.1.ext.ypg y hy (Or.inl hyP)) rfl pte
  have hJ3 : JAtZAX (L := L) AR Z' (L.wr s2 lu.slot ew) a (extSlotWriteX σ2 pos.slot pte) m := by
    have hSame : SameA (L := L) (extZA Z) s2 (L.wr s2 lu.slot ew) := by
      refine ⟨hW.1, hW.2.1, fun w hw => ?_⟩
      have hne : lu.slot ≠ w := by
        intro heq; subst heq
        rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
        · rw [hluEq] at hw; exact (hTO2 t ht).mem i hi hw.extMonoA
        · rw [hluEq] at hw; exact hEO2.mem (wa y 4096#u64) (Or.inr ⟨y, hy, rfl⟩) j hj hw
      rw [hW.2.2 w (hfa2 w (FootA.s1_monoA hw.extMonoA)), if_neg hne]
    have hkh : ∀ p, RelPA (extZA Z) m p → (extSlotWriteX σ2 pos.slot pte).kheap p = σ2.kheap p := by
      intro p hp
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨y, j, hy, hj, -, hslEq, -⟩
      · rw [hslEq]; exact kheap_writeX (by
          rw [slotObjPtE (J2.1.vs.al_mod ht) hi]
          intro e; subst e; exact (hTO2 t ht).obj _ hp.extMonoA rfl)
      · rw [hslEq]; exact kheap_writeX (by
          intro e; subst e; exact hEO2.obj y (Or.inr (Or.inl hy)) hp)
    have hobj : ∀ ko, (extSlotWriteX σ2 pos.slot pte).kheap (extSlotObjX pos.slot) = some ko → ExtObjA ko →
        (∃ l1, ko = .archObj (.ext (.highVSpace l1)) ∧ ∃ r ∈ Z.Y, specPtr r = extSlotObjX pos.slot) := by
      intro ko e hx
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨y, j, hy, hj, -, hslEq, -⟩
      · rw [hslEq] at e ⊢
        have hso : extSlotObjX (ExtSlot.pt (specPtr (peAF t i))) = specPtr t := slotObjPtE (J2.1.vs.al_mod ht) hi
        rw [hso] at e
        obtain ⟨pt', hk', -, -⟩ := hV3.pt t (Set.mem_insert_of_mem _ ht)
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · rw [hslEq] at e ⊢
        obtain ⟨l1, hk', -⟩ := hV3.high y hy
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        exact ⟨l1, rfl, y, hy, rfl⟩
    have hv' : ∀ p x, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.vcpu x)) →
        σ2.kheap p = some (.archObj (.vcpu x)) := fun p x e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inl ⟨x, rfl⟩); cases h
      · rwa [kheap_writeX hp] at e
    have hx' : ∀ p es, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.stage2Root es))) →
        ∃ r ∈ Z.X, specPtr r = p := fun p es e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inr (Or.inl ⟨es, rfl⟩)); cases h
      · exact J2.2.2.1.back p es (by rwa [kheap_writeX hp] at e)
    have hy' : ∀ p l1, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.highVSpace l1))) →
        ∃ r ∈ Z.Y, specPtr r = p := fun p l1 e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, -, r, hr, hreq⟩ := hobj _ e (Or.inr (Or.inr ⟨l1, rfl⟩)); exact ⟨r, hr, hreq⟩
      · exact J2.2.2.2.back p l1 (by rwa [kheap_writeX hp] at e)
    exact J2.of_sameXA hSame (by constructor <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl⟩) hkh rfl rfl hv' hx' hy'
      (fun q hq hl => ⟨Set.mem_insert_of_mem _ hq, by
        have hne : q ≠ ptr := fun e => UP.nt (e ▸ hq)
        show Function.update Z.Lv ptr nL q = 0
        rw [Function.update_of_ne hne]; exact hl⟩) hV3 hE3
      (by
        have hsubOS : ∀ y, IsSlotA Z.th y → y ∈ OS := by
          obtain ⟨⟨Rp, Nt, extra', sp, P⟩, Y', hrun, hcur, hvs, hvc, hsub⟩ := RS; exact hsub
        have hfr := restart_memkeepA (OS := OS) E0.sq.curT
          (fun t ht => by have := (E0.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
          (by rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)) hw2
        obtain ⟨raw, hactA, htag2, hun⟩ := activeHiAsidRootA E0.j.1.vs hX hrootY
          (vspaceForAsid_of_checkExtRootA (by decide) hchkOk) (by have := ha16; omega)
        have hbase' : ∀ k, lu.shift.val ≤ k → walkIdx base k 512 = walkIdx vaddr k 512 := fun k hk => by
          rw [← hbase]; exact walkIdx_baseA vaddr lu.shift.val k hk
        have hwk := hwalkF base hbase'
        have hpal : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd UP.al
        have hW' := hW
        rcases hsl with ⟨t, i, ⟨ht, h1t, hst⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, hshEq⟩
        · rw [hluEq] at hW' hwk hvf ⊢
          have hbal : Aligned (peAF t i) := peAF_alignedA (E0.j.1.vs.al_mod ht) hi
          refine linkVsuA (p := t) (i := i) (v := ew) E0.j.1.vs E0.ap.vs hfr J2 hksb2 hfa2 hsubOS E0.sys.ent.os
            hFr2 (hab.isSlot E0.j.1.place) J.ptCapIn UP.nt (fun h => hS2 (Or.inl h)) hpal UP.ytb UP.inv (fun i hi => hmem2 i hi) (Or.inl ht) hi
            ((E0.ap.vs _ (.pt t i ht hi)).1) ?_ hvf
            ⟨raw, hactA, Or.inr ⟨htag2, hun ▸ hrootY, by rw [hun]; exact hwk⟩⟩ hW'.1 ?_ ?_ hdTab ?_
          · intro b hb heq
            rcases hb with hb | hb
            · exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inr (Or.inl ht)) (J2.1.vs.al t ht) hi hb heq
            · exact (hTO2 t ht).mem i hi (heq ▸ AsidWordsA.foot (L := L) (Z := Z) (s := s2)
                (by rw [hksb2]; exact hb))
          · intro w hw hne; rw [hW'.2.2 w hw, if_neg (Ne.symm hne)]
          · rw [hW'.2.2 _ hbal, if_pos rfl]
          · refine ⟨rfl, fun q hq => ?_⟩
            rw [hslEq]
            refine kheap_writeX ?_
            rw [slotObjPtE (J2.1.vs.al_mod ht) hi]
            intro e
            have := specPtr_inj e
            subst this
            obtain ⟨_, h1, -⟩ := J2.1.vs.pool q hq
            obtain ⟨_, h2, -⟩ := J2.1.vs.pt q ht
            rw [h1] at h2; cases h2
        · rw [hluEq] at hW' hwk hvf ⊢
          have hbal : Aligned (peAF (wa y 4096#u64) j) := peAF_alignedA (waWin_modA (J2.1.vs.yal y hy)) hj
          refine linkVsuA (p := wa y 4096#u64) (i := j) (v := ew) E0.j.1.vs E0.ap.vs hfr J2 hksb2 hfa2 hsubOS
            E0.sys.ent.os hFr2 (hab.isSlot E0.j.1.place) J.ptCapIn UP.nt (fun h => hS2 (Or.inl h)) hpal UP.ytb UP.inv (fun i hi => hmem2 i hi)
            (Or.inr ⟨y, hy, rfl⟩) hj ((E0.ap.vs _ (.high y j hy hj)).1) ?_ hvf
            ⟨raw, hactA, Or.inr ⟨htag2, hun ▸ hrootY, by rw [hun]; exact hwk⟩⟩ hW'.1 ?_ ?_ hdTab ?_
          · intro b hb heq
            rcases hb with hb | hb
            · exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inr (Or.inr ⟨y, hy, rfl⟩))
                (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y hy))) hj hb heq
            · have F : FootA (L := L) (extZA Z) s2 b := AsidWordsA.foot (L := L)
                (Z := extZA Z) (s := s2) (by rw [hksb2]; exact hb)
              rw [heq] at F
              exact hEO2.mem (wa y 4096#u64) (Or.inr ⟨y, hy, rfl⟩) j hj F
          · intro w hw hne; rw [hW'.2.2 w hw, if_neg (Ne.symm hne)]
          · rw [hW'.2.2 _ hbal, if_pos rfl]
          · refine ⟨rfl, fun q hq => ?_⟩
            rw [hslEq]
            refine kheap_writeX ?_
            intro e
            have e' : specPtr q = specPtr y := e
            have := specPtr_inj e'
            subst this
            obtain ⟨_, h1, -⟩ := J2.1.vs.pool q hq
            obtain ⟨_, h2, -⟩ := J2.1.vs.high q hy
            rw [h1] at h2; cases h2)
  obtain ⟨x1, hk1, -, -, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have exc : xc = x1 := by
    have hkx' := hkx
    rw [hk1] at hkx'
    injection hkx' with h
    injection h with h
    exact h.symm
  subst exc
  have hks1 : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  have sA : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at J1 hOS1 hks1 hcpu1 hsc hw2 hFr2 hst
  have c1 : capA st s1 (cslotAddrA cte) = .PageTable ptr false asid0 va0 := (hOS1.capA hx).trans hco
  have E1 := J1.toJEntA
  have R0 := J.j.1.vs
  have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
  have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
  have hpa : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd UP.al
  have wS := writesIn_setCapA al_x al_x8 hsc
  obtain ⟨PtJ, UbJ, vrJ, -, -, -, -, -, -, linkJ, -, -, -, -, R7⟩ := J.j7
  obtain ⟨PpJ, TbJ, HrJ, TeJ, KtJ, LvJ, ReJ, bitsJ, R2J, -, -⟩ := R7
  have hH12 : H ptr = some (.other 12) := by
    have hunm : UnmCap (capA st s (cslotAddrA cte)) ptr 4096 := Or.inl ⟨rfl, asid0, va0, hco⟩
    obtain ⟨z, hz, hh⟩ := R2J.core.lookup.vh.1 _ hx ptr 4096 hunm
    have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hz.symm.trans (by norm_num))
    rw [hz12] at hh
    exact hh
  obtain ⟨Ac', hsys, hsy, hbx, hus, hj7⟩ := fin xc _ _ hkx hmemD hperfV
  have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s) := J.vsOk
  have hN := bxi_nodes E1.sys.ent.bxi
  have hnul1 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr1 : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hok : CapObjOkA Z (.PageTable ptr true vasid base) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have hM : MapAlikeA (.PageTable ptr true vasid base) (capA st s1 (cslotAddrA cte)) := by rw [c1]; exact .pt ..
  have hirq : CapOkA (stUpdA σ σ.curThread xc .restart).interruptIrqNode cte
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread xc .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧ CapRelA (capAtA (L.mem s1) (cslotAddrA cte)) ac := by
      obtain ⟨o, idx⟩ := cte
      obtain ⟨p0, e1, hc | ⟨ht, i0, hi0, e2⟩⟩ := hab
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk0, -, hr⟩ := J1.j.1.st.cnode p0 _ hc
        obtain ⟨ac, hac, hrel⟩ := hr idx rfl
        exact ⟨_, ac, hk0, hac, hrel⟩
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk0, hr⟩ := J1.j.1.st.tcb p0 ht
        obtain ⟨ac, hac, hrel⟩ := hr i0 hi0
        refine ⟨_, ac, hk0, hac, ?_⟩
        unfold cslotAddrA; rw [ofBl_tcbIdx i0 (by unfold tcbSlotsA at hi0; omega)]; exact hrel
    obtain ⟨o, ac, hko, hco', hrel⟩ := obj
    have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr false asid0 va0 := c1
    rw [e] at hko
    rw [c1'] at hrel
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco' with rfl | ⟨_, _, _, rfl⟩
    · cases hrel.2
    · cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT
      (some (asidOfA vasid, base.bv)))) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e),
      fun _ _ _ e => by
        cases e
        exact fun h => by have h2 : base.val < 2 ^ 48 := h.2; omega⟩
  -- the written word is in a window page: the shared tail
  have hv0 : ew ≠ 0#u64 := fun h => by rw [h] at hv3; exact absurd hv3 (by decide)
  have coreK : ∀ (q j : U64), XqA Z q → j.val < 512 → q.val % 4096 = 0 → q ≠ ptr → lu.slot = peAF q j →
      (∀ (Pt : Set U64), (∀ p, SchedPageA st Z OS s1 p → p ∈ Pt) →
        (∀ u ∈ OS, u ≠ cslotAddrA cte → capA st (L.wr s2 (peAF q j) ew) u = capA st s1 u) →
        capA st (L.wr s2 (peAF q j) ew) (cslotAddrA cte) = .PageTable ptr true vasid base →
        (∀ p0 ∈ Pt, ∀ i : U64, i.val < 512 → peAF p0 i ≠ peAF q j →
          L.mem (L.wr s2 (peAF q j) ew) (peAF p0 i) = L.mem s1 (peAF p0 i)) →
        L.mem (L.wr s2 (peAF q j) ew) (peAF q j) = ew →
        L.ksb (L.wr s2 (peAF q j) ew) = L.ksb s1 → L.cpu (L.wr s2 (peAF q j) ew) = L.cpu s1 →
        UnmPtSpecA st Z' m OS (L.wr s2 (peAF q j) ew) (extSlotWriteX σ2 pos.slot pte)) →
      ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
        (Ac'' Tb' : Set U64) (Lv' : U64 → Nat) (nL' : Nat),
        σ.kheap σ.curThread = some (.tcb x) ∧
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
          ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
        (.ok (.extVSpace iv), σ) ∈ D.1 ∧
        (([] : List Fl4SpecA64.Data), σ3) ∈
          (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
        JStage3A st AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL' } H OS U Ac'' Pp Tb' Lv' ia ie N E
          Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) (L.wr s2 lu.slot ew) a σ3 m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
    intro q j hq hj hqal hqne hlu hunm
    rw [hlu] at hsys hsy hbx hus hj7 ⊢
    have hal : Aligned (peAF q j) := peAF_alignedA hqal hj
    have J3 : JAtZAX (L := L) AR Z' (L.wr s2 (peAF q j) ew) a (extSlotWriteX σ2 pos.slot pte) m := by
      rw [← hlu]; exact hJ3
    have hks2 := hksb2
    have hA : ¬ AsW (L.ksb s2) (peAF q j) := by rw [hksb2]; exact XqA.offAs hT hj hq
    have hks3 : L.ksb (L.wr s2 (peAF q j) ew) = L.ksb s := (L.ksb_wr _ _ _).trans hks2
    have hcpu3 : L.cpu (L.wr s2 (peAF q j) ew) = L.cpu s := (L.cpu_wr _ _ _).trans hcpu2
    have wP : WritesIn st s2 (L.wr s2 (peAF q j) ew) (fun b => b = peAF q j) := writesIn_wr hal
    have hAsK : ∀ b, AsW (L.ksb s) b → L.mem (L.wr s2 (peAF q j) ew) b = L.mem s b := by
      intro b hb
      have hb1 : Aligned b := vo.al b (Or.inr hb)
      have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
      have hvsR := RS.vs b (Or.inr hb)
      rw [mem_wr_ne' hal hb1 (fun e => hA (by rw [e, hks2]; exact hb)), wS.mem_eq hb1 hns, ← hs1,
        mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
    have htbl : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
        L.mem (L.wr s2 (peAF q j) ew) (wa (L.ksb (L.wr s2 (peAF q j) ew)) o) ≠ 0#u64 →
        L.mem (L.wr s2 (peAF q j) ew) (wa (L.ksb (L.wr s2 (peAF q j) ew)) o) ∈ Pp := by
      intro o h1 h2 h8 hne
      have e : L.mem (L.wr s2 (peAF q j) ew) (wa (L.ksb (L.wr s2 (peAF q j) ew)) o) =
          L.mem s (wa (L.ksb s) o) := by
        rw [hks3]; exact hAsK _ ⟨o, h1, h2, h8, rfl⟩
      rw [e] at hne ⊢
      exact (J.sys.ent.vs.tbl o h1 h2 h8 hne).1
    obtain ⟨T, LvR, hty, hvok⟩ := vsPost_of_j7A (S1 := insert ptr Z.S1) hj7 htbl
    have hbufv : ∀ b, BufW Bf b → ¬ VsR (L.ksb (L.wr s2 (peAF q j) ew))
        (utVsPtA st Pp (insert ptr Z.S1 ∪ T) LvR (L.wr s2 (peAF q j) ew)) b := by
      have x : L.mem (L.wr s2 (peAF q j) ew) (peAF q j) = ew := L.mem_wr_same hal
      refine bufVs_leafA (x := peAF q j) (r := ptr) J.bufOff J.bufVs J.sys.ent.vs hty hks3 hAsK
        (fun b hb ne => ?_) ?_ (fun _ h => ?_) (fun h => ?_) (fun _ => ?_) (fun j' hj' => ?_)
      · have hb1 : Aligned b := vo.al b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b hb (slotWord_inOS hO hx h)
        have hvsR := RS.vs b hb
        rw [mem_wr_ne' hal hb1 (Ne.symm ne), wS.mem_eq hb1 hns, ← hs1, mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨_, hx, Or.inl ⟨_, _, _, hco⟩⟩))))))
      · rw [x, hv3] at h
        exact absurd h (by decide)
      · rw [x, hv3] at h
        exact absurd h (by decide)
      · rw [x, ← hdTab]
        unfold vspace.ADDR_MASK dTabA dAddrA layout.PPTR_BASE
        rfl
      · have hne : peAF q j ≠ peAF ptr j' := fun e =>
          hqne (peAF_injA hqal hpa hj hj' e).1
        rw [mem_wr_ne' hal (peAF_alignedA hpa hj') hne, hmem2 j' hj']
        exact UP.inv j' hj'
    have main := JStage3A.of_capVsFrameGA (J := J1) (hptw := Or.inl (PtSetA.map (show capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr false asid0 va0 from c1)))
      (hS := fun _ _ _ q0 _ _ _ hq0 => by
        refine ⟨Set.mem_insert_of_mem _ hq0.1, ?_⟩
        by_cases e : q0 = ptr
        · subst e; rw [Function.update_self]; omega
        · rw [Function.update_of_ne e]; exact hq0.2)
      (hT2 := fun _ _ _ _ _ _ _ h => h)
      (hpt := fun q0 _ _ h => by
        injection h with h1
        subst h1
        exact Or.inl ⟨Set.mem_insert _ _, by rw [Function.update_self]; omega⟩) (S1' := insert ptr Z.S1) (T2' := Z.T2)
      (Zl' := Function.update Z.Lv ptr nL) (Sh2' := Z.Sh2) (Tb' := insert ptr Z.S1 ∪ T) (Lv' := LvR)
      (Q := fun s' a' σ'' hw => s' = L.wr s2 (peAF q j) ew ∧ a' = a ∧ σ'' = extSlotWriteX σ2 pos.slot pte ∧ hw = Z.hw)
      RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
      cte hab hEnc hca hTr1 hnul1 (fun h => by cases h) (by rw [c1]; exact fun h => by cases h) hM hok hirq hsci (Pj := True) (fun _ _ _ _ _ e => by cases e; exact Or.inr ⟨UP.nt, fun h => hS2 (Or.inl h)⟩)
      (fun s2' σ2' hs2 hσ2' HSs' wc jxP hst2 hcx => by
        have es : s2' = s2 := okinj (hs2.symm.trans hsc)
        subst es
        have eσ : σ2' = σ2 := setCap_detA hσ2' hσ2
        subst eσ
        obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
        obtain ⟨Qb, Rb, q0⟩ := J1.sys.ent.bxi.1
        have vP : VsR (L.ksb s1) Pt (peAF q j) := vsW_pageA link hq.sched hj
        have offT : ∀ t ∈ Z.T, (peAF q j).val < t.val ∨ t.val + 4096 ≤ (peAF q j).val := fun t ht => by
          have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
          exact (q0.omega _ (vr.om _ vP)).2.1 t hth
        have osk3 : OSKeep st OS s2' (L.wr s2' (peAF q j) ew) :=
          osKeep_ofA hO fun w' hw' hin => wP.mem_eq hw' (fun e => vr.os w' (e ▸ vP) hin)
        obtain ⟨hcx', hco2⟩ := capA_setCapA hO hx hEnc hs2
        have hnew : capA st (L.wr s2' (peAF q j) ew) (cslotAddrA cte) = .PageTable ptr true vasid base := by
          rw [osk3.capA hx, hcx']
        have hkeep : ∀ u ∈ OS, u ≠ cslotAddrA cte →
            capA st (L.wr s2' (peAF q j) ew) u = capA st s1 u := fun u hu e => by
          rw [osk3.capA hu, hco2 u hu e]
        have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2' u) (capA st s1 u) := fun u hu => by
          by_cases e : u = cslotAddrA cte
          · subst e; rw [hcx']; exact hM
          · rw [hco2 u hu e]; exact .refl _
        have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
          RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
        have wA : WritesIn st s1 s2' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG wc
        have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
          fun b hb => os_capw hO hb.1 hb.2
        obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
        have ib : ∀ t ∈ Z.T, L.mem s2' (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
          fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
        obtain ⟨HS2, hdp⟩ := extWrite_vsA σ2' pos.slot pte
        have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
            L.mem (L.wr s2' (peAF q j) ew) (wa t K) = L.mem s2' (wa t K) := by
          intro t ht K hK' h8
          have hta := J1.sr.core.tcbs t ht
          have hvv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
          refine wP.mem_eq (field_aligned hta (by omega) h8) (fun e => ?_)
          have := offT t ht
          rw [← e] at this
          omega
        have hib : ∀ t ∈ Z.T, IbSame (L := L) s2' (L.wr s2' (peAF q j) ew) t := fun t ht => by
          refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
          · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
          · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
        have hj7' := hj7
        obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
        have hBw : ∀ b, (SlotWordA (cslotAddrA cte) b ∨ b = peAF q j) →
            L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
          rcases hb with hsl' | rfl
          · have hal' : Aligned b := by rcases hsl' with rfl | rfl; exact al_x; exact al_x8
            exact (os_capw hO hal' (Or.inr ⟨slotWord_inOS hO hx hsl', Set.notMem_empty _⟩)).elim Or.inr
              fun h' => Or.inl (Or.inl h'.1)
          · exact Or.inl (Or.inl (vr.om _ vP))
        have hsp : ∀ q', SchedPageA st { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } OS
            (L.wr s2' (peAF q j) ew) q' → SchedPageA st Z OS s1 q' :=
          fun q' h => SchedPageA.backPtMapA hx c1 hnew hkeep h
        have hks31 : L.ksb (L.wr s2' (peAF q j) ew) = L.ksb s1 := hks3.trans hks1.symm
        have hcpu31 : L.cpu (L.wr s2' (peAF q j) ew) = L.cpu s1 := hcpu3.trans hcpu1.symm
        have G := JStage3A.keepGhostA (hw := Z.hw) (s' := L.wr s2' (peAF q j) ew) J1 hks31 hcpu31
        have hptr : ptr ∈ Pt := link ptr (by
          unfold SchedPageA
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, Or.inl ⟨_, _, _, c1⟩⟩)))))))
        have hptrV : ∀ j' : U64, j'.val < 512 → VsR (L.ksb s1) Pt (peAF ptr j') := fun j' hj' =>
          Or.inl ⟨ptr, hptr, core.num.U64.wrapping_mul j' 8#u64, by rw [wm8_valA hj']; omega,
            by rw [wm8_valA hj']; omega, rfl⟩
        have hvsF : ∀ b, VsFootA Z.Pp (insert ptr Z.S1) Z.Y (L.ksb s1) b →
            VsFootA Z.Pp Z.S1 Z.Y (L.ksb s1) b ∨ ∃ j' : U64, j'.val < 512 ∧ b = peAF ptr j' := by
          intro b hb
          cases hb with
          | asid j' hj' => exact Or.inl (.asid j' hj')
          | pool q0' j' hq hj' => exact Or.inl (.pool q0' j' hq hj')
          | pt q0' j' hq hj' =>
            rcases Set.mem_insert_iff.1 hq with rfl | hq
            · exact Or.inr ⟨j', hj', rfl⟩
            · exact Or.inl (.pt q0' j' hq hj')
          | high q0' j' hq hj' => exact Or.inl (.high q0' j' hq hj')
        have h12 : ∃ q0' z, H q0' = some (.other z) ∧ q0'.val ≤ ptr.val ∧ ptr.val + 4096 ≤ q0'.val + 2 ^ z :=
          ⟨ptr, 12, hH12, le_refl _, by norm_num⟩
        have hword : ∀ p0 ∈ Pt, ∀ i : U64, i.val < 512 → peAF p0 i ≠ peAF q j →
            L.mem (L.wr s2' (peAF q j) ew) (peAF p0 i) = L.mem s1 (peAF p0 i) := fun p0 hp0 i hi hne => by
          have hv : VsR (L.ksb s1) Pt (peAF p0 i) := Or.inl ⟨p0, hp0, core.num.U64.wrapping_mul i 8#u64,
            (wm8_offA hi).1, (wm8_offA hi).2, rfl⟩
          have hbal : Aligned (peAF p0 i) := vr.al _ hv
          have hns : ¬ SlotWordA (cslotAddrA cte) (peAF p0 i) := fun h => vr.os _ hv (slotWord_inOS hO hx h)
          exact (wP.mem_eq hbal hne).trans (wS.mem_eq hbal hns)
        have hU9 := hunm Pt link hkeep hnew hword (L.mem_wr_same hal) hks31 hcpu31
        refine ⟨_, a, extSlotWriteX σ2' pos.slot pte, Z.hw, fun b => b = peAF q j, Ac',
          ⟨wP, fun Pt'' Ub'' vr'' link'' b e => by rw [e]; exact vsW_pageA link'' hq.sched hj,
            fun b e hbuf => J1.bufOff.page b hbuf q hq.sched (core.num.U64.wrapping_mul j 8#u64)
              (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega) (by rw [e]; rfl),
            HS2, rfl, hdp, J3,
            ⟨⟨J1.sys.ent.heap, hbx, hO, hus, hty, by rw [hks3]; exact E0.sys.ent.ksw⟩, hsys⟩, hvok, hbufv,
            W7.inv_of_capw J1.sq (wS.trans wP) hBw, ac'.case.po, ?_, ?_, hU9,
            ⟨J1.bufOff.os, fun b hb hf => ?_, fun b hb q' hq' => J1.bufOff.page b hb q' (hsp q' hq'),
              J1.bufOff.vcw,
              fun bp hbp => (J1.bufOff.pin bp hbp).keepF fun t ht hO' _ _ r x1 x2 x3 x4 e =>
                ⟨ht, hO', r, x1, x2, x3, x4, by
                  rw [hkeep _ hO' (fun e1 => by rw [e1, c1] at e; cases e)]; exact e⟩⟩,
            J7A.growPtMapA hx hnew (fun _ h => h) hj7,
            fun h p0 bytes hp0 => h p0 bytes (JointObjectA.shrinkS1A hH12 hp0),
            fun h => ⟨h.vcpu, h.reply, h.asid, h.tvcpu, h.vcDeadRun, h.replyTcb⟩,
            fun h => ⟨fun u hu q0' b0 fi hc p0 bytes hp0 =>
              h.obj u hu q0' b0 fi hc p0 bytes (JointObjectA.shrinkS1A hH12 hp0), h.ks, h.idle, h.sep⟩,
            fun h => h,
            ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, fun b hb => ?_, G.1.ext⟩, Set.subset_union_left,
            fun p0 hp0 => ?_, ⟨fun p0 hp0 => ?_, G.2.2.1.roots⟩, fun b hb => ?_, fun q0' hq0' => ?_,
            ⟨fun q0' hq0' j' hj' hf => G.2.2.2.2.2.mem q0' hq0' j' hj' (FootA.monoA
              (Z := extZA { Z with hw := Z.hw, S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL })
              rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) (fun _ h => h) hf), G.2.2.2.2.2.obj⟩, hsy⟩,
          rfl, rfl, rfl, rfl⟩
        · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st hst2
            (fun t ht => (J1.j.1.thT t).2 ht) HSs' ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
        · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
            by_cases e1 : sbWordA t = cslotAddrA cte
            · rw [e1, hnew] at h; cases h
            · rw [hkeep _ (sbS t ht) e1] at h
              have hn := J1.bufNative t ht
              rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
              exact hn)
        · rw [hks31] at hf
          rcases hvsF b hf with hf | ⟨j', hj', e⟩
          · exact J1.bufOff.vs b hb hf
          · exact J1.bufOff.page b hb ptr (by
              unfold SchedPageA
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, Or.inl ⟨_, _, _, c1⟩⟩)))))))
              (core.num.U64.wrapping_mul j' 8#u64) (by rw [wm8_valA hj']; omega) (by rw [wm8_valA hj']; omega)
              (by rw [e]; rfl)
        · rw [hks31] at hb
          rcases hvsF b hb with hf | ⟨j', hj', e⟩
          · have := G.1.vs b (by rw [hks31]; exact hf)
            exact this
          · subst e
            exact ⟨fun h => UP.os j' hj' h, fun t ht => UP.tcb j' hj' t ht⟩
        · rcases hp0 with hp0 | hp0
          · exact J1.ptH p0 (Or.inl hp0)
          · rcases Set.mem_insert_iff.1 hp0 with rfl | hp0
            · exact h12
            · exact J1.ptH p0 (Or.inr hp0)
        · rcases hp0 with ((hp0 | hp0) | hp0) | hp0
          · exact G.2.2.1.pages p0 (Or.inl (Or.inl (Or.inl hp0)))
          · rcases Set.mem_insert_iff.1 hp0 with rfl | hp0
            · exact h12
            · exact G.2.2.1.pages p0 (Or.inl (Or.inl (Or.inr hp0)))
          · exact G.2.2.1.pages p0 (Or.inl (Or.inr hp0))
          · exact G.2.2.1.pages p0 (Or.inr hp0)
        · rw [hks31] at hb
          rcases hvsF b hb with hf | ⟨j', hj', e⟩
          · exact J1.vsVc b hf
          · rw [e]; exact vr.vc _ (hptrV j' hj')
        · rcases Set.mem_insert_iff.1 hq0' with e | hq0'
          · rw [e]; exact TabOffA.regrowA hks3 hcpu3 ((J.unmPt.pt _ hx ptr asid0 va0 hco).off)
          · exact TabOffA.regrowA hks31 hcpu31 (J1.tabS1 q0' hq0'))
    obtain ⟨_, _, s3', a3', σ3', hw, P, Ac'', -, hσk, HSsk, HSvk, -, -, Jf, e1, e2, e3, e4⟩ := main
    subst e1 e2 e3 e4
    exact ⟨_, _, _, Ac'', insert ptr Z.S1 ∪ T, LvR, nL, hkx, hset, hmemD, hperfV, Jf,
      (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩
  -- the two places the descriptor can be written
  rcases hslR with ⟨t, i, ⟨⟨ht, h1t, hst'⟩, hreach⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hyr, hj, hluEq, hslEq, hshEq⟩
  · have hj7c := hj7
    rw [hluEq] at hj7c
    have hne : t ≠ ptr := fun e => UP.nt (e ▸ ht)
    refine coreK t i (Or.inr (Or.inr ht)) hi (R0.al_mod ht) hne hluEq ?_
    intro Pt link hkeep hnew hword hv' hk31 hcpu31
    have hz : ∀ u ∈ OS, ∀ q, ((∃ a w, capA st (L.wr s2 (peAF t i) ew) u = .PageTable q false a w) ∨
        ∃ a, capA st (L.wr s2 (peAF t i) ew) u = .Pml4 q false a) → q ≠ t := by
      intro u hu q hc e
      subst e
      apply hv0
      obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, R7f⟩ := hj7c
      obtain ⟨_, _, _, _, _, _, _, _, R2f, -, -⟩ := R7f
      have ho : (core.num.U64.wrapping_mul i 8#u64).val < 4096 ∧
          (core.num.U64.wrapping_mul i 8#u64).val % 8 = 0 := by rw [wm8_valA hi]; omega
      rw [← hv']
      rcases hc with ⟨a', w', hc⟩ | ⟨a', hc⟩
      · exact R2f.core.lookup.zr u hu q 4096 (Or.inl ⟨rfl, a', w', hc⟩) _ ho.1 ho.2
      · exact R2f.capRefs.nativeEmpty u hu q a' hc _ ho.1 ho.2
    have keepC : ∀ u ∈ OS, ∀ c, capA st (L.wr s2 (peAF t i) ew) u = c → (∀ q a w, c = .PageTable q false a w ∨
        c = .Pml4 q false a ∨ c = .Ept q 0#u64 false a w ∨ c = .HighVSpace q false a → capA st s1 u = c) := by
      intro u hu c hc q a' w hk0
      by_cases e : u = cslotAddrA cte
      · subst e
        rw [hnew] at hc
        rw [← hc] at hk0
        rcases hk0 with h | h | h | h <;> cases h
      · rw [← hkeep u hu e]; exact hc
    obtain ⟨tp1, kp1, -⟩ := R0.pt t ht
    have hpk1 : (stUpdA σ σ.curThread xc .restart).kheap (specPtr t) = some (.archObj (.pageTable tp1)) :=
      stUpd_keep hkx kp1 (fun _ h => by cases h)
    refine UnmPtSpecA.ofOneTableA (Z := Z) (Z' := Z') (Pt := Pt) (p := t) (i := i) (R0.al_mod ht) hi
      J.j.1.ext.xal R0.yal
      (fun r hr e => (J.j.1.ext.pgd _ (Or.inr ⟨r, hr, Or.inr rfl⟩)).1 (Or.inr (Or.inl (e ▸ ht))))
      (fun y hy e => R0.ytb y hy (e ▸ ht)) (fun u hu => ?_) (fun u hu q a' w hc => ?_)
      (fun u hu q a' hc => ?_) keepC hword link (fun q h => TabOffA.regrowA hk31 hcpu31 h)
      (fun q ao hne' h => ?_) hpk1 (fun u hu q a' hc => ?_)
      (fun r hr e => (J.j.1.ext.pgd _ (Or.inr ⟨r, hr, Or.inl rfl⟩)).1 (Or.inr (Or.inl (e ▸ ht)))) J1.unmPt
    · by_cases hs0 : IsSlotA Z.th u
      · exact J1.j.capObj hs0
      · rw [hnul1 u hu hs0]
        exact CapObjOkA.null Z
    · by_cases e : u = cslotAddrA cte
      · subst e
        rw [c1] at hc
        injection hc with h1
        subst h1
        exact ⟨hpa, hne.symm⟩
      · have hc3 : capA st (L.wr s2 (peAF t i) ew) u = .PageTable q false a' w := by rw [hkeep u hu e]; exact hc
        refine ⟨?_, hz u hu q (Or.inl ⟨a', w, hc3⟩)⟩
        rw [hOS1.capA hu] at hc
        have hunm' : UnmCap (capA st s u) q 4096 := Or.inl ⟨rfl, a', w, hc⟩
        obtain ⟨z, hzz, hh⟩ := R2J.core.lookup.vh.1 u hu q 4096 hunm'
        have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hzz.symm.trans (by norm_num))
        have := J.sys.ent.heap.align q _ hh
        rw [hz12] at this
        exact this
    · have hs0 : IsSlotA Z.th u := Classical.byContradiction fun h => by rw [hnul1 u hu h] at hc; cases hc
      have hok0 : CapObjOkA Z (capA st s1 u) := J1.j.capObj hs0
      rw [hc] at hok0
      exact R0.al_mod (hok0.2.2.2.1 q false a' rfl).1
    · rw [kheap_writeX (by rw [hslEq, slotObjPtE (R0.al_mod ht) hi]; exact hne')]
      exact HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · by_cases e : u = cslotAddrA cte
      · subst e; rw [c1] at hc; cases hc
      · exact hz u hu q (Or.inr ⟨a', by rw [hkeep u hu e]; exact hc⟩)
  · have hym : (wa y 4096#u64).val % 4096 = 0 := waWin_modA (R0.yal y hy)
    refine coreK (wa y 4096#u64) j (Or.inr (Or.inl ⟨y, hy, rfl⟩)) hj hym (UP.ytb y hy) hluEq ?_
    intro Pt link hkeep hnew hword hv' hk31 hcpu31
    have keepC : ∀ u ∈ OS, ∀ c, capA st (L.wr s2 (peAF (wa y 4096#u64) j) ew) u = c → (∀ q a w,
        c = .PageTable q false a w ∨ c = .Pml4 q false a ∨ c = .Ept q 0#u64 false a w ∨
        c = .HighVSpace q false a → capA st s1 u = c) := by
      intro u hu c hc q a' w hk0
      by_cases e : u = cslotAddrA cte
      · subst e
        rw [hnew] at hc
        rw [← hc] at hk0
        rcases hk0 with h | h | h | h <;> cases h
      · rw [← hkeep u hu e]; exact hc
    have uniq : ∀ y', ActiveHighRootA (L.mem s) (L.ksb s) Z.Pp y' → ∀ u ∈ OS, ∀ a', capA st s u = .HighVSpace y' false a' →
        False := by
      intro y' ⟨asid0', raw, ⟨hi', lo, hhi, hlo, hasid, pool, hpool, hpne, htab, hw, hrne⟩, htag, hun⟩ u hu a' hc'
      obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, r2⟩ := J.j7
      obtain ⟨PpJ', _, _, _, _, _, _, _, R2, -, -⟩ := r2
      have hksF : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by
        have := J.sr.ksFit
        unfold ksSizeA at this
        omega
      have hP : pool ∈ PoolSet st Z.Pp s := PoolSet.ofActiveA hpool ⟨hpne, hi', hhi, htab⟩ hksF
      have hP7 : pool ∈ PoolSet st PpJ' s := by
        obtain ⟨-, o, h1, h2, h3, h4, h5⟩ := hP
        rw [← h4]
        have hty : VsTyR st (L.ksb s) (PoolSet st Z.Pp s) ∅ Tb Lv s := by rw [J.pp]; exact J.sys.ent.vs
        exact R2.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
      have act : ActiveAsidRoot st PpJ' s asid0' raw := by
        have h127 : (hi' &&& 127#u64) = hi' := UScalar.eq_of_val_eq (by
          rw [and_maskA hi' 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
        have hat : wa (L.ksb s) (AtOff hi') = atAF (L.ksb s) hi' := by unfold AtOff atAF; rw [h127]
        have ho : (core.num.U64.wrapping_mul lo 8#u64).val = 8 * lo.val := wm8_valA hlo
        exact ⟨hi', core.num.U64.wrapping_mul lo 8#u64, hhi, by omega, by omega, by omega, pool, hP7,
          by rw [hat]; exact htab, hw, hrne⟩
      obtain ⟨x', hx', cap⟩ := R2.core.root.backed asid0' raw act
      have t2 : raw &&& 3#u64 = 2#u64 := UScalar.eq_of_val_eq (by rw [and3_valA]; exact htag)
      rcases cap with ⟨bad, -⟩ | ⟨bad, -⟩ | ⟨-, cap⟩
      · rw [t2] at bad; exact absurd bad (by decide)
      · rw [t2] at bad; exact absurd bad (by decide)
      have er : raw &&& ~~~3#u64 = y' := hun
      rw [er] at cap
      have e := R2.capRefs.unique u hu x' hx' (3, y') (by rw [hc']; rfl) (by rw [cap]; rfl) (by rw [hc']; rfl)
      rw [e, hc'] at cap
      cases cap
    refine UnmPtSpecA.ofValidWrA (Z := Z) (Z' := Z') (Pt := Pt) (b := peAF (wa y 4096#u64) j) (o := specPtr y)
      (.nslot _ (.vs _ (.high y j hy hj)))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩)))))) keepC hword link
      (fun _ _ q _ h => TabOffA.regrowA hk31 hcpu31 h)
      (fun q ao hq h => ?_) (fun u hu p a' v hc => ?_) (fun u hu p a' hc => ?_) J1.unmPt
    · rw [kheap_writeX (by rw [hslEq]; exact hq)]
      exact HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · have hpX : p ∈ Z.X := (J1.j.capObj (by
        by_contra h
        rw [hnul1 u hu h] at hc; cases hc)).2.1 p 0#u64 false a' v hc
      have pa8 := J1.j.1.ext.xal p hpX
      have g1 := J1.j.1.ext.pgd p (Or.inr ⟨p, hpX, Or.inl rfl⟩)
      have g2 := J1.j.1.ext.pgd (wa p 4096#u64) (Or.inr ⟨p, hpX, Or.inr rfl⟩)
      refine ⟨fun k hk' => ⟨peAF_ne_tabA hym (by have := al4kE pa8; omega) hj hk'
        (fun e => g1.1 (Or.inr (Or.inr ⟨y, hy, e⟩))), peAF_ne_tabA hym (by have := al4kHiE pa8; omega) hj hk'
        (fun e => g2.1 (Or.inr (Or.inr ⟨y, hy, e⟩)))⟩, fun e => g1.2 (specPtr_inj e ▸ hy)⟩
    · have hpY : p ∈ Z.Y := (J1.j.capObj (by
        by_contra h
        rw [hnul1 u hu h] at hc; cases hc)).2.2.1 p false a' hc
      have ne : p ≠ y := fun e => uniq y hyr u hu a' (by rw [← e, ← hOS1.capA hu]; exact hc)
      refine ⟨fun k hk' => peAF_ne_tabA hym (waWin_modA (R0.yal p hpY)) hj hk' (fun e => ne ?_),
        fun e => ne (specPtr_inj e)⟩
      refine UScalar.eq_of_val_eq ?_
      have := congrArg UScalar.val e
      rw [waWin_valA (R0.yal p hpY), waWin_valA (R0.yal y hy)] at this
      omega

end

end

end Fl4ProofsA64.P3
