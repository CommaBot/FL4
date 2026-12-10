/-
P3 (aarch64, A64-P3 S3 gen 25, ruling 22:14Z item 3 and Q3): **the whole-step `JAtZAX` tops of `ARMPageUnmap` and
`ARMPageTableUnmap` on an FL4 root** (`performExtVSpace` `.pageUnmap` / `.tableUnmap`, `P3/ExtVsPerfA`): the caller's
restart (`JEntA.restartA`), the Ext unmap lifted as `P3/FinVsXA`'s `JAtZAX.of_extClearA`, for a table the zeroing
(`P3/TabZeroA`'s `zero_relA` and `JAtZAX.of_zeroA`), then the cap write as `P3/SetCapJA`'s `JAtZAX.of_setcapA` — with
`JAtZAX` and the MDB tree after the whole step. The x86 counterparts are `EptCore.frameUnmapF` (`P3/EptFrameUnmap`) and
`P3/EptTableUnmapDec`.

* **`unmap_postJA`**: after an `ExtUnmapRelE` unmap, FL4 is an arch step to a state with `JAtZAX` (the entry's, or
  `JAtZAX.of_extClearA`'s), the `OS` slots and `ksb` / `cpu` kept (`osKeep_ofA`); `then_setcapA` the FL4 run shape.
* **`page_unmap_jA`** (the `ARMPageUnmap` top), **`pt_unmap_jA`** (the `ARMPageTableUnmap` top, with the zeroing).

Lemma hypotheses (not premises): `VsPgOffOSA Z OS` — the words of the VSpace pages an Ext unmap or the zeroing writes
(Stage-2 pages, windows' level-1 pages, Stage-1 tables) are in no `OS` slot (A64 P1's `PtW` / `HeapOK` at integration,
as `SlotApA.vs` for `VsR` words); the new cap's `EncWf` / `CapRelA` / `UA` / `CapObjOkA` (as gen 22's
`restart_setcapJA`), the table's membership (`Z.T2`, or `Z.S1` at depth ≥ 1). Decode-site hypotheses: `TabOffA`,
`ExtTabOffA`. No named premise beyond `S2IpaE` [P] (read by the unmaps). No existing statement changed.

**S3 gen 26 (ruling Q4): the arch state after the tops is FL4's returned one.** The unmaps' continuation is a flush of
the entry's arch state (`P3/ExtVsTopA`'s `FlushE` / `ArchFlE`), `FlushE.arA` keeps `AR` across it under `ArchKeepsA`
[P] (`P3/VsMapJA`, extended by the four Ext flushes), so **changed statements (forced by Q4)**: `page_unmap_jA` /
`pt_unmap_jA` take `K : ArchKeepsA ar AR` and conclude `fa ⦃ a' => JAtZAX AR Z s3 a' σ3 m ⦄` (was `JAtZAX` at the
entry's `a`); `unmap_postJA` takes `ArchFlE ar a fk` and also gives `FlushE ar a fa`.

**S3 gen 28**: the table zeroing after an unmap is factored out as **`zero_postA`** (`zero_relA`, `JAtZAX.of_zeroA`,
the `OS` slots kept), shared by `pt_unmap_jA` (proof only, statement unchanged) and the gen-29 mapped Stage-1 table top.

**S3 gen 29 (ruling 00:45Z items 3–4). Changed statements**: `page_unmap_jA` / `pt_unmap_jA` also conclude
`CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3` (`P3/CarryA`: `PtCapInA` and `FinInvA` kept — the `OS` slots kept,
the slot's write `CapFinEqA` to the old cap and no mapped table cap, the spec side `TyKeepA` by
`perfExtPgUnmap_tyA` / `perfExtPtUnmap_tyA`).
-/
import Fl4ProofsA64.P3.TabZeroA
import Fl4ProofsA64.P3.SetCapJA
import Fl4ProofsA64.P3.VsMapJA
import Fl4ProofsA64.P3.CarryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The VSpace pages' words are in no slot** (lemma hypothesis, module docstring). -/
def VsPgOffOSA (Z : XSetsA) (OS : Set U64) : Prop :=
  ∀ q j : U64, j.val < 512 → (q ∈ S2PgE Z.X Z.T2 ∨ (∃ y ∈ Z.Y, q = wa y 4096#u64) ∨ q ∈ Z.S1) →
    ¬ InOS OS (peAF q j)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- A step keeping every aligned word of the `OS` slots keeps them (`OSKeep`). -/
theorem osKeep_ofA {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s' : S}
    (hm : ∀ w, Aligned w → InOS OS w → L.mem s' w = L.mem s w) : OSKeep st OS s s' := fun y hy => by
  obtain ⟨v8, v16, v24⟩ := vals hO hy
  exact ⟨hm _ (hO.al0 hy) ⟨y, hy, Nat.le_refl _, by omega⟩,
    hm _ (hO.al hy (k := 8#u64) (by simp) (by simp)) ⟨y, hy, by omega, by omega⟩,
    hm _ (hO.al hy (k := 16#u64) (by simp) (by simp)) ⟨y, hy, by omega, by omega⟩,
    hm _ (hO.al hy (k := 24#u64) (by simp) (by simp)) ⟨y, hy, by omega, by omega⟩⟩

/-- (gen 26, ruling Q4) **A flush keeps the arch relation** (`ArchKeepsA` [P]). -/
theorem FlushE.arA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {fa : Result A} (h : FlushE ar a fa) {hw : HwRootA}
    (ha : AR a hw) : fa ⦃ a' => AR a' hw ⦄ := by
  unfold FlushE at h
  rcases h with rfl | ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (WP.spec_ok _).2 ha
  · exact K.invS2Page a hw x y ha
  · exact K.invS2Vmid a hw x ha
  · exact K.invHiPage a hw x ha
  · exact K.invHiVs a hw x ha

/-- **After an Ext unmap** (module docstring): FL4's unmap is an arch step `fa` (gen 26: a flush of `a`, `FlushE`)
returning a state `s2` (the entry's, or one zero write into a VSpace page), with `JAtZAX` at `(s2, σu)`, the `OS`
slots and `ksb` / `cpu` kept. -/
theorem unmap_postJA {ar : machine.Arch A} {fk : S → Result (S × A)} (hfk : ArchFlE ar a fk) {u : Result (S × A)}
    {σu : Fl4SpecA64.State Unit} (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) (hpOS : VsPgOffOSA Z OS)
    (h : ExtUnmapRelE Z.Pp Z.S1 Z.Lv Z.X Z.Y Z.T2 Z.Sh2 σ st s a fk u ({((), σu)}, False)) :
    ∃ (s2 : S) (fa : Result A), FlushE ar a fa ∧ u = (do let a1 ← fa; ok (s2, a1)) ∧ JAtZAX (L := L) AR Z s2 a σu m ∧
      OSKeep st OS s s2 ∧ L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s := by
  rcases h with ⟨hu, hW⟩ | ⟨w, σ', hu, hW, hR, hE, hw⟩
  · obtain rfl := sing_stA hW
    exact ⟨s, ok a, Or.inl rfl, by rw [hu, bind_ok], J, fun y _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · obtain rfl := sing_stA hW
    have J1 := J.of_extClearA hfa hTO hEO hw hR hE
    obtain ⟨⟨q, j, hj, rfl, hq4, hq⟩, -⟩ := hw
    have hal' : Aligned (peAF q j) := peAF_alignedA (Nat.mod_eq_zero_of_dvd hq4) hj
    obtain ⟨fa, hfl, hfa'⟩ := hfk (L.wr s (peAF q j) 0#u64)
    exact ⟨_, fa, hfl, hu.trans hfa', J1, osKeep_ofA hO fun w' hw' hin => by
        rw [L.mem_wr _ _ _ _ hal' hw', if_neg fun (e : peAF q j = w') => hpOS q j hj hq (e ▸ hin)],
      L.ksb_wr _ _ _, L.cpu_wr _ _ _⟩

/-- FL4's unmap, then the cap write. -/
theorem then_setcapA {u : Result (S × A)} {fa : Result A} {s2 s3 : S} (hu : u = (do let a1 ← fa; ok (s2, a1)))
    {x : U64} {c : capability.Cap} (hsc : obj.Slot.set_cap st x s2 c = ok s3) :
    (do let (s2', a1) ← u
        let s3' ← obj.Slot.set_cap st x s2' c
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3', a1)) =
      (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) := by
  rw [hu]
  simp only [bind_tc_eq, Std.bind_assoc, bind_ok, hsc]

set_option maxHeartbeats 2000000 in
/-- **The `ARMPageUnmap` top on an FL4 root** (module docstring; x86 `EptCore.frameUnmapF`): the restart, the Ext
unmap (`P3/ExtVsPerfA`'s `perform_pgUnmapXA`) and the cap write of the unmapped frame, with `JAtZAX` and the tree
after (for every root kind `k` the decoder's `extKindOfAsid` gives, at the restart's state). -/
theorem page_unmap_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s) (hpOS : VsPgOffOSA Z OS)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev isEpt : Bool) (h0 : asid ≠ 0#u64)
    (h16 : asid.val < 65536) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va)
    (hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64))
    (hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64) (.archObjectCap (Fl4SpecA64.extUnmappedFrame
      (absFrameE isEpt (specPtr fp) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))))
    (hua : UA (.Frame fp sz rt dev false false 0#u64 0#u64) (.Frame fp sz rt dev true isEpt asid va))
    (hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64)) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      ∀ k : Fl4SpecA64.ExtRootKind, (isEpt = false → Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart)
          (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1) →
        TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (fa : Result A),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev true isEpt asid va) call buf ex =
            (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
            (absFrameE isEpt (specPtr fp) Rt (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) cte)
            (stUpdA σ σ.curThread x .restart)).1 ∧
          fa ⦃ a' => JAtZAX (L := L) AR Z s3 a' σ3 m ⦄ ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3) := by
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot E.j.1.place)
  obtain ⟨⟨Rp, Nt, extra, sp, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ := RS
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P Y hrun hcur hvs hvc
  refine ⟨x, hkx, hset, fun k hk hTr hnul => ?_⟩
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst E1 hOK hks hcpu
  have hN := bxi_nodes E1.sys.ent.bxi
  obtain ⟨σu, fk, hfk, hperf, hU⟩ := perform_pgUnmapXA (ar := ar) (a := a) E1.j.1.vs E1.j.1.ext
    (by rw [hks]; exact hK) (by rw [hks]; exact hT) E1.j.2.2.1.obj hIpa h16 sz va fp isEpt hVa Rt dev k hk cte
  obtain ⟨s2, fa, hfl, hu, J2, hk2, hks2, hcpu2⟩ := unmap_postJA hfk E1.j (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl)
    (fun q hq => (hTO q hq).of_ksA hks hcpu) (hEO.of_ksA hks hcpu) E1.sys.ent.os hpOS hU
  have hk12 := hOK.trans' hk2
  obtain ⟨s3, σ3, hsc, hσ3, -, -, J3, T3⟩ := J2.of_setcapA E1.sys.ent.os hsub
    (footNOff_ksA hks2 hcpu2 (footN_offA E1)) (footNAl_ksA hks2 hcpu2 (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca (hTr.keepO hk12) (fun y hy hn => by rw [hk12.capA hy]; exact hnul y hy hn)
    (fun h => by cases h) (by rw [hk12.capA hos, hcap]; exact fun h => by cases h) (by rw [hk12.capA hos, hcap]; exact hua)
    hok (PtSrcA.nopt fun _ _ _ _ h => by cases h)
  refine (fun hP => ⟨s3, σ3, fa, ?_, hP, WP.spec_mono (hfl.arA K J3.1.ar) fun _ h => J3.of_arA h, T3,
    fun C => C.of_setcapA E1.sys.ent.os hsub hTr hk12 hos hEnc hsc (fun _ _ _ h => by cases h)
      (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.frameA _ _ _ _ _ _ _ _)
      ((TyKeepA.stUpdA hkx _).trans (perfExtPgUnmap_tyA _ _ _ _ _ hP))⟩) ?_
  all_goals first
    | (rw [page_unmap_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev isEpt call buf ex h0, hst, bind_ok]
       exact then_setcapA hu hsc)
    | (rw [hperf]
       exact ⟨((), σ3), hσ3, rfl⟩)

/-- FL4's unmap then the zeroing of the table `p`. -/
theorem then_zeroA {u : Result (S × A)} {fa : Result A} {s2 : S} (hu : u = (do let a1 ← fa; ok (s2, a1))) (p : U64) :
    (do let (s3, a2) ← u
        let s4 ← st.zero s3 p 4096#u64
        ok (s4, a2)) = (do let a1 ← fa; ok (L.zr s2 p 4096#u64, a1)) := by
  rw [hu]
  simp only [bind_tc_eq, Std.bind_assoc, bind_ok, L.zero_eq]

/-- (S3 gen 28) **The table zeroing after an unmap**: FL4's `zero(p, 4096)` against the spec's 512 `store_pte`s
(`zero_relA`), `JAtZAX` after (`JAtZAX.of_zeroA`), the `OS` slots, `ksb` and `cpu` kept. Shared by `pt_unmap_jA` and
`P3/UnmapS1JA`'s `pt_unmapS1_decJA`. -/
theorem zero_postA {s2 : S} {σu : Fl4SpecA64.State Unit} (J2 : JAtZAX (L := L) AR Z s2 a σu m)
    (hfa : ∀ w, FootA (L := L) Z s2 w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q)
    (hEO : ExtTabOffA (L := L) Z m s2) (hK : Aligned (L.ksb s2)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2))
    {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) (hpOS : VsPgOffOSA Z OS) {ptr : U64}
    (hp : (ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr) ∨ ptr ∈ Z.T2) :
    ∃ t', Fl4Spec.NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
          (Fl4SpecA64.uptoEnumStep (specPtr ptr) (specPtr ptr + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu =
        ({((), ptSetA σu (specPtr ptr) t')}, False) ∧
      JAtZAX (L := L) AR Z (L.zr s2 ptr 4096#u64) a (ptSetA σu (specPtr ptr) t') m ∧
      OSKeep st OS s2 (L.zr s2 ptr 4096#u64) ∧ L.ksb (L.zr s2 ptr 4096#u64) = L.ksb s2 ∧
      L.cpu (L.zr s2 ptr 4096#u64) = L.cpu s2 := by
  have hp4 : ptr.val % 4096 = 0 := by
    rcases hp with ⟨h, -⟩ | h
    · exact J2.1.vs.al_mod h
    · exact Nat.mod_eq_zero_of_dvd (J2.1.ext.tal ptr h)
  obtain ⟨t', -, -, hrun0, -, VR, ER⟩ := zero_relA J2.1.vs J2.1.ext hK hT hp
  refine ⟨t', hrun0, J2.of_zeroA hfa hTO hEO (by rcases hp with ⟨h, -⟩ | h; exact Or.inl h; exact Or.inr h) hp4 VR ER,
    osKeep_ofA hO fun w hw hin => ?_, L.ksb_zr _ _ _, L.cpu_zr _ _ _⟩
  rw [zr_wrsA hp4 s2 hw, mem_wrsA hp4 hw _ (fun j h => List.mem_range.1 h), if_neg]
  rintro ⟨j, hj, e⟩
  have hj' := List.mem_range.1 hj
  exact hpOS ptr (ujA j) (by rw [ujA_val hj']; exact hj')
    (by rcases hp with ⟨h, -⟩ | h; exact Or.inr (Or.inr h); exact Or.inl (Or.inl h)) (e ▸ hin)

/-- **A final page-table cap has no other `PageTable` cap of its table** (`cdt::is_final_capability`, from the
finality records at the syscall site, `JSyscallA.finPtOtherA`): the premise of the unmap's unique-holder escape. -/
def FinPtNoOtherA {S : Type} (st : machine.Store S) [LawfulStore st] (Z : XSetsA) (OS : Set U64) (s : S) : Prop :=
  ∀ sl : Fl4SpecA64.CslotPtr, AbsSlotA Z.th sl → ∀ ptr asid va : U64,
    capA st s (cslotAddrA sl) = .PageTable ptr true asid va →
    cdt.is_final_capability st s (cslotAddrA sl) = ok true →
    ∀ y ∈ OS, y ≠ cslotAddrA sl → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0

set_option maxHeartbeats 4000000 in
/-- **The `ARMPageTableUnmap` top on an FL4 root** (module docstring; x86 `P3/EptTableUnmapDec`): the restart, the Ext
unmap (`P3/ExtVsPerfA`'s `perform_tabUnmapXA`), the zeroing of the table (`zero_relA`, `JAtZAX.of_zeroA`) and the
cap write of the unmapped table cap, with `JAtZAX` and the tree after. -/
theorem pt_unmap_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s) (hpOS : VsPgOffOSA Z OS)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64) (h16 : asid.val < 65536) (hp : (ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr) ∨ ptr ∈ Z.T2)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true) (hno : FinPtNoOtherA st Z OS s)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hEnc : CapRt.EncWf (.PageTable ptr false 0#u64 0#u64))
    (hca : CapRelA (.PageTable ptr false 0#u64 0#u64) (.archObjectCap (Fl4SpecA64.updateMapData
      (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) none)))
    (hua : UA (.PageTable ptr false 0#u64 0#u64) (.PageTable ptr true asid va))
    (hok : CapObjOkA Z (.PageTable ptr false 0#u64 0#u64)) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      ∀ k : Fl4SpecA64.ExtRootKind,
        Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some k → k ≠ .stage1 →
        TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (fa : Result A),
          vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
              (.PageTable ptr true asid va) buf ex =
            (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k
            (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte)
            (stUpdA σ σ.curThread x .restart)).1 ∧
          fa ⦃ a' => (ptr ∉ Z.S1 ∧ ptr ∉ Z.T2) → JAtZAX (L := L) AR Z s3 a' σ3 m ⦄ ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3) := by
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot E.j.1.place)
  obtain ⟨⟨Rp, Nt, extra, sp, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ := RS
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P Y hrun hcur hvs hvc
  refine ⟨x, hkx, hset, fun k hk hk1 hTr hnul => ?_⟩
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst E1 hOK hks hcpu
  have hN := bxi_nodes E1.sys.ent.bxi
  have hO := E1.sys.ent.os
  obtain ⟨σu, fk, hfk, hperf, hU⟩ := perform_tabUnmapXA (ar := ar) (a := a) E1.j.1.vs E1.j.1.ext
    (by rw [hks]; exact hK) (by rw [hks]; exact hT) E1.j.2.2.1.obj hIpa h16 va ptr k hk hk1 cte
  obtain ⟨s2, fa, hfl, hu, J2, hk2, hks2, hcpu2⟩ := unmap_postJA hfk E1.j (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl)
    (fun q hq => (hTO q hq).of_ksA hks hcpu) (hEO.of_ksA hks hcpu) hO hpOS hU
  have hks2' : L.ksb s2 = L.ksb s := hks2.trans hks
  have hcpu2' : L.cpu s2 = L.cpu s := hcpu2.trans hcpu
  have hN2 : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2 c o) :=
    fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact hN c hc o h1 h2
  obtain ⟨t', hrun0, J4, hk3, -, -⟩ := zero_postA J2 (FootA.aligned J2.1 hN2 E1.scAl E1.ap.vcAl)
    (fun q hq => (hTO q hq).of_ksA hks2' hcpu2') (hEO.of_ksA hks2' hcpu2') (by rw [hks2']; exact hK)
    (by rw [hks2']; exact hT) hO hpOS hp
  have hks4 : L.ksb (L.zr s2 ptr 4096#u64) = L.ksb s1 := (L.ksb_zr _ _ _).trans hks2
  have hcpu4 : L.cpu (L.zr s2 ptr 4096#u64) = L.cpu s1 := (L.cpu_zr _ _ _).trans hcpu2
  have hk14 := (hOK.trans' hk2).trans' hk3
  obtain ⟨s5, σ5, hsc, hσ5, -, -, J5, T5, -⟩ := J4.of_setcapCondA (P := ptr ∉ Z.S1 ∧ ptr ∉ Z.T2) hO hsub
    (footNOff_ksA hks4 hcpu4 (footN_offA E1)) (footNAl_ksA hks4 hcpu4 (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca (hTr.keepO hk14) (fun y hy hn => by rw [hk14.capA hy]; exact hnul y hy hn)
    (fun h => by cases h) (by rw [hk14.capA hos, hcap]; exact fun h => by cases h)
    (by rw [hk14.capA hos, hcap]; exact hua) hok
    (fun hn p' a' v' mp e => by cases e; exact Or.inr ⟨hn.1, hn.2⟩)
    (hpt := Or.inr ⟨fun r ⟨mp, a0, v0, e⟩ => by
        cases e; rw [capAtA_eq, hk14.capA hos, hcap]; exact ⟨true, asid, va, rfl⟩,
      fun r ⟨a0, v0, e⟩ y hy hne ⟨mp, a1, v1, e'⟩ => by
        cases e; rw [capAtA_eq, hk14.capA (hsub y hy)] at e'
        exact hno cte hab ptr asid va hcap hf y (hsub y hy) hne mp a1 v1 e'⟩)
  refine (fun hP => ⟨s5, σ5, fa, ?_, hP, WP.spec_mono (hfl.arA K J4.1.ar) fun _ h hn => (J5 hn).of_arA h, T5,
    fun C => C.of_setcapA hO hsub hTr hk14 hos hEnc hsc (fun _ _ _ h => by cases h)
      (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.ptA _ _ _ _)
      ((TyKeepA.stUpdA hkx _).trans (perfExtPtUnmap_tyA _ _ _ _ _ hP))⟩) ?_
  all_goals first
    | (rw [pt_unmap_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, hst, bind_ok]
       exact then_setcapA (then_zeroA hu ptr) hsc)
    | (rw [hperf, nd_bind_oneD hrun0]
       exact ⟨((), σ5), hσ5, rfl⟩)

end

end

end Fl4ProofsA64.P3
