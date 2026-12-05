/-
P3 (aarch64, A64-P3 S3 gen 21, ruling on gen 20's items (a)–(d)): **the `JAtZAX` frame of the Stage-1 maps** — the
pieces the `JAtZAX` lifts of `ARMPageTableMap` (`P3/VsMapA`, `pt_map_refinesA`) and `ARMPageMap` (`P3/VsMapPageA`,
`page_map_refinesA`) are built from. The x86 counterparts are `XTopJointVsMap`'s `JAtZ.vsStepJ` and `VsArch`'s
`ArchRefines`.

* **`ArchKeepsA ar AR`** **[P]** (ruling (d); x86 `ArchRefines`' flush half): FL4's AArch64 backend's
  `invalidate_page`, `invalidate_asid` and `cache_op` (S3 gen 26, ruling Q4: and the Ext unmaps' flushes
  `invalidate_stage2_page`, `invalidate_stage2_vmid`, `invalidate_high_page`, `invalidate_high_vspace`) never fail
  and keep the arch relation `AR` at the same hardware root (they flush TLBs and caches only; the root is changed
  only by `set_vspace`). A trusted-backend obligation, a
  property of `(ar, AR)` alone: it reads no kernel state, so the boot witnesses `w0` / `w1` need nothing for it beyond
  the boot arch relation `hAR` they already take. **`FlA.arA`**: under it, a page map's flush chain (`FlA`,
  `P3/VsMapPageA`) ends in an arch state related at the same root.
* **`TabOffA Z m s p`** (decode-site hypothesis, ruling (b)): the 512 words of the table `p` are no word of the relation's
  footprint outside the Stage-1 tables (`FootA` at `{Z with S1 := ∅}`: slots, nodes, TCB / SC / VCPU fields, IRQ and
  global words, ASID table, pools, windows, Stage-2 pages), and the spec name `specPtr p` is no related object's
  name outside the Stage-1 tables (`RelPA` at the same ghosts). Not derivable from `JEntA` today: A64 P1's
  `HeapKsOff` allows the `other` objects holding the tables (`PtHA`) inside the kernel-state block's static region
  that holds the IRQ-state and node words, and `th`'s `other` objects have no spec object. **At `w0`** it is vacuous
  for every Stage-1 table (`tabOff_w0A`: `bootZA`'s `S1` is empty).
* **`ExtVsRelA.of_tabWriteA`**: the Stage-2 / window relation across a write of one word of a table `p` outside the
  Stage-2 pages, with the spec changing only `specPtr p`, at new Stage-1 tables `S1'` whose new members are neither
  Stage-2 pages nor windows (ruling (c): taken here, `UnmPtA` unchanged).
* **`JAtZAX.of_tabWriteA`**: `JAtZAX` across such a write at the new ghosts `{Z with S1 := S1', Lv := Lv'}`, given
  `VsRelA` and `ExtVsRelA` there: every other component is carried by `SameA` / `SpecSameA` at `{Z with S1 := ∅}`.

(Gen 22: `TabOffA`, `ExtVsRelA.of_tabWriteA` and `JAtZAX.of_tabWriteA` moved to `P3/VsTabJA`, unchanged, so the map
proofs can use them.)

**The lifts** (gen 22, ruling 20:56Z item 2; x86 `JAtZ.vsStepJ` on `pt_map_rel` / `frame_map_rel`):
* **`pt_map_jA`**: `pt_map_refinesGA` read under the call-site tree at `OS` and the null non-relation slots (`hT` /
  `hnul`, as `decode_copy_relA`), `TabOffA` for every Stage-1 table, and ruling (c)'s `ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉
  Z.Y`: the outcome (`PtMapJPostA`) is the spec's error with nothing changed, or the restart and
  `perform_page_table_invocation` ending in `JAtZAX` at `{Z with S1 := insert ptr Z.S1, Lv := …}` with the tree.
* **`page_map_jA`**: `page_map_refinesGA` under `ArchKeepsA` and the same call-site facts: the outcome (`PgMapJA`)
  is the spec's error, or the restart and `perform_page_invocation` with FL4's flush chain ending in `(Ok, s', a')`,
  `AR a' Z.hw` (`FlA.arA`) and `JAtZAX` at the same ghosts with the tree.

**Gen 30** (ruling 01:13Z item 1): `MapJA` (`P3/VsTabJA`) carries the slot frame `SlotFrA` of the invoked slot, so
the lifts project the carried invariants: **`carry_ptMapA`** / **`carry_pgMapA`** (`CarryA.of_slotFrA`: the other
slots' caps kept, the new cap `CapFinEqA` to the old one, a mapped table cap naming `ptr` at the new level `n ≥ 1`;
the spec side `restart_tyA` and `perfPt_tyA` / `perfPg_tyA`). **Changed statements (forced):** `PtMapJPostA` and
`PgMapJA` add `CarryA Z (L.mem s) σ → CarryA Z' (L.mem s') σ'`; `PtMapPostGA.liftA` / `PgMapRelGA.liftA` take `hsub`
and the invoked cap `hcap`; the statements of `pt_map_jA` / `page_map_jA` are otherwise unchanged.

Named premise: `ArchKeepsA` **[P]**. Decode-site hypothesis: `TabOffA`.
-/
import Fl4ProofsA64.P3.VsMapPageA
import Fl4ProofsA64.P3.JBootA
import Fl4ProofsA64.P3.CarryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The arch backend -/

/-- **[P] The AArch64 arch backend agrees with the platform and its flushes keep the arch relation**. -/
structure ArchKeepsA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  invPage : ∀ a h (asid va : U64), AR a h → ar.invalidate_page a asid va ⦃ a' => AR a' h ⦄
  invAsid : ∀ a h (asid : U64), AR a h → ar.invalidate_asid a asid ⦃ a' => AR a' h ⦄
  cacheOp : ∀ a h (op root asid va n pa : U64), AR a h → ar.cache_op a op root asid va n pa ⦃ a' => AR a' h ⦄
  /-- (S3 gen 26, ruling Q4) The Ext unmaps' flushes (`P3/ExtVsTopA`'s `FlushE`): Stage-2 TLB maintenance by IPA
  and by VMID, the high window's by address and whole. -/
  invS2Page : ∀ a h (asid va : U64), AR a h → ar.invalidate_stage2_page a asid va ⦃ a' => AR a' h ⦄
  invS2Vmid : ∀ a h (asid : U64), AR a h → ar.invalidate_stage2_vmid a asid ⦃ a' => AR a' h ⦄
  invHiPage : ∀ a h (va : U64), AR a h → ar.invalidate_high_page a va ⦃ a' => AR a' h ⦄
  invHiVs : ∀ a h (y : U64), AR a h → ar.invalidate_high_vspace a y ⦃ a' => AR a' h ⦄
  /-- **[P]** `hw_access_flag` agrees with the spec's platform value from
  `ID_AA64MMFR1_EL1.HAFDBS` (fl4-arch-aarch64/cpu.rs and arch.rs). -/
  hwAccessFlag : ∀ a, ar.hw_access_flag a = ok Fl4SpecA64.fl4A64Platform.hwAccessFlag

/-- **A flush chain keeps the arch relation** (module docstring). -/
theorem FlA.arA {A B : Type} {ar : machine.Arch A} {AR : A → HwRootA → Prop} (K : ArchKeepsA ar AR)
    {P : A → B} {a : A} {r : Result B} (h : FlA ar P a r) {hw : HwRootA} (ha : AR a hw) :
    r ⦃ x => ∃ a', x = P a' ∧ AR a' hw ⦄ := by
  induction h with
  | ret a => exact (WP.spec_ok _).2 ⟨a, rfl, ha⟩
  | inv a asid va k _ ih => exact WP.spec_bind (K.invPage a hw asid va ha) fun a' h' => ih a' h'
  | cache a op root asid va n pa k _ ih => exact WP.spec_bind (K.cacheOp a hw op root asid va n pa ha) fun a' h' => ih a' h'

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## The table's words at `w0` (`TabOffA`: `P3/VsTabJA`) -/

/-- At `w0` every Stage-1 table is off the footprint: there is none. -/
theorem tabOff_w0A (kb ib : U64) (nc : Nat) (m : Fl4SpecA64.McState) (s : S) :
    ∀ p ∈ (bootZA kb ib nc).S1, TabOffA (L := L) (bootZA kb ib nc) m s p := fun _ h => absurd h (Set.notMem_empty _)


/-! ## The lifts (gen 22, ruling 20:56Z item 2) -/

/-- **The page-table map's outcome with `JAtZAX`** (module docstring; x86 `pt_map_rel` lifted by `JAtZ.vsStepJ`). -/
def PtMapJPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState) (ptr : U64)
    (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => a' = a ∧ ∃ iv, D = ({(.ok (.invokePageTable iv), σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' n,
        ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv σ1).1 ∧
        JAtZAX (L := L) AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } s' a σ' m ∧
        TreeA st OS Z.G.chains Z.G.par s' ∧
        (CarryA Z (L.mem s) σ → CarryA { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } (L.mem s') σ')

/-- (gen 30) **`CarryA` across the page-table map** (module docstring). -/
theorem carry_ptMapA {Z : XSetsA} {OS : Set U64} {sl ptr asid0 va0 asid va : U64} {mp : Bool} {n : Nat} {s s' : S}
    {σ σ1 σ' : Fl4SpecA64.State Unit} {iv : Fl4SpecA64.PageTableInvocation}
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hcap : capAtA (L.mem s) sl = .PageTable ptr mp asid0 va0)
    (h3 : Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (h4 : ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv σ1).1) (hn : 1 ≤ n)
    (F : SlotFrA (L := L) OS sl (.PageTable ptr true asid va) s s') :
    CarryA Z (L.mem s) σ → CarryA { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } (L.mem s') σ' :=
  fun C => C.of_slotFrA hsub hT F rfl rfl
    (fun p ⟨hp, hl⟩ => ⟨Set.mem_insert_of_mem _ hp, by
      show 1 ≤ Function.update Z.Lv ptr n p
      by_cases e : p = ptr
      · rw [e, Function.update_self]; exact hn
      · rw [Function.update_of_ne e]; exact hl⟩)
    (fun _ h => h)
    (fun p _ _ e => by
      cases e
      exact Or.inl ⟨Set.mem_insert _ _, by show 1 ≤ Function.update Z.Lv _ n _; rw [Function.update_self]; exact hn⟩)
    (by rw [hcap]; exact CapFinEqA.pt2A _ _ _ _ _ _ _) ((restart_tyA h3).trans (perfPt_tyA iv σ1 _ h4))

theorem PtMapPostGA.liftA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {sl : U64} {m : Fl4SpecA64.McState}
    {ptr : U64} {σ : Fl4SpecA64.State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {s : S} {a : A} (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hc : ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {mp : Bool} {asid0 va0 : U64}
    (hcap : capAtA (L.mem s) sl = .PageTable ptr mp asid0 va0) :
    ∀ {res}, PtMapPostGA (L := L) AR Z OS sl m ptr σ D s a res → PtMapJPostA (L := L) AR Z OS m ptr σ D s a res
  | (.Err _, _, _), h => h
  | (.Ok (), _, _), ⟨h1, iv, h2, σ1, h3, σ', n, h4, _, hn, _, _, h6⟩ =>
    ⟨h1, iv, h2, σ1, h3, σ', n, h4, (h6 hT hnul hTO hc).1, (h6 hT hnul hTO hc).2.1,
      carry_ptMapA hsub hT hcap h3 h4 hn (h6 hT hnul hTO hc).2.2.2.2⟩

/-- **The page map's outcome with `JAtZAX`** (module docstring; x86 `frame_map_rel` lifted by `JAtZ.vsStepJ`). -/
def PgMapJA (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64)
    (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) (r : Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  (∃ e e', r = ok (.Err e, s, a) ∧ D = ({(.error e', σ)}, False) ∧ VsErrRelA e e') ∨
  ∃ s' iv, D = ({(.ok (.invokePage iv), σ)}, False) ∧ ∃ σ1,
    Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ',
      (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) iv σ1).1 ∧
      r ⦃ x => ∃ a', x = ((.Ok () : core.result.Result Unit error.Exc), s', a') ∧
        JAtZAX (L := L) AR Z s' a' σ' m ∧ TreeA st OS Z.G.chains Z.G.par s' ∧
        (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ') ⦄

/-- (gen 30) **`CarryA` across the page map** (module docstring). -/
theorem carry_pgMapA {Z : XSetsA} {OS : Set U64} {sl fp rt asid0 va0 asid va : U64} {sz : capability.FrameSize}
    {dev mp : Bool} {s s' : S} {σ σ1 σ' : Fl4SpecA64.State Unit} {iv : Fl4SpecA64.PageInvocation}
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hcap : capAtA (L.mem s) sl = .Frame fp sz rt dev mp false asid0 va0)
    (h3 : Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (h4 : (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) iv σ1).1)
    (F : SlotFrA (L := L) OS sl (frMapA (capAtA (L.mem s) sl) asid va) s s') :
    CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ' := by
  rw [hcap] at F
  exact fun C => C.of_slotFrA hsub hT F rfl rfl (fun _ h => h) (fun _ h => h) (fun _ _ _ e => by cases e)
    (by rw [hcap]; exact CapFinEqA.frame2A _ _ _ _ _ _ _ _ _ _ _) ((restart_tyA h3).trans (perfPg_tyA iv σ1 _ h4))

theorem PgMapRelGA.liftA {ar : machine.Arch A} {AR : A → HwRootA → Prop} (K : ArchKeepsA ar AR) {Z : XSetsA}
    {OS : Set U64} {sl : U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {s : S} {a : A} {r : Result (core.result.Result Unit error.Exc × S × A)} (ha : AR a Z.hw)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {fp rt asid0 va0 : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hcap : capAtA (L.mem s) sl = .Frame fp sz rt dev mp false asid0 va0)
    (h : PgMapRelGA (L := L) ar AR Z OS sl m σ D s a r) : PgMapJA (L := L) ar AR Z OS m σ D s a r :=
  h.imp_right fun ⟨s', hF, iv, h2, σ1, h3, σ', h4, _, _, _, h6⟩ => ⟨s', iv, h2, σ1, h3, σ', h4,
    WP.spec_mono (hF.arA K ha) fun _ ⟨a', hx, ha'⟩ =>
      ⟨a', hx, (h6 a' ha' hT hnul hTO trivial).1, (h6 a' ha' hT hnul hTO trivial).2.1,
        carry_pgMapA hsub hT hcap h3 h4 (h6 a' ha' hT hnul hTO trivial).2.2.2.2⟩⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **Stage-1 `ARMPageTableMap` with `JAtZAX` after it** (module docstring): `pt_map_refinesGA` under the call-site
tree, null non-relation slots, `TabOffA` and ruling (c)'s `ptr ∉ S2PgE ∧ ptr ∉ Y`, at `insert ptr S1`. -/
theorem pt_map_jA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {ptr asid0 va0 : U64} {mp : Bool} (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr mp asid0 va0)
    (hPC : PtCapInA Z (L.mem s))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageTableMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr mp asid0 va0) buf extra ⦃ res => PtMapJPostA (L := L) AR Z OS m ptr σ
        ((Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
          (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid0 va0)) exs).run σ) s a res ⦄ :=
  WP.spec_mono (pt_map_refinesGA ar E RS cte hab hos hcap hPC UP slbl hl length buf args hlen
    hargs x0 hx0 exs hex hS1 hHi) fun _ h => PtMapPostGA.liftA hT hnul hTO ⟨hS2, hY⟩ RS.sub hcap h

/-- **Stage-1 `ARMPageMap` with `JAtZAX` after it** (module docstring): `page_map_refinesGA` under `ArchKeepsA`
**[P]**, the call-site tree, null non-relation slots and `TabOffA`, at the same ghosts; the arch state after the
flushes is related at `Z.hw` (`FlA.arA`). -/
theorem page_map_jA (ar : machine.Arch A) (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {fp asid0 va0 rt : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0)
    (FP : FrPlA sz fp mp asid0)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) (call : Bool)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) :
    PgMapJA (L := L) ar AR Z OS m σ ((Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ) s a
      (vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
        (.Frame fp sz rt dev mp false asid0 va0) call buf extra) :=
  (page_map_refinesGA ar E RS cte hab hos hcap FP slbl hl length buf args hlen hargs call x0
    hx0 exs hex hS1 hHi).liftA K E.j.1.ar hT hnul hTO RS.sub hcap

end

end

end Fl4ProofsA64.P3
