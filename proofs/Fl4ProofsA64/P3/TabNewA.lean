/-
P3 (aarch64, A64-P3 S3 gen 23, ruling 21:26Z item 1): **`TabOffA` across `pt_map_jA`** — the newly mapped table
`ptr` joins the Stage-1 tables (`insert ptr Z.S1`), so the next lift needs `TabOffA` for it and for the old tables at
the post state. x86 has no counterpart (x86's tables are placed by `TopPlaced` inside its relation).

* **`tabOff_newA`**: `TabOffA Z m s ptr` for the table being mapped, from the map's decode-site facts — gen 19's
  `UnmPtA` (its words in no `OS` slot and in no TCB, not a window's level-1 table, the spec object a page table),
  ruling (c)'s `ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y`, `JEntA` (the slots of `th` are `OS` slots: `RsSiteA.sub`; the
  pools' / windows' alignment and spec objects: `VsRelA`; the Stage-2 pages: `ExtFootE.pgE`; every related spec
  object's kind: `StateRelA`, `SchedRelA`, the extension records) — and the **residual placement `NewTabA`**: `ptr` is
  no `other` object of `th` (`th`'s `other` objects have no spec object, so their names cannot be told apart from
  `specPtr ptr` by the spec), and its words are no per-core node word, IRQ-state / global / ASID-table word (the
  kernel-state block), SC word or VCPU word (`FootNA` at `ksZA Z`, the sets emptied but `C`, `V`, `Cs`). Gen 21's
  finding stands: A64 P1's `HeapKsOff` allows `other` objects (where the tables live, `PtHA`) inside the
  kernel-state block's static regions, so these words are not derivable from `JEntA`; `NewTabA` is decode-site, of
  `TabOffA`'s kind (discharged with `TabOffA` by S1A's placement, as `UnmPtA` by S1A's B3).
* **`pt_map_jTA`** (the chaining form of `pt_map_jA`): with `TabOffA` for every table of `insert ptr Z.S1` at the
  entry (`hTO`), the outcome (`PtMapJTPostA`) is `pt_map_jA`'s plus `TabOffA` for every table of `insert ptr Z.S1`
  at the post state and the new ghosts — the shape of `hTO` for the next lift. From `MapJA`'s `ksb` / `cpu`
  (gen 23) by `TabOffA.liftA`.

* (gen 24, ruling 21:50Z item 3) **`page_map_jTA`** (the chaining form of `page_map_jA`): the page map keeps the
  ghosts, so the outcome (`PgMapJTA`) is `page_map_jA`'s plus `TabOffA` for every table of `Z.S1` at the post state
  (`PgMapRelGA.liftTA`: `MapJA`'s `ksb` / `cpu` and `TabOffA.of_ksA`).

**Changed statements (gen 30, forced by ruling 01:13Z item 1):** `PtMapJTPostA` / `PgMapJTA` add `CarryA Z (L.mem s)
σ → CarryA Z' (L.mem s') σ'` (`carry_ptMapA` / `carry_pgMapA`, `P3/VsMapJA`); `PtMapPostGA.liftTA` /
`PgMapRelGA.liftTA` take `hsub` and the invoked cap `hcap`. `pt_map_jTA` / `page_map_jTA` otherwise unchanged.

No named premise. Decode-site hypotheses: `TabOffA` (gen 21), `NewTabA` (new, the residual above).
-/
import Fl4ProofsA64.P3.VsMapJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## The new table off the footprint -/

/-- The ghosts with every object set emptied but the SCs, the VCPUs and the cores: `FootNA` there is the per-core node
words, the IRQ-state / global / ASID-table words, and the SC / VCPU words. -/
def ksZA (Z : XSetsA) : XSetsA := { Z with T := ∅, Pp := ∅, S1 := ∅, Y := ∅, X := ∅, T2 := ∅ }

/-- **The residual placement of a new table** (decode-site, module docstring). -/
structure NewTabA (Z : XSetsA) (s : S) (p : U64) : Prop where
  oth : ∀ z, Z.th p ≠ some (.other z)
  ks : ∀ i : U64, i.val < 512 → ¬ FootNA (L := L) (ksZA Z) s (peAF p i)

/-- A word inside a TCB's 4 KiB is inside it. -/
theorem tcbW_offA {t K w : U64} (tq : TcbAddr t) (hK : K.val < 4096) (hw : w = wa t K)
    (hr : w.val < t.val ∨ t.val + 4096 ≤ w.val) : False := by
  subst hw; have := field_val tq hK; omega

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 1000000 in
/-- **`TabOffA` for the table being mapped** (module docstring). -/
theorem tabOff_newA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {ptr : U64} (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y) (N : NewTabA (L := L) Z s ptr) :
    TabOffA (L := L) Z m s ptr := by
  obtain ⟨t0, hk0, -, -⟩ := UP.spec
  have J := E.j
  have hpa : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd UP.al
  obtain ⟨⟨Q, R, q⟩, -⟩ := E.sys.ent.bxi
  have tT : ∀ t, t ∈ Z.T → t ∈ H.tcbs := fun t ht => by rw [E.tcbs]; exact ht
  refine ⟨fun i hi h => ?_, fun n hn e => ?_⟩
  · generalize hb : peAF ptr i = b at h
    cases h with
    | slot y w hy hw =>
      have hyO := RS.sub y (slotW_isSlot J.1.place hy)
      obtain ⟨v8, v16, v24⟩ := vals E.sys.ent.os hyO
      refine UP.os i hi ⟨y, hyO, ?_⟩
      rw [hb]
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    | nslot w h =>
      cases h with
      | node c w hc hw => exact N.ks i hi (by rw [hb]; exact .node c _ hc hw)
      | cur w hw => exact N.ks i hi (by rw [hb]; exact .cur _ hw)
      | tcb t w ht hw =>
        have hr := UP.tcb i hi t (tT t ht)
        rw [hb] at hr
        have tq := q.tcbs t (tT t ht)
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact tcbW_offA tq (K := 3328#u64) (by simp) (stA_eq t) hr
        · exact tcbW_offA tq (K := 3464#u64) (by simp) rfl hr
        · exact tcbW_offA tq (K := 3520#u64) (by simp) rfl hr
        · exact tcbW_offA tq (K := 3664#u64) (by simp) rfl hr
        · exact tcbW_offA tq (K := 3672#u64) (by simp) rfl hr
      | sc c hc => exact N.ks i hi (by rw [hb]; exact .sc c hc)
      | vcpu v w hv hw => exact N.ks i hi (by rw [hb]; exact .vcpu v _ hv hw)
      | irq j hj => exact N.ks i hi (by rw [hb]; exact .irq j hj)
      | cur2 w hw => exact N.ks i hi (by rw [hb]; exact .cur2 _ hw)
      | glob w hw => exact N.ks i hi (by rw [hb]; exact .glob _ hw)
      | tcb2 t w ht hw =>
        have hr := UP.tcb i hi t (tT t ht)
        rw [hb] at hr
        have tq := q.tcbs t (tT t ht)
        rcases hw with rfl | rfl
        · exact tcbW_offA tq (K := 3448#u64) (by simp) rfl hr
        · exact tcbW_offA tq (K := 3432#u64) (by simp) rfl hr
      | sc2 c hc => exact N.ks i hi (by rw [hb]; exact .sc2 c hc)
      | vs w hw =>
        cases hw with
        | asid j hj => exact N.ks i hi (by rw [hb]; exact .vs _ (.asid j hj))
        | pool p lo hp hlo =>
          obtain ⟨e1, -⟩ := peAF_injA hpa (Nat.mod_eq_zero_of_dvd (J.1.vs.pal p hp)) hi hlo hb
          subst e1
          obtain ⟨f, hf, -⟩ := J.1.vs.pool _ hp
          rw [hk0] at hf; cases hf
        | pt p j hp hj => exact absurd hp (Set.notMem_empty _)
        | high y j hy hj =>
          obtain ⟨e1, -⟩ := peAF_injA hpa (waWin_modA (J.1.vs.yal y hy)) hi hj hb
          exact UP.ytb y hy e1.symm
      | ext w hw =>
        obtain ⟨q', j, hj, rfl, hq', hc⟩ := ExtFootE.pgE J.1.ext J.1.vs.yal hw
        obtain ⟨e1, -⟩ := peAF_injA hpa (Nat.mod_eq_zero_of_dvd hq') hi hj hb
        subst e1
        rcases hc with hc | hc
        · exact hS2 hc
        · exact hY hc
  · subst e
    rcases hn with ⟨q', hq', e⟩ | ⟨t, ht, e⟩ | ⟨c, hc, e⟩ | ⟨v, hv, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨q', hq', e⟩ |
      ⟨q', hq', e⟩ | ⟨q', hq', e⟩
    · have e' := specPtr_inj e
      subst e'
      cases hth : Z.th q' with
      | none => exact hq' hth
      | some k =>
        cases k with
        | cnode r =>
          obtain ⟨cs, hx, -⟩ := J.1.st.cnode q' r hth
          rw [hk0] at hx; cases hx
        | tcb =>
          obtain ⟨x, hx, -⟩ := J.1.st.tcb q' hth
          rw [hk0] at hx; cases hx
        | other z => exact N.oth z hth
    · obtain ⟨x, hx, -⟩ := J.1.sch.tcb t ht
      rw [e, hk0] at hx; cases hx
    · obtain ⟨y, n, hx, -⟩ := J.1.sch.sc c hc
      rw [e, hk0] at hx; cases hx
    · obtain ⟨x, hx, -⟩ := J.2.1.obj v hv
      rw [e, hk0] at hx; cases hx
    · obtain ⟨es, hx⟩ := J.2.2.1.obj r hr
      rw [e, hk0] at hx; cases hx
    · obtain ⟨l1, hx⟩ := J.2.2.2.obj r hr
      rw [e, hk0] at hx; cases hx
    · obtain ⟨f, hx, -⟩ := J.1.vs.pool q' hq'
      rw [e, hk0] at hx; cases hx
    · exact absurd hq' (Set.notMem_empty _)
    · have e' := specPtr_inj e
      subst e'
      exact hS2 (Or.inl hq')

/-! ## The chaining form of `pt_map_jA` -/

/-- **`PtMapJPostA` with `TabOffA` at the post state** (module docstring). -/
def PtMapJTPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState) (ptr : U64)
    (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => a' = a ∧ ∃ iv, D = ({(.ok (.invokePageTable iv), σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' n,
        ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv σ1).1 ∧
        JAtZAX (L := L) AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } s' a σ' m ∧
        TreeA st OS Z.G.chains Z.G.par s' ∧
        (∀ q ∈ insert ptr Z.S1,
          TabOffA (L := L) { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } m s' q) ∧
        (CarryA Z (L.mem s) σ → CarryA { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } (L.mem s') σ')

theorem PtMapPostGA.liftTA {OS : Set U64} {sl ptr : U64}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hTO : ∀ q ∈ insert ptr Z.S1, TabOffA (L := L) Z m s q) (hc : ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {mp : Bool} {asid0 va0 : U64}
    (hcap : capAtA (L.mem s) sl = .PageTable ptr mp asid0 va0) :
    ∀ {res}, PtMapPostGA (L := L) AR Z OS sl m ptr σ D s a res → PtMapJTPostA (L := L) AR Z OS m ptr σ D s a res
  | (.Err _, _, _), h => h
  | (.Ok (), _, _), ⟨h1, iv, h2, σ1, h3, σ', n, h4, _, hn, _, _, h6⟩ => by
    obtain ⟨J, T, hk, hc', F⟩ := h6 hT hnul (fun q hq => hTO q (Set.mem_insert_of_mem _ hq)) hc
    exact ⟨h1, iv, h2, σ1, h3, σ', n, h4, J, T, fun q hq => (hTO q hq).liftA hk hc' _ _,
      carry_ptMapA hsub hT hcap h3 h4 hn F⟩

/-- **Stage-1 `ARMPageTableMap` with `JAtZAX` and `TabOffA` after it** (module docstring): `pt_map_jA` with `TabOffA`
for every table of `insert ptr Z.S1` at the entry (for `ptr`: `tabOff_newA`), and so at the post state. -/
theorem pt_map_jTA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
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
    (hTO : ∀ q ∈ insert ptr Z.S1, TabOffA (L := L) Z m s q) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr mp asid0 va0) buf extra ⦃ res => PtMapJTPostA (L := L) AR Z OS m ptr σ
        ((Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
          (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid0 va0)) exs).run σ) s a res ⦄ :=
  WP.spec_mono (pt_map_refinesGA ar E RS cte hab hos hcap hPC UP slbl hl length buf args hlen
    hargs x0 hx0 exs hex hS1 hHi) fun _ h => PtMapPostGA.liftTA hT hnul hTO ⟨hS2, hY⟩ RS.sub hcap h

/-- **`hTO` of `pt_map_jTA` from `pt_map_jA`'s and the new table's facts** (`tabOff_newA`). -/
theorem tabOff_insNewA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {ptr : U64} (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y) (N : NewTabA (L := L) Z s ptr)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) : ∀ q ∈ insert ptr Z.S1, TabOffA (L := L) Z m s q := by
  intro q hq
  rcases Set.mem_insert_iff.1 hq with rfl | h
  · exact tabOff_newA E RS UP hS2 hY N
  · exact hTO q h


/-! ## The chaining form of `page_map_jA` (gen 24) -/

/-- (gen 24) **`PgMapJA` with `TabOffA` at the post state** (module docstring): the page map keeps the ghosts, so
every Stage-1 table stays off the footprint at the post state. -/
def PgMapJTA (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64)
    (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) (r : Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  (∃ e e', r = ok (.Err e, s, a) ∧ D = ({(.error e', σ)}, False) ∧ VsErrRelA e e') ∨
  ∃ s' iv, D = ({(.ok (.invokePage iv), σ)}, False) ∧ ∃ σ1,
    Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ',
      (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) iv σ1).1 ∧
      r ⦃ x => ∃ a', x = ((.Ok () : core.result.Result Unit error.Exc), s', a') ∧
        JAtZAX (L := L) AR Z s' a' σ' m ∧ TreeA st OS Z.G.chains Z.G.par s' ∧
        (∀ q ∈ Z.S1, TabOffA (L := L) Z m s' q) ∧ (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ') ⦄

theorem PgMapRelGA.liftTA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {OS : Set U64}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {r : Result (core.result.Result Unit error.Exc × S × A)} (ha : AR a Z.hw)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl fp rt asid0 va0 : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hcap : capAtA (L.mem s) sl = .Frame fp sz rt dev mp false asid0 va0)
    (h : PgMapRelGA (L := L) ar AR Z OS sl m σ D s a r) : PgMapJTA (L := L) ar AR Z OS m σ D s a r :=
  h.imp_right fun ⟨s', hF, iv, h2, σ1, h3, σ', h4, _, _, _, h6⟩ => ⟨s', iv, h2, σ1, h3, σ', h4,
    WP.spec_mono (hF.arA K ha) fun _ ⟨a', hx, ha'⟩ => by
      obtain ⟨J, T, hk, hc, F⟩ := h6 a' ha' hT hnul hTO trivial
      exact ⟨a', hx, J, T, fun q hq => (hTO q hq).of_ksA hk hc, carry_pgMapA hsub hT hcap h3 h4 F⟩⟩

/-- (gen 24) **Stage-1 `ARMPageMap` with `JAtZAX` and `TabOffA` after it** (module docstring): `page_map_jA`'s
hypotheses, and `TabOffA` for every Stage-1 table at the post state (`MapJA`'s `ksb` / `cpu`, `TabOffA.of_ksA`). -/
theorem page_map_jTA (ar : machine.Arch A) (K : ArchKeepsA ar AR)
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
    PgMapJTA (L := L) ar AR Z OS m σ ((Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ) s a
      (vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
        (.Frame fp sz rt dev mp false asid0 va0) call buf extra) :=
  (page_map_refinesGA ar E RS cte hab hos hcap FP slbl hl length buf args hlen hargs call x0
    hx0 exs hex hS1 hHi).liftTA K E.j.1.ar hT hnul hTO RS.sub hcap

end

end

end Fl4ProofsA64.P3
