/-
P3 (AArch64, Stage 4, line vsx-B, CP B2): **`JStage3A` across a successful `ARMPageTableMap` into a Stage-2 root**
(`JStage3A.ptMapS2A`, at `ept::map_table`). The twin of `P3/Stage3ArmPtMapHiA`: FL4 restarts the thread, rewrites the
invoked cap as mapped (the address is written through `unpack48A`, `set_cap_pt_unpack48A`) and writes one table
descriptor, here into a Stage-2 table (`Z.T2`) or one of a root's two pages. The new table joins **`Z.T2`** with
`Z.Sh2 ptr := lu.shift - 9`; the Stage-1 ghosts are kept.

* `FootA.growT2A`, `RelPA.growT2A`, `TabOffA.growT2A`, `ExtTabOffA.growT2A`, `SchedPageA.backPtMapS2A`,
  `JointObjectA.shrinkT2insA`, `J7A.growPtMapS2A`: the T2 ghost-growth transfers (the Stage-1 twins are in
  `P3/Stage3ArmPtMapA`).
* `vspaceForAsid_of_activeS2A`, `activeEptRootA_of_vspaceForAsid`: an active Stage-2 root is an active ASID entry of tag
  1 (to show no unmapped `Ept` cap names it: the J9 clause of a valid root write).

Named premise [P] `hIpa47 : s2IpaLimit.toNat < 2 ^ 47` (platform bound, satisfiable: the 40-bit IPA of the default
platform): the new table's cap address `base ≤ ipa` is then no mapped Stage-1 page-table cap in `[2^47, 2^48)`
(`NoHiPtV`). New module.
-/
import Fl4ProofsA64.P3.Stage3ArmPtMapHiA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A footprint word after listing a table among the Stage-2 tables is an old one or a word of that table. -/
theorem FootA.growT2A {Z0 : XSetsA} {ptr : U64} {Sh2' : U64 → Nat} {s : S} {w : U64}
    (h : FootA (L := L) { Z0 with T2 := insert ptr Z0.T2, Sh2 := Sh2' } s w) :
    FootA (L := L) Z0 s w ∨ ∃ j : U64, j.val < 512 ∧ w = peAF ptr j := by
  cases h with
  | slot y w hy hw => exact Or.inl (.slot y w hy hw)
  | nslot w h =>
    cases h with
    | node c w hc hw => exact Or.inl (.nslot w (.node c w hc hw))
    | cur w hw => exact Or.inl (.nslot w (.cur w hw))
    | tcb t w ht hw => exact Or.inl (.nslot w (.tcb t w ht hw))
    | sc c hc => exact Or.inl (.nslot _ (.sc c hc))
    | vcpu v w hv hw => exact Or.inl (.nslot w (.vcpu v w hv hw))
    | irq i hi => exact Or.inl (.nslot _ (.irq i hi))
    | cur2 w hw => exact Or.inl (.nslot w (.cur2 w hw))
    | glob w hw => exact Or.inl (.nslot w (.glob w hw))
    | tcb2 t w ht hw => exact Or.inl (.nslot w (.tcb2 t w ht hw))
    | sc2 c hc => exact Or.inl (.nslot _ (.sc2 c hc))
    | vs w hw => exact Or.inl (.nslot w (.vs w hw))
    | ext w hw =>
      cases hw with
      | s2lo r i hr hi => exact Or.inl (.nslot _ (.ext _ (.s2lo r i hr hi)))
      | s2hi r i hr hi => exact Or.inl (.nslot _ (.ext _ (.s2hi r i hr hi)))
      | s2pt t i ht hi =>
        rcases Set.mem_insert_iff.1 ht with rfl | ht
        · exact Or.inr ⟨i, hi, rfl⟩
        · exact Or.inl (.nslot _ (.ext _ (.s2pt t i ht hi)))
      | wl0 y hy => exact Or.inl (.nslot _ (.ext _ (.wl0 y hy)))
      | wlo y i hy hi => exact Or.inl (.nslot _ (.ext _ (.wlo y i hy hi)))

/-- An object related after listing a table among the Stage-2 tables is an old one or that table. -/
theorem RelPA.growT2A {Z0 : XSetsA} {ptr : U64} {Sh2' : U64 → Nat} {m : Fl4SpecA64.McState} {q : U64}
    (h : RelPA { Z0 with T2 := insert ptr Z0.T2, Sh2 := Sh2' } m q) : RelPA Z0 m q ∨ q = specPtr ptr := by
  unfold RelPA at h ⊢
  rcases h with h | h | h | h | h | h | h | h | ⟨t, ht, e⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · rcases Set.mem_insert_iff.1 ht with rfl | ht
    · exact Or.inr e.symm
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, e⟩))))))))

/-- **`TabOffA` of a table other than the new one** after listing a table among the Stage-2 tables. -/
theorem TabOffA.growT2A {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {q ptr : U64} {Sh2' : U64 → Nat}
    (T : TabOffA (L := L) Z m s q) (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hq : q.val % 4096 = 0) (hp : ptr.val % 4096 = 0) (hne : q ≠ ptr) :
    TabOffA (L := L) { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' } m s' q := by
  refine ⟨fun i hi h => ?_, fun q' hq' => ?_⟩
  · have h1 := FootA.of_ksA hks.symm hcpu.symm h
    rcases FootA.growT2A (Z0 := { Z with S1 := ∅ }) (ptr := ptr) (Sh2' := Sh2') h1 with h2 | ⟨j, hj, e⟩
    · exact T.mem i hi h2
    · exact hne (peAF_injA hq hp hi hj e).1
  · unfold RelPA at hq'
    rcases hq' with h | h | h | h | h | h | h | h | ⟨t, ht, e⟩
    · exact T.obj q' (Or.inl h)
    · exact T.obj q' (Or.inr (Or.inl h))
    · exact T.obj q' (Or.inr (Or.inr (Or.inl h)))
    · exact T.obj q' (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact T.obj q' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact T.obj q' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact T.obj q' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact T.obj q' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · rcases Set.mem_insert_iff.1 ht with rfl | ht
      · rw [← e]; exact fun h => hne (specPtr_inj h).symm
      · exact T.obj q' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, e⟩))))))))

/-- **`ExtTabOffA`** after listing a table among the Stage-2 tables, given the table's own `TabOffA`-style facts. -/
theorem ExtTabOffA.growT2A {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {ptr : U64} {Sh2' : U64 → Nat}
    (T : ExtTabOffA (L := L) Z m s) (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnf : ∀ i : U64, i.val < 512 → ¬ FootA (L := L) (extZA Z) s (peAF ptr i))
    (hno : ¬ RelPA (extZA Z) m (specPtr ptr)) :
    ExtTabOffA (L := L) { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' } m s' := by
  have tr : ∀ w, FootA (L := L) (extZA { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' }) s' w →
      FootA (L := L) (extZA Z) s w := fun w h =>
    FootA.monoA (Z := extZA { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' }) (Z' := extZA Z) rfl rfl
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (FootA.of_ksA hks.symm hcpu.symm h)
  refine ⟨fun q hq i hi h => ?_, fun p hp h => ?_⟩
  · rcases hq with (hq | ⟨r, hr, e⟩) | hq
    · rcases Set.mem_insert_iff.1 hq with rfl | hq
      · exact hnf i hi (tr _ h)
      · exact T.mem q (Or.inl (Or.inl hq)) i hi (tr _ h)
    · exact T.mem q (Or.inl (Or.inr ⟨r, hr, e⟩)) i hi (tr _ h)
    · exact T.mem q (Or.inr hq) i hi (tr _ h)
  · rcases hp with hp | hp | hp
    · exact T.obj p (Or.inl hp) h
    · exact T.obj p (Or.inr (Or.inl hp)) h
    · rcases Set.mem_insert_iff.1 hp with rfl | hp
      · exact hno h
      · exact T.obj p (Or.inr (Or.inr hp)) h

/-- No scheduler page is added by mapping a page-table cap and listing its table among the Stage-2 tables. -/
theorem SchedPageA.backPtMapS2A {Z : XSetsA} {OS : Set U64} {s s' : S} {x ptr a0 v0 asid va q : U64}
    {Sh2' : U64 → Nat} (hx : x ∈ OS) (hold : capA st s x = .PageTable ptr false a0 v0)
    (hnew : capA st s' x = .PageTable ptr true asid va) (hkeep : ∀ u ∈ OS, u ≠ x → capA st s' u = capA st s u)
    (h : SchedPageA st { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' } OS s' q) : SchedPageA st Z OS s q := by
  have own : SchedPageA st Z OS s ptr := by
    unfold SchedPageA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inl ⟨_, _, _, hold⟩⟩))))))
  unfold SchedPageA at h
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases Set.mem_insert_iff.1 h with rfl | h
    · exact own
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · by_cases e : u = x
    · subst e
      rw [hnew] at h
      rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, -⟩ | ⟨y, a', h, -⟩
      · injection h with h1
        subst h1
        exact own
      · cases h
      · cases h
      · cases h
      · cases h
    · rw [hkeep u hu e] at h
      unfold SchedPageA
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩))))))

/-- A new Stage-2 table that is a heap `other 12` object adds no joint object. -/
theorem JointObjectA.shrinkT2insA {Z : XSetsA} {H : Heap} {ptr p : U64} {Sh2' : U64 → Nat} {bytes : Nat}
    (hH : H ptr = some (.other 12)) (h : JointObjectA { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' } H p bytes) :
    JointObjectA Z H p bytes := by
  rcases h with ⟨hb, h⟩ | h | h | h
  · rcases h with h | h | h | h | h
    · exact Or.inl ⟨hb, Or.inl h⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inl h)⟩
    · rcases Set.mem_insert_iff.1 h with rfl | h
      · exact Or.inr (Or.inr (Or.inr ⟨_, hH, by rw [hb]; rfl⟩))
      · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Listing the table of a page-table cap among the Stage-2 tables keeps J7. -/
theorem J7A.growPtMapS2A {R : Set U64 → JSlotA S} {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {x ptr asid va : U64} {Sh2' : U64 → Nat} (hx : x ∈ OS)
    (hcap : capA st s x = .PageTable ptr true asid va)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R Pt { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' } H OS s σ m)
    (h : J7A st R Z H OS s σ m) : J7A st R { Z with T2 := insert ptr Z.T2, Sh2 := Sh2' } H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, link, sa, fu, ual, vcu, r⟩ := h
  have own : ptr ∈ Pt := link ptr (by
    unfold SchedPageA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inl ⟨_, _, _, hcap⟩⟩)))))))
  refine ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, fun p hp => ?_, sa, fu, ual, vcu, hR Pt r⟩
  unfold SchedPageA at hp
  rcases hp with h | h | h | h
  · exact link p (by unfold SchedPageA; exact Or.inl h)
  · exact link p (by unfold SchedPageA; exact Or.inr (Or.inl h))
  · rcases Set.mem_insert_iff.1 h with rfl | h
    · exact own
    · exact link p (by unfold SchedPageA; exact Or.inr (Or.inr (Or.inl h)))
  · exact link p (by unfold SchedPageA; exact Or.inr (Or.inr (Or.inr h)))

/-- The spec's active Stage-2 root is `vspaceForAsid` of its ASID. -/
theorem vspaceForAsid_of_activeS2A {σ : Fl4SpecA64.State Unit} {Pp X : Set U64} {r : U64}
    (h : ActiveS2RootA Pp X σ r) : ∃ a, 0 < a ∧ Fl4SpecA64.vspaceForAsid a σ = some (specPtr r) := by
  obtain ⟨-, asid, p, f, h0, -, ht, hk, hf⟩ := h
  refine ⟨asid, h0, ?_⟩
  rw [vspaceForAsid_posA h0, specVsA_eqA ht hk, hf]
  rfl

/-- **An active Stage-2 root is an active ASID entry of tag 1** (the memory form). -/
theorem activeEptRootA_of_vspaceForAsid {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64}
    {ksb : U64} {σ : Fl4SpecA64.State Unit} (hR : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es)))) {a : Fl4SpecA64.Asid}
    {r : U64} (hr : r ∈ X) (hv : Fl4SpecA64.vspaceForAsid a σ = some (specPtr r)) :
    ∃ asid raw, ActiveAsidRootA mem ksb Pp asid raw ∧ tagA raw = 1 ∧ untagA raw = r := by
  obtain ⟨-, raw, hact, hun⟩ := activeAsidRootA_of_vspaceForAsid hR hv
  obtain ⟨pool, hP, hactP, lo, hlo, hw, hrne⟩ := hact.activePool
  have hk := hR.kind pool hP hactP lo hlo
  rw [hw] at hk
  rcases hk with rfl | ⟨-, htb, -⟩ | ⟨ht1, -⟩ | ⟨-, hy⟩
  · exact absurd rfl hrne
  · rw [hun] at htb
    obtain ⟨t, hpt, -⟩ := hR.pt r htb
    obtain ⟨es, hes⟩ := hX r hr
    rw [hes] at hpt; cases hpt
  · exact ⟨_, raw, hact, ht1, hun⟩
  · rw [hun] at hy
    obtain ⟨l1, hl1, -⟩ := hR.high r hy
    obtain ⟨es, hes⟩ := hX r hr
    rw [hes] at hl1; cases hl1

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across a successful `ARMPageTableMap` into a Stage-2 root** (module docstring). -/
theorem JStage3A.ptMapS2A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s s3 : S} {a a3 : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hIpa47 : s2IpaLimit.toNat < 2 ^ 47)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {ptr asid0 va0 : U64}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (vp vasid vva vaddr : U64) (ha16 : vasid.val < 65536)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .stage2 (specPtr vp) (asidDataA true vasid)) vaddr.bv)).run σ)
    (hrt : ept.root st s (.Ept vp 0#u64 true vasid vva) 1#u64 = ok (core.result.Result.Ok (vp, vasid)))
    (hres : ept.map_table st ar s a vp vasid vaddr ptr (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a3))
    (fin : ∀ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) → (.ok (.extVSpace iv), σ) ∈ D.1 →
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
      (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nS : Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with T2 := insert ptr Z.T2, Sh2 := Function.update Z.Sh2 ptr nS } H OS U Ac' Pp Tb' Lv' ia ie N E
        Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have E0 := J.toJEntA
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => ⟨(E0.j.1.ext.s2root r hr).choose, (E0.j.1.ext.s2root r hr).choose_spec.1⟩
  have hroot0 := ept_rootA E0.j.1.vs hX vp vasid vva 1#u64 true ha16
  rw [hrt] at hroot0
  obtain ⟨-, hrootX, ha1ne, hchkOk⟩ := (WP.spec_ok _).1 hroot0
  have hvs := vspaceForAsid_of_checkExtRootA (by decide) hchkOk
  have hrootA : S2RootOfAsidA Z.Pp Z.X σ vasid vp := s2RootOfAsidA_of_vspaceForAsid E0.j.1.vs hrootX hvs
  have hactR : ActiveS2RootA Z.Pp Z.X σ vp := hrootA.active
  suffices W : ept.map_table st ar s a vp vasid vaddr ptr (cslotAddrA cte) ⦃ res =>
      res = (core.result.Result.Ok (), s3, a3) →
      ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
        (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nS : Nat),
        σ.kheap σ.curThread = some (.tcb x) ∧
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
          ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
        (.ok (.extVSpace iv), σ) ∈ D.1 ∧
        (([] : List Fl4SpecA64.Data), σ3) ∈
          (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
        JStage3A st AR { Z with T2 := insert ptr Z.T2, Sh2 := Function.update Z.Sh2 ptr nS } H OS U Ac' Pp Tb' Lv' ia ie N E
          Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a3 σ3 m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 ⦄ by
    rw [hres] at W
    exact (WP.spec_ok _).1 W rfl
  have hD1 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (vaddr.bv > s2IpaLimit) (NonDetE.throwError (.invalidArgument 0))
      let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s s2Geom (specPtr vp) vaddr.bv)
      let old ← NonDetE.liftE (NonDet.gets fun s : State Unit => pos.slot.read s)
      NonDetE.whenE (pos.shift = pageBits ∨ old ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT
        (some (asidOfA vasid, vaddr.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD]; unfold decodeS2PageTableMap; dsimp only
    exact run_liftME_congr_pt (run_bind_okA hchkOk _)
  obtain ⟨nIpa, hnIpa, hnvIpa⟩ := hIpa
  unfold ept.map_table
  rw [hnIpa, bind_ok, s2LimitEq_pt hnvIpa, bind_ok]
  by_cases hgt : vaddr > (⟨s2IpaLimit⟩ : U64)
  · rw [if_pos hgt]
    simp only [error.invalid_arg, bind_ok]
    exact (WP.spec_ok _).2 fun h => by cases h
  rw [if_neg hgt]
  have hgt' : ¬ (vaddr.bv > s2IpaLimit) := hgt
  have hle : vaddr.val ≤ s2IpaLimit.toNat := by
    have : ¬ (s2IpaLimit.toNat < vaddr.val) := hgt
    omega
  have hipa48 : vaddr.val < 2 ^ 48 := lt_of_le_of_lt hle s2IpaLimit_lt48_pt
  have hipa47 : vaddr.val < 2 ^ 47 := lt_of_le_of_lt hle hIpa47
  let pos := extLookupSlot σ s2Geom (specPtr vp) vaddr.bv
  obtain ⟨lu, hlu, hlsh, hslR⟩ := spec_ex_fd (ept_lookup_slot_mapA E0.j.1.ext hrootX hactR hnvIpa vaddr)
  have hwk := lookup_walk_s2A E0.j.1.ext hrootX hactR hnvIpa vaddr
  rw [hlu, WP.spec_ok] at hwk
  have hsl : SlotRelE (G2E Z.T2 Z.Sh2) (TopS2E Z.X) lu.slot pos.slot pos.shift :=
    hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)
  rw [hlu, bind_ok]
  have hD2 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT
        (some (asidOfA vasid, vaddr.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD1]
    apply run_liftME_congr_pt
    rw [run_bind_okA (by simp only [NonDetE.whenE, if_neg hgt']; rfl)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => extLookupSlot s s2Geom (specPtr vp) vaddr.bv) σ)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => pos.slot.read s) σ)]
  have hpb : ept.PAGE_BITS = 12#u64 := by unfold ept.PAGE_BITS; rfl
  by_cases h12 : lu.shift = ept.PAGE_BITS
  · rw [if_pos h12]
    exact (WP.spec_ok _).2 fun h => by cases h
  rw [if_neg h12]
  have hp12 : pos.shift ≠ pageBits := by
    intro h; apply h12; apply UScalar.eq_of_val_eq
    rw [hlsh, h, hpb]; rfl
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.ept.D_VALID.spec, bind_ok]
  simp only [lift, bind_ok, valid_bitA]
  have hDescRead := extSlotRead_of_s2Slot_pt E0.j.1.ext hslR
  by_cases hv : dBitA (L.mem s lu.slot) 0 = true
  · rw [if_pos hv]
    exact (WP.spec_ok _).2 fun h => by cases h
  have hvf : dBitA (L.mem s lu.slot) 0 = false := by simpa using hv
  rw [if_neg hv]
  have hInvEq : pos.slot.read σ = .invalidPTE := (descRelE_invA hDescRead).2 hvf
  have hshCases : pos.shift = 39 ∨ pos.shift = 30 ∨ pos.shift = 21 := by
    rcases s2Lookup_shift_pt σ (specPtr vp) vaddr.bv with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hp12 h).elim
  have hlsh' : lu.shift.val = pos.shift := hlsh
  have hs64 : lu.shift.val < 64 := by rcases hshCases with h | h | h <;> omega
  have e63 : (lu.shift &&& 63#u64) = lu.shift :=
    UScalar.eq_of_val_eq (by
      rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63, CapRt.shl_u64_eq 1#u64 lu.shift hs64, bind_ok]
  try simp only [lift, bind_ok]
  rw [ws1A lu.shift hs64]
  generalize hbase : vaddr &&& ~~~(⟨BitVec.ofNat 64 (2 ^ lu.shift.val - 1)⟩ : U64) = base
  have hbv : base.bv = vaddr.bv &&& ~~~(Fl4SpecA64.mask pos.shift) := by
    rw [← hbase, ← hlsh, mask_eq_ofNat_pt (by omega)]; rfl
  have hbase48 : base.val < 2 ^ 48 := by
    rw [← hbase, UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_left hipa48
  have hbase47 : base.val < 2 ^ 47 := by
    rw [← hbase, UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_left hipa47
  have hcanon : CapRt.Canonical ptr := by
    have h : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
    rw [hcap] at h; exact h.1
  let baseU : U64 := ⟨unpack48A base.bv⟩
  have hEnc : CapRt.EncWf (.PageTable ptr true vasid baseU) :=
    ⟨hcanon, by omega, unpack48A_canonical hbase48⟩
  have hca : CapRelA (.PageTable ptr true vasid baseU)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))) :=
    ⟨ha16, rfl, rfl, Or.inr ⟨rfl, hbase48⟩⟩
  obtain ⟨xc, s2, σ2, hkx, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, hw2, hJ2, hFr2⟩ :=
    restart_setcapJA E0 RS cte hab hx hEnc hca (hpt := Or.inl (PtSetA.map hcap))
  rw [cur_thread_ok, bind_ok, hst, bind_ok, set_cap_pt_unpack48A _ _ _ _ _ _ hbase48, hsc, bind_ok]
  rw [show layout.paddr ptr = ok (core.num.U64.wrapping_sub ptr layout.PPTR_BASE) from rfl, bind_ok]
  have hpaMod : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val % 4096 = 0 := by
    rw [ws_valA]; have := Nat.mod_eq_zero_of_dvd UP.al; omega
  have hpa48 : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 48 := by
    have := UP.pa; omega
  refine WP.spec_bind (s2tab_v _ hpaMod hpa48) fun ew ⟨hv3, hvm⟩ => ?_
  rw [L.write_eq, bind_ok]
  refine (WP.spec_ok _).2 fun hEq => ?_
  obtain ⟨-, h23⟩ := Prod.mk.inj hEq
  obtain ⟨es3, ea⟩ := Prod.mk.inj h23
  subst es3
  subst ea
  have hco : capA st s (cslotAddrA cte) = .PageTable ptr false asid0 va0 := by rw [← capAtA_eq, hcap]
  let nS : Nat := pos.shift - 9
  let T2' : Set U64 := insert ptr Z.T2
  let Sh2' : U64 → Nat := Function.update Z.Sh2 ptr nS
  let Z' : XSetsA := { Z with T2 := T2', Sh2 := Sh2' }
  let pte : PTE := .pageTablePTE (ppnFromPptr (specPtr ptr))
  obtain ⟨J2, hT2⟩ := hJ2 hTr0 hnul0 (by simp) (by rw [hco]; simp)
    (by rw [hco]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩)
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
    (fun _ _ _ _ e => by cases e; exact Or.inr (Or.inl ⟨UP.nt, fun h => hS2 (Or.inl h)⟩))
  have hmem2 := unm_mem_keep_pt E0.sq.curT
    (fun t ht => by have := (E0.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
    (by rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)) UP hw2
  obtain ⟨tp, hkp, htp, hep⟩ := UP.spec
  have hkp1 : (stUpdA σ σ.curThread xc .restart).kheap (specPtr ptr) = some (.archObj (.pageTable tp)) :=
    stUpd_keep hkx hkp (fun _ h => by cases h)
  have hkp2 := HS.keep hkp1 (fun _ _ h => by cases h) (fun _ h => by cases h)
  have hnp : ptr ∉ Z.Pp := unm_not_pp_pt J2.1.vs hkp2
  have hE2Add : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y T2' Sh2' (L.mem s2) σ2 :=
    J2.1.ext.addS2PtE hnp UP.nt hS2 hY UP.al UP.ytb (by omega)
      (fun i hi => by rw [hmem2 i hi]; exact UP.inv i hi) hkp2 htp hep
  have hAlLu : Aligned lu.slot := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
    · rw [hluEq]; exact peAF_alignedA (Nat.mod_eq_zero_of_dvd (E0.j.1.ext.tal t ht)) hi
    · rw [hluEq]; exact E0.j.1.ext.foot_alignedE E0.j.1.vs.yal _
        (rootFootE hr0 (E0.j.1.ext.xal r0 hr0) (by have := s2GeomNumE.2.2.1; omega))
  have hW := extWordWriteA (st := st) (s := s2) (slot := lu.slot) (word := ew) hAlLu
  have hDescNew := descRelE_s2tabA (G := G2E T2' Sh2') (sh := pos.shift) (by omega) hv3 hvm UP.pa
    ⟨Set.mem_insert _ _, Function.update_self _ _ _⟩
  have hExtOk : ExtSlotOkX σ2 pos.slot := extSlotOk_of_s2Slot_pt J2.1.ext hsl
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
  have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
  have hT2' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
  have hdTab : dTabA ew = ptr := by
    unfold dTabA dAddrA
    have hmask : (281474976706560#u64 : U64) = ept.ADDR_MASK := by unfold ept.ADDR_MASK; rfl
    rw [hmask, hvm, show (18446603336221196288#u64 : U64) = layout.PPTR_BASE by unfold layout.PPTR_BASE; rfl]
    exact wa_ws ptr layout.PPTR_BASE
  have hchEmpty : ∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (dTabA ew) j)) 0 = false ∧
      ∀ pt1, σ2.kheap (specPtr (dTabA ew)) = some (.archObj (.pageTable pt1)) →
        Fl4SpecA64.ptApply pt1 j.bv = .invalidPTE := by
    rw [hdTab]
    intro j hj
    refine ⟨by rw [hmem2 j hj]; exact UP.inv j hj, fun pt1 hk1 => ?_⟩
    rw [hkp2] at hk1
    cases hk1
    exact hep j hj
  have hJ3 : JAtZAX (L := L) AR Z' (L.wr s2 lu.slot ew) a (extSlotWriteX σ2 pos.slot pte) m := by
    have hER3 : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y T2' Sh2' (L.mem (L.wr s2 lu.slot ew)) (extSlotWriteX σ2 pos.slot pte) := by
      rcases hsl with ⟨t, i, ⟨ht, hst⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, hshEq⟩
      · rw [hluEq] at hW ⊢; rw [hslEq]
        have hne : t ≠ ptr := fun e => hS2 (Or.inl (e ▸ ht))
        have hst' : Sh2' t = pos.shift := by show Function.update Z.Sh2 ptr (pos.shift - 9) t = pos.shift; rw [Function.update_of_ne hne]; exact hst
        exact hE2Add.of_ptWriteMapE J2.1.vs.yal (Set.mem_insert_of_mem _ ht) hi (by rw [hst']; exact hDescNew) hW.2.2
          (fun _ _ => ⟨by rw [hdTab]; exact hne.symm, hchEmpty⟩)
      · rw [hluEq] at hW ⊢; rw [hslEq]
        have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
        exact hE2Add.of_rootWriteMapE J2.1.vs.yal hr0 hj1024 (by rw [← hshEq]; exact hDescNew) hW.2.2
          (fun _ _ => hchEmpty)
    have hV3 : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem (L.wr s2 lu.slot ew)) (L.ksb (L.wr s2 lu.slot ew))
        (extSlotWriteX σ2 pos.slot pte) := by
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, -⟩
      · rw [hluEq] at hW ⊢; rw [hslEq, hW.1]
        exact J2.1.vs.of_s2WriteE (mem' := L.mem (L.wr s2 (peAF t i) ew)) J2.1.ext (Or.inl ht)
          (J2.1.ext.tal t ht) hi (hT2' t i hi (Or.inl (Or.inl ht))) hK2
          (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
          (Or.inl ht) (slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi) pte
      · rw [hluEq] at hW ⊢; rw [hslEq, hW.1]
        have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
        obtain ⟨q, j, hq, hj, hpe⟩ := rootWordE (J2.1.ext.xal r0 hr0) hj1024
        have hqal : 4096 ∣ q.val := hq.elim (fun e => e ▸ al4kE (J2.1.ext.xal r0 hr0))
          (fun e => e ▸ al4kHiE (J2.1.ext.xal r0 hr0))
        exact J2.1.vs.of_s2WriteE (mem' := L.mem (L.wr s2 (peAF r0 j0) ew)) J2.1.ext
          (Or.inr ⟨r0, hr0, hq⟩) hqal hj (hT2' q j hj (Or.inl (Or.inr ⟨r0, hr0, hq⟩))) hK2
          (fun b hb hne => by rw [hW.2.2 b hb, if_neg (by rw [hpe]; exact Ne.symm hne)])
          (Or.inr ⟨r0, hr0, Or.inl rfl⟩) (sl := .root (specPtr r0) j0.val) rfl pte
    -- Build JAtZAX at Z' using J2.of_sameXA-style proof (only J.1.ext changes to Z'.T2 / Z'.Sh2)
    have hSame : SameA (L := L) (extZA Z) s2 (L.wr s2 lu.slot ew) := by
      refine ⟨hW.1, hW.2.1, fun w hw => ?_⟩
      have hne : lu.slot ≠ w := by
        intro heq; subst heq
        rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
        · rw [hluEq] at hw; exact hEO2.mem t (Or.inl (Or.inl ht)) i hi hw
        · have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
          obtain ⟨q, j, hq, hj, hpe⟩ := rootWordE (J2.1.ext.xal r0 hr0) hj1024
          rw [hluEq, hpe] at hw; exact hEO2.mem q (Or.inl (Or.inr ⟨r0, hr0, hq⟩)) j hj hw
      rw [hW.2.2 w (hfa2 w (FootA.s1_monoA hw.extMonoA)), if_neg hne]
    have hkh : ∀ p, RelPA (extZA Z) m p → (extSlotWriteX σ2 pos.slot pte).kheap p = σ2.kheap p := by
      intro p hp
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨r0, j0, hr0, hj0, -, hslEq, -⟩
      · rw [hslEq]; exact kheap_writeX (by
          rw [slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi]
          intro e; subst e; exact hEO2.obj t (Or.inr (Or.inr ht)) hp)
      · rw [hslEq]; exact kheap_writeX (by
          intro e; subst e; exact hEO2.obj r0 (Or.inl hr0) hp)
    have hobj : ∀ ko, (extSlotWriteX σ2 pos.slot pte).kheap (extSlotObjX pos.slot) = some ko → ExtObjA ko →
        (∃ es, ko = .archObj (.ext (.stage2Root es)) ∧ ∃ r ∈ Z.X, specPtr r = extSlotObjX pos.slot) := by
      intro ko e hx
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨r0, j0, hr0, hj0, -, hslEq, -⟩
      · rw [hslEq] at e ⊢
        have hso : extSlotObjX (ExtSlot.pt (specPtr (peAF t i))) = specPtr t :=
          slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi
        rw [hso] at e
        obtain ⟨pt', hk', -, -⟩ := hER3.s2pt t (Set.mem_insert_of_mem _ ht)
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · rw [hslEq] at e ⊢
        obtain ⟨es, hk', -⟩ := hER3.s2root r0 hr0
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        exact ⟨es, rfl, r0, hr0, rfl⟩
    have hv' : ∀ p x, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.vcpu x)) →
        σ2.kheap p = some (.archObj (.vcpu x)) := fun p x e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inl ⟨x, rfl⟩); cases h
      · rwa [kheap_writeX hp] at e
    have hx' : ∀ p es, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.stage2Root es))) →
        ∃ r ∈ Z.X, specPtr r = p := fun p es e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, -, r, hr, hreq⟩ := hobj _ e (Or.inr (Or.inl ⟨es, rfl⟩)); exact ⟨r, hr, hreq⟩
      · exact J2.2.2.1.back p es (by rwa [kheap_writeX hp] at e)
    have hy' : ∀ p l1, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.highVSpace l1))) →
        ∃ r ∈ Z.Y, specPtr r = p := fun p l1 e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inr (Or.inr ⟨l1, rfl⟩)); cases h
      · exact J2.2.2.2.back p l1 (by rwa [kheap_writeX hp] at e)
    -- Construct JAtZAX at Z' directly from J2's components
    have hVU := by
      have hfr := restart_memkeepA (OS := OS) E0.sq.curT
        (fun t ht => by have := (E0.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
        (by rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)) hw2
      have hP02 := poolKeepA_stUpd (s := s) hkx HS E0.j.1.vs
      exact s2MapVsuA (tcbs := H.tcbs) J2 hksb2 hfa2 RS.sub E0.sys.ent.os hFr2 J.ptCapIn (hab.isSlot E0.j.1.place)
        hS2 hY UP.nt (Nat.mod_eq_zero_of_dvd UP.al) UP.inv (fun i hi => hmem2 i hi) E0.ap.vs E0.ap.ext hfr hT hsl hvf hW
        hdTab (hrootA.of_spec hP02.1 hP02.2) (hwk _ (agreeWA_baseU vaddr base hbase))
    obtain ⟨J, V, X0, Y0⟩ := J2
    have HG : SpecGlobA σ2 (extSlotWriteX σ2 pos.slot pte) := (by constructor <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl⟩)
    have hT' : TcbKeepA Z.T σ2 (extSlotWriteX σ2 pos.slot pte) :=
      TcbKeepA.of_eq fun t h => hkh _ (Or.inr (Or.inl ⟨t, h, rfl⟩))
    have hC' : ∀ c ∈ Z.C, (extSlotWriteX σ2 pos.slot pte).kheap (scRenA m c) = σ2.kheap (scRenA m c) :=
      fun c h => hkh _ (Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩)))
    have hV' : ∀ v ∈ Z.V, (extSlotWriteX σ2 pos.slot pte).kheap (specPtr v) = σ2.kheap (specPtr v) :=
      fun v h => hkh _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, h, rfl⟩))))
    have hcn' : ∀ p r, Z.th p = some (.cnode r) →
        (extSlotWriteX σ2 pos.slot pte).kheap (specPtr p) = σ2.kheap (specPtr p) :=
      fun p _ h => hkh _ (Or.inl ⟨p, by rw [h]; exact Option.some_ne_none _, rfl⟩)
    have htc' : ∀ p, Z.th p = some .tcb →
        (extSlotWriteX σ2 pos.slot pte).kheap (specPtr p) = σ2.kheap (specPtr p) :=
      fun p h => hkh _ (Or.inl ⟨p, by rw [h]; exact Option.some_ne_none _, rfl⟩)
    have R0 : SchedRestA (L := L) (extZA Z) s2 σ2 m :=
      ⟨J.rest.rq, J.rest.rqDom, J.rest.rel, J.rest.consumed, J.rest.repr, J.rest.curDom, J.rest.domTime,
        J.rest.prio, J.rest.scMem, J.rest.refillMax⟩
    have hR := (R0.of_mem hSame.toN).of_spec hT' hC' HG
    have S0 := StateRelA.of_mem (Z := extZA Z) J.st hSame
    have C0 := CdtRelA.of_mem (Z := extZA Z) J.cdt hSame
    refine ⟨{ st := ⟨fun p r hp => by rw [hcn' p r hp]; exact S0.cnode p r hp,
                     fun t' h => by rw [htc' t' h]; exact S0.tcb t' h⟩
              cdt := ⟨C0.tree, C0.cdt, C0.cdt_slot, C0.orig, C0.par_slot, C0.prev⟩
              sch := (SchedRelA.of_mem (Z := extZA Z) J.sch hSame.toN).of_spec hT' hC' HG
              ar := J.ar
              place := by rw [hSame.ksb]; exact J.place
              irq := (IrqRelA.of_mem (Z := extZA Z) J.irq hSame.toN).of_spec HG
              rest := ⟨hR.rq, hR.rqDom, hR.rel, hR.consumed, hR.repr, hR.curDom, hR.domTime, hR.prio,
                hR.scMem, hR.refillMax⟩
              thT := J.thT, csN := J.csN
              idleT := fun c hc => by rw [(hSame.toN.node hc).2.1]; exact J.idleT c hc
              idleC := fun c hc => by rw [(hSame.toN.node hc).2.2.2]; exact J.idleC c hc
              curT := fun c hc => by rw [(hSame.toN.node hc).1]; exact J.curT c hc
              cscC := fun c hc => by rw [(hSame.toN.node hc).2.2.1]; exact J.cscC c hc
              ksFit := by rw [hSame.ksb]; exact J.ksFit
              scOffD := J.scOffD
              cv := fun y hy => by rw [hSame.cap (Or.inl hy)]; exact J.cv y hy
              pml := fun y hy q mp asid e => by rw [hSame.cap (Or.inl hy)] at e; exact J.pml y hy q mp asid e
              vs := hV3
              ext := hER3
              vsu := hVU }, ?_, ?_, ?_⟩
    · refine ⟨fun v hv'' => ?_, fun q x e => V.back q x (hv' q x e), fun t h => ?_,
        fun y hy q e => V.cap y hy q (by rw [← hSame.cap (Or.inl hy)]; exact e)⟩
      · obtain ⟨x, e, h2⟩ := V.obj v hv''
        rw [(hSame.toN.vcW hv'').1, (hSame.toN.vcW hv'').2, hV' v hv'']
        exact ⟨x, e, h2⟩
      · obtain ⟨x, e, h1, h2⟩ := V.tcb t h
        rw [(hSame.toN.tcbW h).2.2.2.1, (hSame.toN.tcbW h).2.2.2.2, hkh _ (Or.inr (Or.inl ⟨t, h, rfl⟩))]
        exact ⟨x, e, h1, h2⟩
    · refine ⟨fun r hr => ?_, hx', fun y hy q l mp asid va e => X0.cap y hy q l mp asid va
        (by rw [← hSame.cap (Or.inl hy)]; exact e)⟩
      obtain ⟨es, e, -⟩ := hER3.s2root r hr
      exact ⟨es, e⟩
    · refine ⟨fun r hr => ?_, hy', fun y hy q mp asid e => Y0.cap y hy q mp asid
        (by rw [← hSame.cap (Or.inl hy)]; exact e)⟩
      obtain ⟨l1, e, -⟩ := hV3.high r hr
      exact ⟨l1, e⟩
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
  have hok : CapObjOkA Z (.PageTable ptr true vasid baseU) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have hM : MapAlikeA (.PageTable ptr true vasid baseU) (capA st s1 (cslotAddrA cte)) := by rw [c1]; exact .pt ..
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
        exact fun h => by have h2 : 2 ^ 47 ≤ base.val := h.1; omega⟩
  have hnf : ∀ i : U64, i.val < 512 → ¬ FootA (L := L) (extZA Z) s1 (peAF ptr i) := fun i hi h =>
    (J1.unmPt.pt _ hx ptr asid0 va0 c1).off.mem i hi (FootA.extMonoA h)
  have hno : ¬ RelPA (extZA Z) m (specPtr ptr) := fun h =>
    (J1.unmPt.pt _ hx ptr asid0 va0 c1).off.obj _ (RelPA.extMonoA h) rfl
  -- the written word is in a window page: the shared tail
  have hv0 : ew ≠ 0#u64 := fun h => by rw [h] at hv3; exact absurd hv3 (by decide)
  have coreK : ∀ (q j : U64), XqA Z q → j.val < 512 → q.val % 4096 = 0 → q ≠ ptr → lu.slot = peAF q j →
      (∀ (Pt : Set U64), (∀ p, SchedPageA st Z OS s1 p → p ∈ Pt) →
        (∀ u ∈ OS, u ≠ cslotAddrA cte → capA st (L.wr s2 (peAF q j) ew) u = capA st s1 u) →
        capA st (L.wr s2 (peAF q j) ew) (cslotAddrA cte) = .PageTable ptr true vasid baseU →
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
        JStage3A st AR { Z with T2 := insert ptr Z.T2, Sh2 := Function.update Z.Sh2 ptr nL' } H OS U Ac'' Pp Tb' Lv' ia ie N E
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
    obtain ⟨T, LvR, hty, hvok⟩ := vsPost_of_j7A (S1 := Z.S1) hj7 htbl
    have hbufv : ∀ b, BufW Bf b → ¬ VsR (L.ksb (L.wr s2 (peAF q j) ew))
        (utVsPtA st Pp (Z.S1 ∪ T) LvR (L.wr s2 (peAF q j) ew)) b := by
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
      (hS := fun _ h => h)
      (hT2 := fun _ _ _ _ _ _ _ h => Set.mem_insert_of_mem _ h)
      (hpt := fun q0 _ _ h => by
        injection h with h1
        subst h1
        exact Or.inr (Set.mem_insert _ _)) (S1' := Z.S1) (T2' := insert ptr Z.T2)
      (Zl' := Z.Lv) (Sh2' := Function.update Z.Sh2 ptr nS) (Tb' := Z.S1 ∪ T) (Lv' := LvR)
      (Q := fun s' a' σ'' hw => s' = L.wr s2 (peAF q j) ew ∧ a' = a ∧ σ'' = extSlotWriteX σ2 pos.slot pte ∧ hw = Z.hw)
      RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
      cte hab hEnc hca hTr1 hnul1 (fun h => by cases h) (by rw [c1]; exact fun h => by cases h) hM hok hirq hsci (Pj := True) (fun _ _ _ _ _ e => by cases e; exact Or.inr (Or.inl ⟨UP.nt, fun h => hS2 (Or.inl h)⟩))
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
        have hnew : capA st (L.wr s2' (peAF q j) ew) (cslotAddrA cte) = .PageTable ptr true vasid baseU := by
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
        have hsp : ∀ q', SchedPageA st { Z with T2 := insert ptr Z.T2, Sh2 := Function.update Z.Sh2 ptr nS } OS
            (L.wr s2' (peAF q j) ew) q' → SchedPageA st Z OS s1 q' :=
          fun q' h => SchedPageA.backPtMapS2A hx c1 hnew hkeep h
        have hks31 : L.ksb (L.wr s2' (peAF q j) ew) = L.ksb s1 := hks3.trans hks1.symm
        have hcpu31 : L.cpu (L.wr s2' (peAF q j) ew) = L.cpu s1 := hcpu3.trans hcpu1.symm
        have G := JStage3A.keepGhostA (hw := Z.hw) (s' := L.wr s2' (peAF q j) ew) J1 hks31 hcpu31
        have hptr : ptr ∈ Pt := link ptr (by
          unfold SchedPageA
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, Or.inl ⟨_, _, _, c1⟩⟩)))))))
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
            J7A.growPtMapS2A hx hnew (fun _ h => h) hj7,
            fun h p0 bytes hp0 => h p0 bytes (JointObjectA.shrinkT2insA hH12 hp0),
            fun h => ⟨h.vcpu, h.reply, h.asid, h.tvcpu, h.vcDeadRun, h.replyTcb⟩,
            fun h => ⟨fun u hu q0' b0 fi hc p0 bytes hp0 =>
              h.obj u hu q0' b0 fi hc p0 bytes (JointObjectA.shrinkT2insA hH12 hp0), h.ks, h.idle, h.sep⟩,
            fun h => h,
            ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, G.1.vs, fun b hb => ?_⟩, Set.subset_union_left,
            J1.ptH, ⟨fun p0 hp0 => ?_, G.2.2.1.roots⟩,
            fun b hb => J1.vsVc b (by rw [hks31] at hb; exact hb),
            fun q0' hq0' => TabOffA.growT2A (J1.tabS1 q0' hq0') hks31 hcpu31 (R0.al_mod hq0') hpa
              (fun e => UP.nt (e ▸ hq0')),
            ExtTabOffA.growT2A J1.tabExt hks31 hcpu31 hnf hno, hsy⟩,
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
          exact J1.bufOff.vs b hb hf
        · -- the ext words of the grown ghosts
          cases hb with
          | s2lo r i hr hi => exact G.1.ext _ (.s2lo r i hr hi)
          | s2hi r i hr hi => exact G.1.ext _ (.s2hi r i hr hi)
          | s2pt t i ht hi =>
            rcases Set.mem_insert_iff.1 ht with rfl | ht
            · exact ⟨fun h => UP.os i hi h, fun t' ht' => UP.tcb i hi t' ht'⟩
            · exact G.1.ext _ (.s2pt t i ht hi)
          | wl0 y hy => exact G.1.ext _ (.wl0 y hy)
          | wlo y i hy hi => exact G.1.ext _ (.wlo y i hy hi)
        · rcases hp0 with ((hp0 | hp0) | hp0) | hp0
          · exact G.2.2.1.pages p0 (Or.inl (Or.inl (Or.inl hp0)))
          · exact G.2.2.1.pages p0 (Or.inl (Or.inl (Or.inr hp0)))
          · rcases Set.mem_insert_iff.1 hp0 with rfl | hp0
            · exact h12
            · exact G.2.2.1.pages p0 (Or.inl (Or.inr hp0))
          · exact G.2.2.1.pages p0 (Or.inr hp0))
    obtain ⟨_, _, s3', a3', σ3', hw, P, Ac'', -, hσk, HSsk, HSvk, -, -, Jf, e1, e2, e3, e4⟩ := main
    subst e1 e2 e3 e4
    exact ⟨_, _, _, Ac'', Z.S1 ∪ T, LvR, nS, hkx, hset, hmemD, hperfV, Jf,
      (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩
  have hoffG : ∀ (s3x : S), (∀ u ∈ OS, u ≠ cslotAddrA cte → capA st s3x u = capA st s1 u) →
      capA st s3x (cslotAddrA cte) = .PageTable ptr true vasid baseU → L.ksb s3x = L.ksb s1 →
      L.cpu s3x = L.cpu s1 → ∀ u ∈ OS, ∀ q, ((∃ a v, capA st s3x u = .PageTable q false a v) ∨
        ∃ a, capA st s3x u = .Pml4 q false a) → TabOffA (L := L) Z m s1 q → TabOffA (L := L) Z' m s3x q := by
    intro s3x hkeep hnew hk hc u hu q hcu T
    rcases hcu with ⟨a', v', hc3⟩ | ⟨a', hc3⟩
    · by_cases e : u = cslotAddrA cte
      · subst e; rw [hnew] at hc3; cases hc3
      · have hc1 : capA st s1 u = .PageTable q false a' v' := by rw [← hkeep u hu e]; exact hc3
        have hc1s : capA st s u = .PageTable q false a' v' := by rw [← hOS1.capA hu]; exact hc1
        have hunm' : UnmCap (capA st s u) q 4096 := Or.inl ⟨rfl, a', v', hc1s⟩
        obtain ⟨z, hzz, hh⟩ := R2J.core.lookup.vh.1 u hu q 4096 hunm'
        have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hzz.symm.trans (by norm_num))
        have hq4 := J.sys.ent.heap.align q _ hh
        rw [hz12] at hq4
        have hne : q ≠ ptr := fun h => e (R2J.capRefs.unique (cslotAddrA cte) hx u hu (0, ptr)
          (by rw [hco]; rfl) (by rw [hc1s, h]; rfl) (by rw [hco]; rfl))
        exact TabOffA.growT2A T hk hc hq4 hpa hne
    · by_cases e : u = cslotAddrA cte
      · subst e; rw [hnew] at hc3; cases hc3
      · have hc1 : capA st s1 u = .Pml4 q false a' := by rw [← hkeep u hu e]; exact hc3
        have hs0 : IsSlotA Z.th u := Classical.byContradiction fun h => by rw [hnul1 u hu h] at hc1; cases hc1
        have hok0 : CapObjOkA Z (capA st s1 u) := J1.j.capObj hs0
        rw [hc1] at hok0
        have hqS := (hok0.2.2.2.1 q false a' rfl).1
        exact TabOffA.growT2A T hk hc (R0.al_mod hqS) hpa (fun h => UP.nt (h ▸ hqS))
  have keepCG : ∀ (s3x : S), (∀ u ∈ OS, u ≠ cslotAddrA cte → capA st s3x u = capA st s1 u) →
      capA st s3x (cslotAddrA cte) = .PageTable ptr true vasid baseU →
      ∀ u ∈ OS, ∀ c, capA st s3x u = c → (∀ q a w, c = .PageTable q false a w ∨ c = .Pml4 q false a ∨
        c = .Ept q 0#u64 false a w ∨ c = .HighVSpace q false a → capA st s1 u = c) := by
    intro s3x hkeep hnew u hu c hc q a' w hk0
    by_cases e : u = cslotAddrA cte
    · subst e
      rw [hnew] at hc
      rw [← hc] at hk0
      rcases hk0 with h | h | h | h <;> cases h
    · rw [← hkeep u hu e]; exact hc
  -- the two places the descriptor can be written
  rcases hslR with ⟨t, i, ⟨⟨ht, hst'⟩, hreach⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hact, hj0, hluEq, hslEq, hshEq⟩
  · have hqal : t.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (J.j.1.ext.tal t ht)
    have hne : t ≠ ptr := fun e => hS2 (Or.inl (e ▸ ht))
    refine coreK t i (Or.inl (Or.inl ht)) hi hqal hne hluEq ?_
    intro Pt link hkeep hnew hword hv' hk31 hcpu31
    refine UnmPtSpecA.ofValidWrA (Z := Z) (Z' := Z') (Pt := Pt) (b := peAF t i) (o := specPtr t)
      (.nslot _ (.ext _ (.s2pt t i ht hi)))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))))))) 
      (keepCG _ hkeep hnew) hword link (hoffG _ hkeep hnew hk31 hcpu31)
      (fun q ao hq h => ?_) (fun u hu p a' v hc => ?_) (fun u hu p a' hc => ?_) J1.unmPt
    · rw [kheap_writeX (by rw [hslEq, slotObjPtE hqal hi]; exact hq)]
      exact HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · have hpX : p ∈ Z.X := (J1.j.capObj (by
        by_contra h
        rw [hnul1 u hu h] at hc; cases hc)).2.1 p 0#u64 false a' v hc
      have pa8 := J1.j.1.ext.xal p hpX
      have h2 := J1.j.1.ext.t2x t ht p hpX
      exact ⟨fun k hk' => ⟨peAF_ne_tabA hqal (Nat.mod_eq_zero_of_dvd (al4kE pa8)) hi hk' (fun e => h2.1 e.symm),
        peAF_ne_tabA hqal (waWin_modA pa8) hi hk' (fun e => h2.2 e.symm)⟩,
        fun e => h2.1 (specPtr_inj e).symm⟩
    · have hpY : p ∈ Z.Y := (J1.j.capObj (by
        by_contra h
        rw [hnul1 u hu h] at hc; cases hc)).2.2.1 p false a' hc
      have hpg := J.j.1.ext.pgd t (Or.inl ht)
      exact ⟨fun k hk' => peAF_ne_tabA hqal (waWin_modA (R0.yal p hpY)) hi hk'
        (fun e => hpg.1 (Or.inr (Or.inr ⟨p, hpY, e.symm⟩))), fun e => hpg.2 (by rw [← specPtr_inj e]; exact hpY)⟩
  · have hr8 := J.j.1.ext.xal r0 hr0
    have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
    obtain ⟨q, j, hq, hj, hpe⟩ := rootWordE hr8 hj1024
    have hqal : q.val % 4096 = 0 := hq.elim (fun e => e ▸ Nat.mod_eq_zero_of_dvd (al4kE hr8))
      (fun e => e ▸ waWin_modA hr8)
    have hqne : q ≠ ptr := fun e => hS2 (Or.inr ⟨r0, hr0, by rw [← e]; exact hq⟩)
    have hqS : q ∈ S2PgE Z.X Z.T2 := Or.inr ⟨r0, hr0, hq⟩
    refine coreK q j (Or.inl hqS) hj hqal hqne (hluEq.trans hpe) ?_
    intro Pt link hkeep hnew hword hv' hk31 hcpu31
    -- no unmapped `Ept` cap names the active root `r0`
    have uniqE : ∀ u ∈ OS, ∀ p a' v', capA st s u = .Ept p 0#u64 false a' v' → p ≠ r0 := by
      intro u hu p a' v' hc' e
      subst e
      obtain ⟨a0, -, hvs0⟩ := vspaceForAsid_of_activeS2A hact
      obtain ⟨asid0', raw, ⟨hi', lo, hhi, hlo, hasid, pool, hpool, hpne, htab, hw, hrne⟩, ht1, hun⟩ :=
        activeEptRootA_of_vspaceForAsid E0.j.1.vs hX hr0 hvs0
      have hksF : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by
        have := J.sr.ksFit
        unfold ksSizeA at this
        omega
      have hP : pool ∈ PoolSet st Z.Pp s := PoolSet.ofActiveA hpool ⟨hpne, hi', hhi, htab⟩ hksF
      have hP7 : pool ∈ PoolSet st PpJ s := by
        obtain ⟨-, o, h1, h2, h3, h4, h5⟩ := hP
        rw [← h4]
        have hty : VsTyR st (L.ksb s) (PoolSet st Z.Pp s) ∅ Tb Lv s := by rw [J.pp]; exact J.sys.ent.vs
        exact R2J.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
      have act : ActiveAsidRoot st PpJ s asid0' raw := by
        have h127 : (hi' &&& 127#u64) = hi' := UScalar.eq_of_val_eq (by
          rw [and_maskA hi' 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
        have hat : wa (L.ksb s) (AtOff hi') = atAF (L.ksb s) hi' := by unfold AtOff atAF; rw [h127]
        have ho : (core.num.U64.wrapping_mul lo 8#u64).val = 8 * lo.val := wm8_valA hlo
        exact ⟨hi', core.num.U64.wrapping_mul lo 8#u64, hhi, by omega, by omega, by omega, pool, hP7,
          by rw [hat]; exact htab, hw, hrne⟩
      obtain ⟨x', hx', cap⟩ := R2J.core.root.backed asid0' raw act
      have t1 : raw &&& 3#u64 = 1#u64 := UScalar.eq_of_val_eq (by rw [and3_valA]; exact ht1)
      rcases cap with ⟨bad, -⟩ | ⟨-, va', cap⟩ | ⟨bad, -⟩
      · rw [t1] at bad; exact absurd bad (by decide)
      · have er : raw &&& ~~~3#u64 = p := hun
        rw [er] at cap
        have e := R2J.capRefs.unique u hu x' hx' (2, p) (by rw [hc']; rfl) (by rw [cap]; rfl) (by rw [hc']; rfl)
        rw [e, hc'] at cap
        cases cap
      · rw [t1] at bad; exact absurd bad (by decide)
    refine UnmPtSpecA.ofValidWrA (Z := Z) (Z' := Z') (Pt := Pt) (b := peAF q j) (o := specPtr r0)
      (by rcases hq with e | e <;> rw [e]
          · exact .nslot _ (.ext _ (.s2lo r0 j hr0 hj))
          · exact .nslot _ (.ext _ (.s2hi r0 j hr0 hj)))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, hr0, rfl⟩)))))
      (keepCG _ hkeep hnew) hword link (hoffG _ hkeep hnew hk31 hcpu31)
      (fun q' ao hq' h => ?_) (fun u hu p a' v hc => ?_) (fun u hu p a' hc => ?_) J1.unmPt
    · rw [kheap_writeX (by rw [hslEq]; exact hq')]
      exact HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
    · have hpX : p ∈ Z.X := (J1.j.capObj (by
        by_contra h
        rw [hnul1 u hu h] at hc; cases hc)).2.1 p 0#u64 false a' v hc
      have pa8 := J1.j.1.ext.xal p hpX
      have hpne : p ≠ r0 := uniqE u hu p a' v (by rw [hOS1.capA hu] at hc; exact hc)
      have hr0p : r0 ≠ wa p 4096#u64 := fun e => hiNeE pa8 hr8 e.symm
      have hwr : wa r0 4096#u64 ≠ p := hiNeE hr8 pa8
      have hww : wa r0 4096#u64 ≠ wa p 4096#u64 := fun e => hpne (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val e
        rw [waWin_valA hr8, waWin_valA pa8] at this
        omega)).symm
      have hpq : q ≠ p ∧ q ≠ wa p 4096#u64 := by
        rcases hq with e | e <;> rw [e]
        · exact ⟨fun h => hpne h.symm, hr0p⟩
        · exact ⟨hwr, hww⟩
      exact ⟨fun k hk' => ⟨peAF_ne_tabA hqal (Nat.mod_eq_zero_of_dvd (al4kE pa8)) hj hk' (Ne.symm hpq.1),
        peAF_ne_tabA hqal (waWin_modA pa8) hj hk' (Ne.symm hpq.2)⟩,
        fun e => hpne (specPtr_inj e)⟩
    · have hpY : p ∈ Z.Y := (J1.j.capObj (by
        by_contra h
        rw [hnul1 u hu h] at hc; cases hc)).2.2.1 p false a' hc
      have hpg := J.j.1.ext.pgd q hqS
      have hpg0 := J.j.1.ext.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)
      exact ⟨fun k hk' => peAF_ne_tabA hqal (waWin_modA (R0.yal p hpY)) hj hk'
        (fun e => hpg.1 (Or.inr (Or.inr ⟨p, hpY, e.symm⟩))), fun e => hpg0.2 (by rw [← specPtr_inj e]; exact hpY)⟩

end

end

end Fl4ProofsA64.P3
