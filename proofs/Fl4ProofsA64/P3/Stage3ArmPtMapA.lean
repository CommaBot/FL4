/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the Stage-1 `ARMPageTableMap` arm** (`pt_map_refinesGA`'s branch: a
plain page-table cap, a mapped Stage-1 root in the extra slot). FL4 restarts the thread, rewrites the invoked cap as
mapped and writes one table descriptor (`P3/Stage3PtMapShapeA`). The relation's Stage-1 tables grow by the new table
(`insert ptr Z.S1`, its depth `n`); the record's tables / depths are those of the final-state J7 joined with them
(`P3/Stage3VsTyPostA`). Closed by `of_capVsFrameGA` with the descriptor word as the only VSpace write.

* `JointObjectA.shrinkS1A`, `TabOffA.regrowA`, `SchedPageA.backPtMapA`, `SchedPageA.growPtMapA`: the ghost-growth
  transfers.
* `UnmPtSpecA.ofOneTableA`: J9 across a cap rewrite to a mapped cap and one word of one table.
* **`JStage3A.ptMapS1A`**: arm hypotheses are `pt_map_refinesGA`'s decode-site facts (`UnmPtA`, `ptr ∉ S2PgE`,
  `ptr ∉ Y`, the message and extra cap), FL4's decode succeeds, and `fin`: `SysL`, `BXI` at some `Ac'`, `UserOK` and
  J7 at the final state.

Note (`UnmPtA.nt`): a table unmapped by the `ARMPageTableUnmap` arms stays in `Z.S1`, so mapping it again is not
covered here.

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqAssignA
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3PtMapShapeA
import Fl4ProofsA64.P3.Stage3ArmAssignA
import Fl4ProofsA64.P3.Stage3ArmFrMapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A new Stage-1 table that is a heap `other 12` object adds no joint object. -/
theorem JointObjectA.shrinkS1A {Z : XSetsA} {H : Heap} {ptr p : U64} {Lv' : U64 → Nat} {bytes : Nat}
    (hH : H ptr = some (.other 12)) (h : JointObjectA { Z with S1 := insert ptr Z.S1, Lv := Lv' } H p bytes) :
    JointObjectA Z H p bytes := by
  rcases h with ⟨hb, h⟩ | h | h | h
  · rcases h with h | h | h | h | h
    · exact Or.inl ⟨hb, Or.inl h⟩
    · rcases Set.mem_insert_iff.1 h with rfl | h
      · exact Or.inr (Or.inr (Or.inr ⟨_, hH, by rw [hb]; rfl⟩))
      · exact Or.inl ⟨hb, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- A table off the non-Stage-1 footprint stays off it when only the Stage-1 ghosts change. -/
theorem TabOffA.regrowA {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {q : U64} {S1' : Set U64} {Lv' : U64 → Nat}
    (hk : L.ksb s' = L.ksb s) (hc : L.cpu s' = L.cpu s) (h : TabOffA (L := L) Z m s q) :
    TabOffA (L := L) { Z with S1 := S1', Lv := Lv' } m s' q :=
  have h' := h.of_ksA hk hc
  ⟨fun i hi hf => h'.mem i hi
    (FootA.monoA (Z := { { Z with S1 := S1', Lv := Lv' } with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) hf), h'.obj⟩

/-- **No scheduler page is added** by mapping a page-table cap and listing its table. -/
theorem SchedPageA.backPtMapA {Z : XSetsA} {OS : Set U64} {s s' : S} {x ptr a0 v0 asid va q : U64}
    {Lv' : U64 → Nat} (hx : x ∈ OS) (hold : capA st s x = .PageTable ptr false a0 v0)
    (hnew : capA st s' x = .PageTable ptr true asid va) (hkeep : ∀ u ∈ OS, u ≠ x → capA st s' u = capA st s u)
    (h : SchedPageA st { Z with S1 := insert ptr Z.S1, Lv := Lv' } OS s' q) : SchedPageA st Z OS s q := by
  have own : SchedPageA st Z OS s ptr := by
    unfold SchedPageA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inl ⟨_, _, _, hold⟩⟩))))))
  unfold SchedPageA at h
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · rcases Set.mem_insert_iff.1 h with rfl | h
    · exact own
    · exact Or.inr (Or.inl h)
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

/-- Listing the table of a page-table cap among the Stage-1 tables keeps J7. -/
theorem J7A.growPtMapA {R : Set U64 → JSlotA S} {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {x ptr asid va : U64} {Lv' : U64 → Nat} (hx : x ∈ OS)
    (hcap : capA st s x = .PageTable ptr true asid va)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R Pt { Z with S1 := insert ptr Z.S1, Lv := Lv' } H OS s σ m)
    (h : J7A st R Z H OS s σ m) : J7A st R { Z with S1 := insert ptr Z.S1, Lv := Lv' } H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, link, sa, fu, ual, vcu, r⟩ := h
  have own : ptr ∈ Pt := link ptr (by
    unfold SchedPageA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inl ⟨_, _, _, hcap⟩⟩)))))))
  refine ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, fun p hp => ?_, sa, fu, ual, vcu, hR Pt r⟩
  unfold SchedPageA at hp
  rcases hp with h | h | h
  · exact link p (by unfold SchedPageA; exact Or.inl h)
  · rcases Set.mem_insert_iff.1 h with rfl | h
    · exact own
    · exact link p (by unfold SchedPageA; exact Or.inr (Or.inl h))
  · exact link p (by unfold SchedPageA; exact Or.inr (Or.inr h))

/-- **J9 across a cap rewrite and one word of one table** (module docstring). -/
theorem UnmPtSpecA.ofOneTableA {Z Z' : XSetsA} {OS Pt : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {p i : U64} (hp : p.val % 4096 = 0) (hi : i.val < 512)
    (hxal : ∀ r ∈ Z.X, 8192 ∣ r.val) (hyal : ∀ y ∈ Z.Y, 8192 ∣ y.val)
    (hxup : ∀ r ∈ Z.X, wa r 4096#u64 ≠ p) (hyup : ∀ y ∈ Z.Y, wa y 4096#u64 ≠ p)
    (hobj : ∀ u ∈ OS, CapObjOkA Z (capA st s u))
    (hptal : ∀ u ∈ OS, ∀ q a v, capA st s u = .PageTable q false a v → q.val % 4096 = 0 ∧ q ≠ p)
    (hvsal : ∀ u ∈ OS, ∀ q a, capA st s u = .Pml4 q false a → q.val % 4096 = 0)
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ q a v, c = .PageTable q false a v ∨ c = .Pml4 q false a ∨
      c = .Ept q 0#u64 false a v ∨ c = .HighVSpace q false a → capA st s u = c))
    (hword : ∀ q ∈ Pt, ∀ j : U64, j.val < 512 → peAF q j ≠ peAF p i → L.mem s' (peAF q j) = L.mem s (peAF q j))
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt)
    (hoff : ∀ q, TabOffA (L := L) Z m s q → TabOffA (L := L) Z' m s' q)
    (hset : ∀ q ao, q ≠ specPtr p → σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    {tp : Fl4SpecA64.PT} (hpk : σ.kheap (specPtr p) = some (.archObj (.pageTable tp)))
    (hne : ∀ u ∈ OS, ∀ q a, capA st s u = .Pml4 q false a → q ≠ p)
    (hs2ne : ∀ r ∈ Z.X, r ≠ p)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z' m OS s' σ' := by
  have al8 : ∀ y : U64, 8192 ∣ y.val → y.val % 4096 = 0 ∧ (wa y 4096#u64).val % 4096 = 0 := fun y hy => by
    have h1 := y.bv.isLt
    have h2 : y.val = y.bv.toNat := rfl
    have h3 : (4096#u64 : U64).val = 4096 := rfl
    rw [wa_valm, h3]
    simp only [Nat.reducePow] at h1 ⊢
    omega
  have words : ∀ q ∈ Pt, q.val % 4096 = 0 → q ≠ p → ∀ j : U64, j.val < 512 →
      L.mem s' (peAF q j) = L.mem s (peAF q j) :=
    fun q hq ha ne j hj => hword q hq j hj (peAF_ne_tabA hp ha hi hj ne)
  have ne_sp : ∀ q, q ≠ p → specPtr q ≠ specPtr p := fun q hn e => hn (specPtr_inj e)
  have tab : ∀ ty q, q ∈ Pt → q.val % 4096 = 0 → q ≠ p → UnmTabA st Z m s σ ty q → UnmTabA st Z' m s' σ' ty q :=
    fun ty q hq ha ne h => by
      obtain ⟨t, k1, k2, k3⟩ := h.spec
      exact ⟨fun j hj => by rw [words q hq ha ne j hj]; exact h.inv j hj,
        ⟨t, hset _ _ (ne_sp q ne) k1, k2, k3⟩, hoff q h.off⟩
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have o := hbk u hu _ hc q asid va (Or.inl rfl)
    obtain ⟨hq, ne⟩ := hptal u hu q asid va o
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) hq ne (h.pt u hu q asid va o)
  · have o := hbk u hu _ hc q asid 0#u64 (Or.inr (Or.inl rfl))
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (hvsal u hu q asid o) (hne u hu q asid o) (h.vs u hu q asid o)
  · have o := hbk u hu _ hc q asid va (Or.inr (Or.inr (Or.inl rfl)))
    have hok := hobj u hu
    rw [o] at hok
    have hqX := hok.2.1 q 0#u64 false asid va rfl
    obtain ⟨a0, a1⟩ := al8 q (hxal q hqX)
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    have n0 : q ≠ p := hs2ne q hqX
    refine ⟨fun j hj => ?_, es, hset _ _ (ne_sp q n0) k1, k2⟩
    by_cases hlo : j.val < 512
    · rw [words q l0 a0 n0 j hlo]; exact h0.inv j hj
    · obtain ⟨j', hj', ej⟩ := peAF_hiA q j (by omega) hj
      have := h0.inv j hj
      rw [ej] at this ⊢
      rw [words _ l1 a1 (hxup q hqX) j' hj']; exact this
  · have o := hbk u hu _ hc q asid 0#u64 (Or.inr (Or.inr (Or.inr rfl)))
    have hok := hobj u hu
    rw [o] at hok
    have hqY := hok.2.2.1 q false asid rfl
    obtain ⟨-, a1⟩ := al8 q (hyal q hqY)
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    have n0 : specPtr q ≠ specPtr p := fun e => by
      rw [e, hpk] at k1
      cases k1
    refine ⟨fun j hj => ?_, l, hset _ _ n0 k1, k2⟩
    rw [words _ l1 a1 (hyup q hqY) j hj]; exact h0.inv j hj

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the Stage-1 `ARMPageTableMap` arm** (module docstring). -/
theorem JStage3A.ptMapS1A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s s3 : S} {a a3 : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {ptr asid0 va0 : U64}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageTableMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hdec : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr false asid0 va0) buf extra = ok (core.result.Result.Ok (), s3, a3))
    (fin : ∀ (x : Fl4SpecA64.Tcb) (σ3 : Fl4SpecA64.State Unit) (ivp : Fl4SpecA64.PageTableInvocation),
      σ.kheap σ.curThread = some (.tcb x) →
      (Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA false asid0 va0)) exs).run σ =
        ({(.ok (.invokePageTable ivp), σ)}, False) →
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) ivp (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (ivp : Fl4SpecA64.PageTableInvocation) (σ3 : Fl4SpecA64.State Unit)
      (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nL : Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA false asid0 va0)) exs).run σ =
        ({(.ok (.invokePageTable ivp), σ)}, False) ∧
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) ivp (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } H OS U Ac' Pp Tb' Lv' ia ie N E
        Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have E0 := J.toJEntA
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hSh := pt_map_shapeA (L := L) (extra := extra) ar E0 RS cte hab hx hcap J.ptCapIn UP slbl hl length buf args hlen hargs
    x0 hx0 exs hex hS1 hHi
  rw [hdec, WP.spec_ok] at hSh
  obtain ⟨ha, iv, hD, x', s2, σ2, asid1, va, p, i, v, nL, σp, σ', wv, hk', hset', hsc, hσ2, HSs, hEnc, hca, hks2, hcpu2,
    hp, hpn, hi, hA, hn0, hn3, hs3, hreach, ⟨t', hσp⟩, ⟨t0, hk2p⟩, hms, hunq, hv0, hperf, VR, hMJ, hv3, hdTab, hPtr, hwlt⟩ := hSh s3 a3 rfl
  subst ha hs3
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  obtain rfl : x' = x := by
    rw [hk] at hk'
    injection hk' with h
    injection h with h
    exact h.symm
  have hks1 : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  have sA : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks1 hcpu1 hsc
  have c0 : capA st s (cslotAddrA cte) = .PageTable ptr false asid0 va0 := hcap
  have c1 : capA st s1 (cslotAddrA cte) = .PageTable ptr false asid0 va0 := (hOS1.capA hx).trans c0
  have E1 := J1.toJEntA
  have R0 := J.j.1.vs
  have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
  have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
  have hpa : p.val % 4096 = 0 := R0.al_mod hp
  have alw : Aligned (peAF p i) := peAF_alignedA hpa hi
  have hks3 : L.ksb (L.wr s2 (peAF p i) v) = L.ksb s := (L.ksb_wr _ _ _).trans hks2
  have hcpu3 : L.cpu (L.wr s2 (peAF p i) v) = L.cpu s := (L.cpu_wr _ _ _).trans hcpu2
  have wS := writesIn_setCapA al_x al_x8 hsc
  have wP : WritesIn st s2 (L.wr s2 (peAF p i) v) (fun b => b = peAF p i) := writesIn_wr alw
  -- J7 at entry: the new table is an `other 12` heap object, the written one is reachable
  obtain ⟨PtJ, UbJ, vrJ, -, -, -, -, -, -, linkJ, -, -, -, -, R7⟩ := J.j7
  obtain ⟨PpJ, TbJ, HrJ, TeJ, KtJ, LvJ, ReJ, bitsJ, R2J, -, -⟩ := R7
  have hH12 : H ptr = some (.other 12) := by
    have hunm : UnmCap (capA st s (cslotAddrA cte)) ptr 4096 := Or.inl ⟨rfl, asid0, va0, c0⟩
    obtain ⟨z, hz, hh⟩ := R2J.core.lookup.vh.1 _ hx ptr 4096 hunm
    have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hz.symm.trans (by norm_num))
    rw [hz12] at hh
    exact hh
  -- the final-state facts and the record's new typing
  obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x' σ' iv hk hD hperf
  have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s) := J.vsOk
  have hAsK : ∀ b, AsW (L.ksb s) b → L.mem (L.wr s2 (peAF p i) v) b = L.mem s b := by
    intro b hb
    have hb1 : Aligned b := vo.al b (Or.inr hb)
    have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
    have hvsR := RS.vs b (Or.inr hb)
    rw [mem_wr_ne' alw hb1 (fun e => hA (by rw [e, hks2]; exact hb)), wS.mem_eq hb1 hns, ← hs1,
      mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
  have htbl : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem (L.wr s2 (peAF p i) v) (wa (L.ksb (L.wr s2 (peAF p i) v)) o) ≠ 0#u64 →
      L.mem (L.wr s2 (peAF p i) v) (wa (L.ksb (L.wr s2 (peAF p i) v)) o) ∈ Pp := by
    intro o h1 h2 h8 hne
    have e : L.mem (L.wr s2 (peAF p i) v) (wa (L.ksb (L.wr s2 (peAF p i) v)) o) = L.mem s (wa (L.ksb s) o) := by
      rw [hks3]; exact hAsK _ ⟨o, h1, h2, h8, rfl⟩
    rw [e] at hne ⊢
    exact (J.sys.ent.vs.tbl o h1 h2 h8 hne).1
  obtain ⟨T, LvR, hty, hvok⟩ := vsPost_of_j7A (S1 := insert ptr Z.S1) hj7 htbl
  have hbv : ∀ b, BufW Bf b → ¬ VsR (L.ksb (L.wr s2 (peAF p i) v))
      (utVsPtA st Pp (insert ptr Z.S1 ∪ T) LvR (L.wr s2 (peAF p i) v)) b := by
    have x : L.mem (L.wr s2 (peAF p i) v) (peAF p i) = v := L.mem_wr_same alw
    refine bufVs_leafA (x := peAF p i) (r := ptr) J.bufOff J.bufVs J.sys.ent.vs hty hks3 hAsK
      (fun b hb ne => ?_) ?_ (fun _ h => ?_) (fun h => ?_) (fun _ => ?_) (fun j hj => ?_)
    · have hb1 : Aligned b := vo.al b hb
      have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b hb (slotWord_inOS hO hx h)
      have hvsR := RS.vs b hb
      rw [mem_wr_ne' alw hb1 (Ne.symm ne), wS.mem_eq hb1 hns, ← hs1, mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, hx, Or.inl ⟨_, _, _, c0⟩⟩))))))
    · rw [x, hv3] at h
      exact absurd h (by decide)
    · rw [x, hv3] at h
      exact absurd h (by decide)
    · rw [x, ← hdTab]
      unfold vspace.ADDR_MASK dTabA dAddrA layout.PPTR_BASE
      rfl
    · rw [hPtr j hj]
      exact UP.inv j hj
  -- the wrapper's side facts
  have hN := bxi_nodes E1.sys.ent.bxi
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hok : CapObjOkA Z (.PageTable ptr true asid1 va) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have hM : MapAlikeA (.PageTable ptr true asid1 va) (capA st s1 (cslotAddrA cte)) := by rw [c1]; exact .pt ..
  have hirq : CapOkA (stUpdA σ σ.curThread x' .restart).interruptIrqNode cte
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA asid1, wv)))) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x' .restart).kheap cte.1 = some o ∧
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
    obtain ⟨o, ac, hko, hco, hrel⟩ := obj
    have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr false asid0 va0 := c1
    rw [e] at hko
    rw [c1'] at hrel
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco with rfl | ⟨_, _, _, rfl⟩
    · cases hrel.2
    · cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT
      (some (asidOfA asid1, wv)))) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e),
      fun _ _ _ e => by cases e; exact fun h => absurd hwlt (not_lt.2 h.1)⟩
  have main := JStage3A.of_capVsFrameGA (J := J1) (hptw := Or.inl (PtSetA.map (show capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr false asid0 va0 from c1)))
    (hS := fun _ _ _ q0 _ _ _ hq => by
      refine ⟨Set.mem_insert_of_mem _ hq.1, ?_⟩
      by_cases e : q0 = ptr
      · subst e; rw [Function.update_self]; omega
      · rw [Function.update_of_ne e]; exact hq.2)
    (hT2 := fun _ _ _ _ _ _ _ h => h)
    (hpt := fun q0 _ _ h => by
      injection h with h1
      subst h1
      exact Or.inl ⟨Set.mem_insert _ _, by rw [Function.update_self]; omega⟩) (S1' := insert ptr Z.S1) (T2' := Z.T2)
    (Zl' := Function.update Z.Lv ptr nL) (Sh2' := Z.Sh2) (Tb' := insert ptr Z.S1 ∪ T) (Lv' := LvR)
    (Q := fun s' a' σ'' hw => s' = L.wr s2 (peAF p i) v ∧ a' = a3 ∧ σ'' = σ' ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h) hM hok hirq hsci (Pj := True) (fun _ _ _ _ _ e => by cases e; exact Or.inr ⟨UP.nt, fun h => hS2 (Or.inl h)⟩)
    (fun s2' σ2' hs2 hσ2' HSs' wc jxP hst2 hcx => by
      have es : s2' = s2 := okinj (hs2.symm.trans hsc)
      subst es
      have eσ : σ2' = σ2 := setCap_detA hσ2' hσ2
      subst eσ
      obtain ⟨J3, -, -, -, -⟩ := hMJ hTr0 hnul0 J.tabS1 ⟨hS2, hY⟩
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vP : VsR (L.ksb s1) Pt (peAF p i) := vsW_pageA link (Or.inr (Or.inl hp)) hi
      have offT : ∀ t ∈ Z.T, (peAF p i).val < t.val ∨ t.val + 4096 ≤ (peAF p i).val := fun t ht => by
        have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
        exact (q.omega _ (vr.om _ vP)).2.1 t hth
      have osk3 : OSKeep st OS s2' (L.wr s2' (peAF p i) v) :=
        osKeep_ofA hO fun w' hw' hin => wP.mem_eq hw' (fun e => vr.os w' (e ▸ vP) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have hnew : capA st (L.wr s2' (peAF p i) v) (cslotAddrA cte) = .PageTable ptr true asid1 va := by
        rw [osk3.capA hx, hcx']
      have hkeep : ∀ u ∈ OS, u ≠ cslotAddrA cte → capA st (L.wr s2' (peAF p i) v) u = capA st s1 u := fun u hu e => by
        rw [osk3.capA hu, hco u hu e]
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2' u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx']; exact hM
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG wc
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2' (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have hk2p' : σ2'.kheap (specPtr p) = some (.archObj (.pageTable t0)) := hk2p
      have HS2 : VsSpecA σ2' σ' := VsSpecA.of_ptStoreA hk2p' (hσp ▸ hunq)
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem (L.wr s2' (peAF p i) v) (wa t K) = L.mem s2' (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hvv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine wP.mem_eq (field_aligned hta (by omega) h8) (fun e => ?_)
        have := offT t ht
        rw [← e] at this
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2' (L.wr s2' (peAF p i) v) t := fun t ht => by
        refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
        · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
        · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
      have hj7' := hj7
      obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
      have hBw : ∀ b, (SlotWordA (cslotAddrA cte) b ∨ b = peAF p i) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hsl' | rfl
        · have hal : Aligned b := by rcases hsl' with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal (Or.inr ⟨slotWord_inOS hO hx hsl', Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
        · exact Or.inl (Or.inl (vr.om _ vP))
      have hsp : ∀ q', SchedPageA st { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } OS
          (L.wr s2' (peAF p i) v) q' → SchedPageA st Z OS s1 q' :=
        fun q' h => SchedPageA.backPtMapA hx c1 hnew hkeep h
      have hks31 : L.ksb (L.wr s2' (peAF p i) v) = L.ksb s1 := hks3.trans hks1.symm
      have hcpu31 : L.cpu (L.wr s2' (peAF p i) v) = L.cpu s1 := hcpu3.trans hcpu1.symm
      have G := JStage3A.keepGhostA (hw := Z.hw) (s' := L.wr s2' (peAF p i) v) J1 hks31 hcpu31
      have hptr : ptr ∈ Pt := link ptr (by
        unfold SchedPageA
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, Or.inl ⟨_, _, _, c1⟩⟩)))))))
      have hptrV : ∀ j : U64, j.val < 512 → VsR (L.ksb s1) Pt (peAF ptr j) := fun j hj =>
        Or.inl ⟨ptr, hptr, core.num.U64.wrapping_mul j 8#u64, by rw [wm8_valA hj]; omega,
          by rw [wm8_valA hj]; omega, rfl⟩
      have hvsF : ∀ b, VsFootA Z.Pp (insert ptr Z.S1) Z.Y (L.ksb s1) b →
          VsFootA Z.Pp Z.S1 Z.Y (L.ksb s1) b ∨ ∃ j : U64, j.val < 512 ∧ b = peAF ptr j := by
        intro b hb
        cases hb with
        | asid j hj => exact Or.inl (.asid j hj)
        | pool q0 j hq hj => exact Or.inl (.pool q0 j hq hj)
        | pt q0 j hq hj =>
          rcases Set.mem_insert_iff.1 hq with rfl | hq
          · exact Or.inr ⟨j, hj, rfl⟩
          · exact Or.inl (.pt q0 j hq hj)
        | high q0 j hq hj => exact Or.inl (.high q0 j hq hj)
      have h12 : ∃ q0 z, H q0 = some (.other z) ∧ q0.val ≤ ptr.val ∧ ptr.val + 4096 ≤ q0.val + 2 ^ z :=
        ⟨ptr, 12, hH12, le_refl _, by norm_num⟩
      have hunm9 : UnmPtSpecA st ({ Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } : XSetsA)
          m OS (L.wr s2' (peAF p i) v) σ' := by
        have hv' : L.mem (L.wr s2' (peAF p i) v) (peAF p i) = v := L.mem_wr_same alw
        have hz : ∀ u ∈ OS, ∀ q, ((∃ a w, capA st (L.wr s2' (peAF p i) v) u = .PageTable q false a w) ∨
            ∃ a, capA st (L.wr s2' (peAF p i) v) u = .Pml4 q false a) → q ≠ p := by
          intro u hu q hc e
          subst e
          apply hv0
          obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, R7f⟩ := hj7
          obtain ⟨_, _, _, _, _, _, _, _, R2f, -, -⟩ := R7f
          have ho : (core.num.U64.wrapping_mul i 8#u64).val < 4096 ∧
              (core.num.U64.wrapping_mul i 8#u64).val % 8 = 0 := by rw [wm8_valA hi]; omega
          rw [← hv']
          rcases hc with ⟨a', w', hc⟩ | ⟨a', hc⟩
          · exact R2f.core.lookup.zr u hu q 4096 (Or.inl ⟨rfl, a', w', hc⟩) _ ho.1 ho.2
          · exact R2f.capRefs.nativeEmpty u hu q a' hc _ ho.1 ho.2
        have keepC : ∀ u ∈ OS, ∀ c, capA st (L.wr s2' (peAF p i) v) u = c → (∀ q a w, c = .PageTable q false a w ∨
            c = .Pml4 q false a ∨ c = .Ept q 0#u64 false a w ∨ c = .HighVSpace q false a → capA st s1 u = c) := by
          intro u hu c hc q a' w hk0
          by_cases e : u = cslotAddrA cte
          · subst e
            rw [hnew] at hc
            rw [← hc] at hk0
            rcases hk0 with h | h | h | h <;> cases h
          · rw [← hkeep u hu e]; exact hc
        obtain ⟨tp1, kp1, -⟩ := R0.pt p hp
        have hpk1 : (stUpdA σ σ.curThread x' .restart).kheap (specPtr p) = some (.archObj (.pageTable tp1)) :=
          stUpd_keep hk kp1 (fun _ h => by cases h)
        refine UnmPtSpecA.ofOneTableA (Z := Z) (Pt := Pt) (p := p) (i := i) hpa hi J.j.1.ext.xal R0.yal
          (fun r hr e => (J.j.1.ext.pgd _ (Or.inr ⟨r, hr, Or.inr rfl⟩)).1 (Or.inr (Or.inl (e ▸ hp))))
          (fun y hy e => R0.ytb y hy (e ▸ hp)) (fun u hu => ?_) (fun u hu q a' w hc => ?_) (fun u hu q a' hc => ?_)
          keepC (fun q hq j hj hne => ?_) link (fun q h => TabOffA.regrowA hks31 hcpu31 h) (fun q ao hne h => ?_)
          hpk1 (fun u hu q a' hc => ?_)
          (fun r hr e => (J.j.1.ext.pgd _ (Or.inr ⟨r, hr, Or.inl rfl⟩)).1 (Or.inr (Or.inl (e ▸ hp)))) J1.unmPt
        · by_cases hs0 : IsSlotA Z.th u
          · exact J1.j.capObj hs0
          · rw [hnul u hu hs0]
            exact CapObjOkA.null Z
        · by_cases e : u = cslotAddrA cte
          · subst e
            rw [c1] at hc
            injection hc with h1
            subst h1
            exact ⟨Nat.mod_eq_zero_of_dvd UP.al, hpn⟩
          · have hc3 : capA st (L.wr s2' (peAF p i) v) u = .PageTable q false a' w := by rw [hkeep u hu e]; exact hc
            refine ⟨?_, hz u hu q (Or.inl ⟨a', w, hc3⟩)⟩
            rw [hOS1.capA hu] at hc
            have hunm : UnmCap (capA st s u) q 4096 := Or.inl ⟨rfl, a', w, hc⟩
            obtain ⟨z, hzz, hh⟩ := R2J.core.lookup.vh.1 u hu q 4096 hunm
            have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hzz.symm.trans (by norm_num))
            have := J.sys.ent.heap.align q _ hh
            rw [hz12] at this
            exact this
        · have hs0 : IsSlotA Z.th u := Classical.byContradiction fun h => by rw [hnul u hu h] at hc; cases hc
          have hok0 : CapObjOkA Z (capA st s1 u) := J1.j.capObj hs0
          rw [hc] at hok0
          exact R0.al_mod (hok0.2.2.2.1 q false a' rfl).1
        · have hv'' : VsR (L.ksb s1) Pt (peAF q j) := Or.inl ⟨q, hq, core.num.U64.wrapping_mul j 8#u64,
            by rw [wm8_valA hj]; omega, by rw [wm8_valA hj]; omega, rfl⟩
          rw [wP.mem_eq (vr.al _ hv'') hne]
          exact (writesIn_setCapA al_x al_x8 hs2).mem_eq (vr.al _ hv'')
            (fun h => vr.os _ hv'' (slotWord_inOS hO hx h))
        · obtain ⟨msr, e⟩ := hms
          rw [e, hσp]
          show (ptSetA σ2' (specPtr p) t').kheap q = _
          rw [ptSetA_kheap, if_neg hne]
          exact HSs'.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
        · by_cases e : u = cslotAddrA cte
          · subst e; rw [c1] at hc; cases hc
          · exact hz u hu q (Or.inr ⟨a', by rw [hkeep u hu e]; exact hc⟩)
      refine ⟨_, a3, σ', Z.hw, fun b => b = peAF p i, Ac',
        ⟨wP, fun Pt'' Ub'' vr'' link'' b e => by rw [e]; exact vsW_pageA link'' (Or.inr (Or.inl hp)) hi,
          fun b e hbuf => J1.bufOff.page b hbuf p (Or.inr (Or.inl hp))
            (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi]; omega) (by rw [wm8_valA hi]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J3,
          ⟨⟨J1.sys.ent.heap, hbx, hO, hus, hty, by rw [hks3]; exact E0.sys.ent.ksw⟩, hsl⟩, hvok, hbv,
          W7.inv_of_capw J1.sq (wS.trans wP) hBw, ac'.case.po, ?_, ?_, hunm9,
          ⟨J1.bufOff.os, fun b hb hf => ?_, fun b hb q' hq' => J1.bufOff.page b hb q' (hsp q' hq'), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e =>
            ⟨ht, hO, r, x1, x2, x3, x4, by rw [hkeep _ hO (fun e1 => by rw [e1, c1] at e; cases e)]; exact e⟩⟩,
          J7A.growPtMapA hx hnew (fun _ h => h) hj7,
          fun h p0 bytes hp0 => h p0 bytes (JointObjectA.shrinkS1A hH12 hp0), fun h => ⟨h.vcpu, h.reply, h.asid, h.tvcpu, h.vcDeadRun, h.replyTcb⟩,
          fun h => ⟨fun u hu q0 b0 fi hc p0 bytes hp0 => h.obj u hu q0 b0 fi hc p0 bytes (JointObjectA.shrinkS1A hH12 hp0),
            h.ks, h.idle, h.sep⟩,
          fun h => h,
          ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, fun b hb => ?_, G.1.ext⟩, Set.subset_union_left,
          fun p0 hp0 => ?_, ⟨fun p0 hp0 => ?_, G.2.2.1.roots⟩, fun b hb => ?_, fun q0 hq0 => ?_,
          ⟨fun q0 hq0 j hj hf => G.2.2.2.2.2.mem q0 hq0 j hj (FootA.monoA
            (Z := extZA { Z with hw := Z.hw, S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL })
            rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) hf), G.2.2.2.2.2.obj⟩, hsy⟩,
        rfl, rfl, rfl, rfl⟩
      · obtain ⟨msr, e⟩ := hms
        rw [e, hσp]
        rfl
      · intro q0 dv pg h
        obtain ⟨msr, e⟩ := hms
        have hne : q0 ≠ specPtr p := fun e' => by rw [e', hk2p'] at h; cases h
        rw [e, hσp]
        show (ptSetA σ2' (specPtr p) t').kheap q0 = _
        rw [ptSetA_kheap, if_neg hne]
        exact h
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
        rcases hvsF b hf with hf | ⟨j, hj, e⟩
        · exact J1.bufOff.vs b hb hf
        · exact J1.bufOff.page b hb ptr (by
            unfold SchedPageA
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, Or.inl ⟨_, _, _, c1⟩⟩)))))))
            (core.num.U64.wrapping_mul j 8#u64) (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega)
            (by rw [e]; rfl)
      · rw [hks31] at hb
        rcases hvsF b hb with hf | ⟨j, hj, e⟩
        · have := G.1.vs b (by rw [hks31]; exact hf)
          exact this
        · subst e
          refine ⟨fun h => UP.os j hj h, fun t ht => UP.tcb j hj t ht⟩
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
        rcases hvsF b hb with hf | ⟨j, hj, e⟩
        · exact J1.vsVc b hf
        · rw [e]; exact vr.vc _ (hptrV j hj)
      · rcases Set.mem_insert_iff.1 hq0 with e | hq0
        · rw [e]; exact TabOffA.regrowA hks3 hcpu3 ((J.unmPt.pt _ hx ptr asid0 va0 c0).off)
        · exact TabOffA.regrowA hks31 hcpu31 (J1.tabS1 q0 hq0))
  obtain ⟨_, _, s3', a3', σ3', hw, P, Ac'', -, hσk, HSsk, HSvk, -, -, Jf, e1, e2, e3, e4⟩ := main
  subst e1 e2 e3 e4
  exact ⟨x', iv, _, Ac'', insert ptr Z.S1 ∪ T, LvR, nL, hk, hset', hD, hperf, Jf, (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩

end

end

end Fl4ProofsA64.P3
