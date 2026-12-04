/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMASIDPoolAssign` arm** for the three root kinds (a Stage-1
root, a Stage-2 root, a high window). FL4's decode restarts the thread, rewrites the root cap as mapped at the free
ASID and writes `root ||| tag` into the pool; l4v's `perform_asid_pool_invocation` (or the Ext assign) does the same.
The relation's ghost sets are kept; the record's tables / depths become those of the final-state J7 joined with `Z.S1`
(`P3/Stage3VsTyPostA`). The shape is `of_capVsFrameGA` with the pool word as the only VSpace write.

* `SchedPageA.backAssignA`: no scheduler page is added by the rewrite to a mapped root cap.
* `UnmPtSpecA.ofAssignA`: J9 across the cap rewrite and the pool write.
* **`JStage3A.asidAssignA`**: arm hypotheses are FL4's decode-success facts (the ASID table names the pool, the pool
  search finds an offset, the extra cap is an unassigned root) and `fin`: `SysL`, `BXI` at some `Ac'`, `UserOK` and J7
  at the final state. The root's emptiness (`UnmRootAssignA`) is derived from the record's J9.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.VsAssignA
import Fl4ProofsA64.P3.Stage3CapVsFrameGA
import Fl4ProofsA64.P3.Stage3ArmPtUnmXA
import Fl4ProofsA64.P3.Stage3VsTyPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem poolSetA_getO {σ : Fl4SpecA64.State Unit} {p : U64} {f : Fl4SpecA64.AsidPool} {q : Fl4SpecA64.ObjRef}
    (h : q ≠ specPtr p) : (poolSetA σ p f).kheap q = σ.kheap q := by
  simp [poolSetA, setObjA, Function.update_of_ne h]

/-- **No scheduler page is added** by rewriting an unassigned root cap as assigned. -/
theorem SchedPageA.backAssignA {Z : XSetsA} {OS : Set U64} {s s' : S} {x root oldAsid oldVa asid q : U64}
    {k : ExtRootKind} (hx : x ∈ OS) (hold : capA st s x = assignUnmappedA k root oldAsid oldVa)
    (hnew : capA st s' x = assignMappedA k root asid) (hkeep : ∀ u ∈ OS, u ≠ x → capA st s' u = capA st s u)
    (h : SchedPageA st Z OS s' q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, ?_⟩))))))
    by_cases e : u = x
    · subst e
      rw [hnew] at h
      rw [hold]
      cases k with
      | stage1 =>
        rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, -⟩ | ⟨y, a', h, -⟩
        · cases h
        · injection h with h1
          subst h1
          exact Or.inr (Or.inl ⟨false, oldAsid, rfl⟩)
        · cases h
        · cases h
        · cases h
      | stage2 =>
        rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, -⟩ | ⟨y, a', h, -⟩
        · cases h
        · cases h
        · simp [assignMappedA] at h
        · simp [assignMappedA] at h
        · cases h
      | high =>
        rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, -⟩ | ⟨y, a', h, -⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · simp [assignMappedA] at h
    · rw [hkeep u hu e] at h
      exact h

/-- **J9 across ASIDPool Assign**: an unmapped cap after is an unchanged one, and its tables are not the pool. -/
theorem UnmPtSpecA.ofAssignA {Z : XSetsA} {OS Pt : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {p i : U64} (hp : p.val % 4096 = 0) (hi : i.val < 512)
    (hS1al : ∀ q ∈ Z.S1, q.val % 4096 = 0) (hxal : ∀ r ∈ Z.X, 8192 ∣ r.val) (hyal : ∀ y ∈ Z.Y, 8192 ∣ y.val)
    (hxup : ∀ r ∈ Z.X, wa r 4096#u64 ≠ p) (hyup : ∀ y ∈ Z.Y, wa y 4096#u64 ≠ p)
    (hobj : ∀ u ∈ OS, CapObjOkA Z (capA st s u))
    (hptal : ∀ u ∈ OS, ∀ q a v, capA st s u = .PageTable q false a v → q.val % 4096 = 0)
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ q a v, c = .PageTable q false a v ∨ c = .Pml4 q false a ∨
      c = .Ept q 0#u64 false a v ∨ c = .HighVSpace q false a → capA st s u = c))
    (hword : ∀ q ∈ Pt, ∀ j : U64, j.val < 512 → peAF q j ≠ peAF p i → L.mem s' (peAF q j) = L.mem s (peAF q j))
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt) (hk : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hset : ∀ q ao, q ≠ specPtr p → σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    {f : Fl4SpecA64.AsidPool} (hpk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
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
  have neO : ∀ q ao, σ.kheap (specPtr q) = some (.archObj ao) → (∀ g, ao ≠ .asidPool g) → q ≠ p := by
    intro q ao hq hn e
    rw [e, hpk] at hq
    injection hq with h1
    injection h1 with h2
    exact hn f h2.symm
  have tab : ∀ ty q, q ∈ Pt → q.val % 4096 = 0 → UnmTabA st Z m s σ ty q → UnmTabA st Z m s' σ' ty q :=
    fun ty q hq ha h => by
      obtain ⟨t, k1, k2, k3⟩ := h.spec
      have ne : q ≠ p := neO q _ k1 (fun _ e => by cases e)
      exact ⟨fun j hj => by rw [words q hq ha ne j hj]; exact h.inv j hj,
        ⟨t, hset _ _ (ne_sp q ne) k1, k2, k3⟩, h.off.of_ksA hk hcpu⟩
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have o := hbk u hu _ hc q asid va (Or.inl rfl)
    have hq : q.val % 4096 = 0 := hptal u hu q asid va o
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) hq (h.pt u hu q asid va o)
  · have o := hbk u hu _ hc q asid 0#u64 (Or.inr (Or.inl rfl))
    have hok := hobj u hu
    rw [o] at hok
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (hS1al q (hok.2.2.2.1 q false asid rfl).1) (h.vs u hu q asid o)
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
    have n0 : q ≠ p := neO q _ k1 (fun _ e => by cases e)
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
    have n0 : q ≠ p := neO q _ k1 (fun _ e => by cases e)
    refine ⟨fun j hj => ?_, l, hset _ _ (ne_sp q n0) k1, k2⟩
    rw [words _ l1 a1 (hyup q hqY) j hj]; exact h0.inv j hj

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMASIDPoolAssign` arm** (module docstring). -/
theorem JStage3A.asidAssignA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (p base : U64)
    (hpool : capA st s (cslotAddrA cte) = .AsidPool p base)
    (length buf : U64) (block call cd fp : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (dst : Fl4SpecA64.CslotPtr) (hd : AbsSlotA Z.th dst) (hex : vspace.extra ex 0#usize = ok (some (cslotAddrA dst)))
    (k : Fl4SpecA64.ExtRootKind) (root oldAsid oldVa : U64)
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
    (htab : ∀ hi : U64, hi.val = base.val / 512 → L.mem s (atAF (L.ksb s) hi) = p) (hp0 : p ≠ 0#u64)
    (i : U64) (hsearch : vspace.decode_loop1 st s base p 0#u64 = ok i) (hfull : i ≠ 512#u64)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) →
      syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
        (.AsidPool p base) block call cd fp buf ex = ok (core.result.Result.Ok (), s3, a) →
      (.ok ([] : List Fl4SpecA64.Data), σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m)
    -- [J] (record edit #8) a high window's header copies the kernel's level-0 entries, so assigning it reaches the
    -- kernel tables; no record fact keeps the tracked buffers off them
    (hKt : k = .high → ∀ s3 : S, syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length
        (cslotAddrA cte) (.AsidPool p base) block call cd fp buf ex = ok (core.result.Result.Ok (), s3, a) →
      ∀ (T : Set U64) (Lv' : U64 → Nat), VsTyR st (L.ksb s3) (PoolSet st Pp s3) ∅ (Z.S1 ∪ T) Lv' s3 →
      ∀ b, BufW Bf b → ¬ VsR (L.ksb s3) (utVsPtA st Pp (Z.S1 ∪ T) Lv' s3) b) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (Ac' Tb' : Set U64) (Lv' : U64 → Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
        (.AsidPool p base) block call cd fp buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (∀ (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef) (c0 : Fl4SpecA64.CslotPtr)
          (rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)),
        (.ok (assignInvA k (specPtr p) dst (asidOfA (wa base i))), σ) ∈ ((fl4ArchDecodeInvocation (Z := Unit)
          calling (archL .armASIDPoolAssign) args xSlot c0 (.asidPoolCap (specPtr p) (asidOfA base))
          ((.archObjectCap (assignRootCapA k (specPtr root) none), dst) :: rest)).run σ).1) ∧
      (.ok ([] : List Fl4SpecA64.Data), σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb' Lv' ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have E0 := J.toJEntA
  have hA := hd.isSlot E0.j.1.place
  have hx : cslotAddrA dst ∈ OS := RS.sub _ hA
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  -- the pool cap and the ASID table
  obtain ⟨_, _, hbase, _⟩ := StateRelA.getAbsA E0.j.1.st hab
  change CapWfA (capA st s (cslotAddrA cte)) at hbase
  rw [hpool] at hbase
  have hb : base.val < 65536 := hbase.1
  obtain ⟨hi, hshr, hv⟩ := shrA base 9#u64 512 (by decide) rfl
  have hhi : hi.val < 128 := by omega
  have hq := htab hi hv
  have hm : hi &&& 127#u64 = hi :=
    UScalar.eq_of_val_eq (by rw [and_maskA _ 7 _ rfl]; exact Nat.mod_eq_of_lt hhi)
  have hread := asid_table_eq (st := st) s hi
  rw [hm] at hread
  have h0 : L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 := by rw [hq]; exact hp0
  have ht := E0.j.1.vs.table hi hhi
  rw [hv, ← asidHi_eqA hb] at ht
  change Fl4SpecA64.asidTable σ (Fl4SpecA64.asidHighBitsOf (asidOfA base)) = _ at ht
  rw [optPtrA_ne h0, hq] at ht
  have hpP : p ∈ Z.Pp := hq ▸ E0.j.1.vs.tmem hi hhi h0
  have hactP : ActivePoolA (L.mem s) (L.ksb s) p := ⟨hp0, hi, hhi, hq⟩
  obtain ⟨f, hk, hpool0⟩ := E0.j.1.vs.pool p hpP
  have hpoolE := hpool0 hactP
  -- the search
  have hS := assign_searchA (st := st) s base p
  rw [hsearch, WP.spec_ok] at hS
  obtain ⟨hiLe, -, hfree⟩ := hS
  have hi512 : i.val < 512 := Nat.lt_of_le_of_ne hiLe (fun h => hfull (UScalar.eq_of_val_eq h))
  obtain ⟨hasid, hentry⟩ := hfree hi512
  obtain ⟨_, h16, hmask⟩ := assign_sumA hbase hi512
  have hPoolOff := E0.poolOff hi
  rw [hread, hq, WP.spec_ok] at hPoolOff
  have w : PoolW st H Z.Cs OS s (peAF p i) := by
    simpa only [hmask, peAF] using hPoolOff hp0 (wa base i)
  have hf := (assign_free_iffA hbase hi512 (hpoolE i hi512)).2 ⟨hasid, hentry⟩
  have hDec := (assignDec_memA (assignInvA k (specPtr p) dst) ht hk hf).1
  rw [assign_asidA hbase hi512] at hDec
  -- the unassigned root is empty (J9)
  have hunm : UnmRootAssignA k (L.mem s) σ root := by
    cases k with
    | stage1 =>
      have h0 := J.unmPt.vs _ hx root oldAsid hcap
      obtain ⟨t, k1, -, k3⟩ := h0.spec
      exact ⟨h0.inv, t, k1, k3⟩
    | stage2 =>
      have h0 := J.unmPt.s2 _ hx root oldAsid oldVa hcap
      exact ⟨h0.inv, h0.spec⟩
    | high =>
      have h0 := J.unmPt.hv _ hx root oldAsid hcap
      exact ⟨h0.inv, h0.spec⟩
  -- the new cap
  have hOld : CapRt.EncWf (assignUnmappedA k root oldAsid oldVa) :=
    hcap ▸ (CapRt.decodeF_encWf _ _ : CapRt.EncWf (capA st s (cslotAddrA dst)))
  obtain ⟨hEnc, hrel, habs, hshape, -⟩ := assignCapFactsA k hOld h16
  have hOldObj := E0.j.capObj hA
  change CapObjOkA Z (capA st s (cslotAddrA dst)) at hOldObj
  rw [hcap] at hOldObj
  have hObj := CapObjOkA.of_shapeA hshape hOldObj (fun _ => by cases k <;> trivial)
  have hn1 : assignMappedA k root (wa base i) ≠ .Null := by cases k <;> intro h <;> cases h
  have hn0 : assignUnmappedA k root oldAsid oldVa ≠ .Null := by cases k <;> intro h <;> cases h
  -- restart and the cap write
  obtain ⟨x, s2, σ2, hkx, hrestart, hrestartS, hs, hsS, Hs, hks, R, hcpu2, hw2, -, -⟩ :=
    restart_setcapJA E0 RS dst hd hx hEnc hrel
  obtain ⟨x', hkx', heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have exx : x' = x := by rw [hkx] at hkx'; cases hkx'; rfl
  subst exx
  have hks1 : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  have sA : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; exact field_aligned (E0.sq.tcbs _ E0.sq.curT) (by simp) (by simp)
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks1 hcpu1 hs hw2 hrestart
  have c1 : capA st s1 (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa := (hOS1.capA hx).trans hcap
  have E1 := J1.toJEntA
  -- the pool at the post-cap state
  have htyR := TyKeepA.stUpdA (ts := .restart) hkx
  have hk1 : (stUpdA σ σ.curThread x' .restart).kheap (specPtr p) = some (.archObj (.asidPool f)) := by
    have hn : specPtr p ≠ σ.curThread := fun e => by rw [e, hkx] at hk; cases hk
    simp [stUpdA, setObjA, Function.update_of_ne hn, hk]
  have hk2 := Hs.keep hk1 (fun _ _ e => by cases e) (fun _ e => by cases e)
  obtain ⟨hkind, hent⟩ := assignRootWordA E0 hd k hcap
  -- the FL4 run
  have hm8 : i * 8#u64 = ok (core.num.U64.wrapping_mul i 8#u64) := by
    apply eq_of_spec_fd
    step as ⟨y, hy⟩
    apply UScalar.eq_of_val_eq
    rw [wm8_valA hi512]
    simpa [Nat.mul_comm] using hy
  have hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
      (.AsidPool p base) block call cd fp buf ex = ok (core.result.Result.Ok (),
        L.wr s2 (peAF p i) (root ||| assignTagWordA k), a) := by
    rw [decodeAssignRunA ar s a k root p base oldAsid oldVa cte dst length buf block call cd fp ex hex hcap]
    unfold assignFl4A
    have hne : (p != p) = false := by simp
    rw [asidLowA, hshr, bind_ok, hread, bind_ok, hq, if_neg hp0]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hsearch, bind_ok, if_neg hfull]
    simp only [lift, bind_ok, bind_tc_ok, hmask, hm8]
    rw [hrestart, bind_ok, hs, bind_ok, L.write_eq, bind_ok]
    rfl
  -- the spec run
  obtain ⟨ac, hg, heqc⟩ := getCap_eqA E1.j.1.st hd
  change CapEqA (capA st s1 (cslotAddrA dst)) ac at heqc
  rw [c1] at heqc
  have hac : ac = .archObjectCap (assignRootCapA k (specPtr root) none) := by
    rw [← habs]; exact (heqc.eq_abs (by cases k <;> simp [assignUnmappedA])).symm
  subst hac
  have hget : (.archObjectCap (assignRootCapA k (specPtr root) none), stUpdA σ σ.curThread x' .restart) ∈
      (Fl4SpecA64.getCap (Z := Unit) dst (stUpdA σ σ.curThread x' .restart)).1 := by rw [hg]; rfl
  have hlo : Fl4SpecA64.asidLowBitsOf (asidOfA (wa base i)) = BitVec.ofNat 9 i.val := by
    have hh := congrArg UScalar.val hmask
    rw [and_maskA _ 9 _ rfl] at hh
    exact (asidLo_eqA h16).trans (congrArg (BitVec.ofNat 9) hh)
  have hperfAt : ∀ τ : Fl4SpecA64.State Unit, τ.kheap (specPtr p) = some (.archObj (.asidPool f)) →
      ((), τ) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (assignRootCapA k (specPtr root)
        (some (asidOfA (wa base i))))) dst (stUpdA σ σ.curThread x' .restart)).1 →
      (.ok ([] : List Fl4SpecA64.Data), poolSetA τ p (Function.update f (BitVec.ofNat 9 i.val)
        (poolEntA (root ||| assignTagWordA k)))) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run (stUpdA σ σ.curThread x' .restart)).1 := by
    intro τ hτ hτS
    have hstore := storePool_runA hτ (asidOfA (wa base i)) (some (.asidPoolVSpace (specPtr root)))
    rw [hlo] at hstore
    exact assignPerformA k (specPtr p) (specPtr root) dst (asidOfA (wa base i)) hget hτS
      (by rw [hstore, hent]; rfl)
  -- the final-state facts, and the record's new typing
  obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x' _ _ hkx hdec (hperfAt σ2 hk2 hsS)
  have al_x : Aligned (cslotAddrA dst) := hO.al0 hx
  have al_x8 : Aligned (wa (cslotAddrA dst) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
  have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s) := J.vsOk
  have hnA : ¬ AsW (L.ksb s) (peAF p i) := E0.vsLeafA.2.2 p hpP i hi512
  have hks3 : L.ksb (L.wr s2 (peAF p i) (root ||| assignTagWordA k)) = L.ksb s := (L.ksb_wr _ _ _).trans hks
  have hcpu3 : L.cpu (L.wr s2 (peAF p i) (root ||| assignTagWordA k)) = L.cpu s :=
    (L.cpu_wr _ _ _).trans hcpu2
  have wS := writesIn_setCapA al_x al_x8 hs
  have hAsK : ∀ b, AsW (L.ksb s) b → L.mem (L.wr s2 (peAF p i) (root ||| assignTagWordA k)) b = L.mem s b := by
    intro b hb
    have hb1 : Aligned b := vo.al b (Or.inr hb)
    have hns : ¬ SlotWordA (cslotAddrA dst) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
    have hvsR := RS.vs b (Or.inr hb)
    rw [mem_wr_ne' w.al hb1 (fun e => hnA (e ▸ hb)), wS.mem_eq hb1 hns, ← hs1,
      mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
  have htbl : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem (L.wr s2 (peAF p i) (root ||| assignTagWordA k))
        (wa (L.ksb (L.wr s2 (peAF p i) (root ||| assignTagWordA k))) o) ≠ 0#u64 →
      L.mem (L.wr s2 (peAF p i) (root ||| assignTagWordA k))
        (wa (L.ksb (L.wr s2 (peAF p i) (root ||| assignTagWordA k))) o) ∈ Pp := by
    intro o h1 h2 h8 hne
    have e : L.mem (L.wr s2 (peAF p i) (root ||| assignTagWordA k))
        (wa (L.ksb (L.wr s2 (peAF p i) (root ||| assignTagWordA k))) o) = L.mem s (wa (L.ksb s) o) := by
      rw [hks3]; exact hAsK _ ⟨o, h1, h2, h8, rfl⟩
    rw [e] at hne ⊢
    exact (J.sys.ent.vs.tbl o h1 h2 h8 hne).1
  obtain ⟨T, Lv', hty, hvok⟩ := vsPost_of_j7A (S1 := Z.S1) hj7 htbl
  -- the wrapper
  have hN := bxi_nodes E1.sys.ent.bxi
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hptal : ∀ u ∈ OS, ∀ q a v, capA st s1 u = .PageTable q false a v → q.val % 4096 = 0 := by
    intro u hu q a' v hc
    rw [hOS1.capA hu] at hc
    have hunm : UnmCap (capA st s u) q 4096 := Or.inl ⟨rfl, a', v, hc⟩
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, R7⟩ := J.j7
    obtain ⟨_, _, _, _, _, _, _, _, R2, -, -⟩ := R7
    obtain ⟨z, hz, hH⟩ := R2.core.lookup.vh.1 u hu q 4096 hunm
    have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hz.symm.trans (by norm_num))
    have := J.sys.ent.heap.align q _ hH
    rw [hz12] at this
    exact this
  have hirq : CapOkA (stUpdA σ σ.curThread x' .restart).interruptIrqNode dst
      (.archObjectCap (assignRootCapA k (specPtr root) (some (asidOfA (wa base i))))) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases k <;> cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x' .restart).kheap dst.1 = some o ∧
        Fl4SpecA64.capOf o dst.2 = some ac ∧ CapRelA (capAtA (L.mem s1) (cslotAddrA dst)) ac := by
      obtain ⟨o, idx⟩ := dst
      obtain ⟨p0, e1, hc | ⟨ht', i0, hi0, e2⟩⟩ := hd
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk0, -, hr⟩ := J1.j.1.st.cnode p0 _ hc
        obtain ⟨ac, hac, hrel0⟩ := hr idx rfl
        exact ⟨_, ac, hk0, hac, hrel0⟩
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk0, hr⟩ := J1.j.1.st.tcb p0 ht'
        obtain ⟨ac, hac, hrel0⟩ := hr i0 hi0
        refine ⟨_, ac, hk0, hac, ?_⟩
        unfold cslotAddrA; rw [ofBl_tcbIdx i0 (by unfold tcbSlotsA at hi0; omega)]; exact hrel0
    obtain ⟨o, ac, hko, hco, hrel0⟩ := obj
    have c1' : capAtA (L.mem s1) (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa := c1
    rw [e] at hko
    rw [c1'] at hrel0
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco with rfl | ⟨_, _, _, rfl⟩
    · obtain ⟨-, h2⟩ := hrel0
      cases k <;> simp [assignUnmappedA, CapEqA, absCapA] at h2
    · obtain ⟨-, h2⟩ := hrel0
      cases k <;> simp [assignUnmappedA, CapEqA, absCapA] at h2
  have hsci : NoIdleCapV m n (.archObjectCap (assignRootCapA k (specPtr root) (some (asidOfA (wa base i))))) :=
    ⟨fun _ _ e => (by cases k <;> cases e), fun _ e => (by cases k <;> cases e), fun _ _ _ e => (by cases k <;> cases e)⟩
  have hM : MapAlikeA (assignMappedA k root (wa base i)) (capA st s1 (cslotAddrA dst)) := by
    rw [c1]
    cases k with
    | stage1 => exact .pml4 ..
    | stage2 => exact .ept ..
    | high => exact .hv ..
  have main := JStage3A.of_capVsFrameGA (hS := fun _ h => h) (hT2 := fun _ h => h) (hpt := fun _ _ _ h => by cases k <;> cases h) (J := J1) (S1' := Z.S1) (T2' := Z.T2) (Zl' := Z.Lv) (Sh2' := Z.Sh2)
    (Tb' := Z.S1 ∪ T) (Lv' := Lv')
    (Q := fun s' a' σ' hw => s' = L.wr s2 (peAF p i) (root ||| assignTagWordA k) ∧ a' = a ∧
      (.ok ([] : List Fl4SpecA64.Data), σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run (stUpdA σ σ.curThread x' .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    dst hd hEnc hrel hTr hnul hn1 (by rw [c1]; exact hn0) hM hObj hirq hsci
    (fun s2' σ2' hs2 hσ2 HSs wc jx hcx => by
      have es : s2' = s2 := okinj (hs2.symm.trans hs)
      subst es
      have hk2' := HSs.keep hk1 (fun _ _ e => by cases e) (fun _ e => by cases e)
      have hperf := hperfAt σ2' hk2' hσ2
      have hjks : L.ksb s2' = L.ksb s := hks
      have halN := FootNA.aligned E0.j.1 (bxi_nodes E0.sys.ent.bxi) E0.scAl E0.ap.vcAl
      have hvc := RS.vc
      have hOSt := E0.stOffA hvc
      have hcpw : ∀ b, FootNA (L := L) Z s1 b → L.mem s2' b = L.mem s1 b := fun b hb =>
        wc.mem_eq (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl) b hb)
          (footNOff_ksA rfl rfl (footN_offA E1) b hb)
      have hVsMem : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s2' b = L.mem s b := fun b hb => by
        rw [hcpw b (.vs b (by rw [hks1]; exact hb)), ← hs1,
          mem_wr_ne' sA (halN _ (.vs b hb)) (Ne.symm (hOSt.vs b hb))]
      have hExtMem : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s2' b = L.mem s b := fun b hb => by
        rw [hcpw b (.ext b hb), ← hs1, mem_wr_ne' sA (halN _ (.ext b hb)) (Ne.symm (hOSt.ext b hb))]
      have hzero := assignBankZeroA E0 hbase hhi hv hp0 hq hasid jx.1.vs HSs.asid
      have hunmVs2 : (tagA (root ||| assignTagWordA k) = 0 → (root ||| assignTagWordA k) ≠ 0#u64 →
          ((∀ j : U64, j.val < 512 → dBitA (L.mem s2' (peAF (untagA (root ||| assignTagWordA k)) j)) 0 = false) ∧
          ∀ t, σ2'.kheap (specPtr (untagA (root ||| assignTagWordA k))) = some (.archObj (.pageTable t)) →
            ∀ j : U64, j.val < 512 → Fl4SpecA64.ptApply t j.bv = .invalidPTE)) ∧
        (tagA (root ||| assignTagWordA k) = 2 →
          ((∀ j : U64, j.val < 512 →
              dBitA (L.mem s2' (peAF (wa (untagA (root ||| assignTagWordA k)) 4096#u64) j)) 0 = false) ∧
          ∀ l1, σ2'.kheap (specPtr (untagA (root ||| assignTagWordA k))) = some (.archObj (.ext (.highVSpace l1))) →
            ∀ j : Fin 512, l1 j = .invalidPTE)) := by
        cases k with
        | stage1 =>
          have hrootS1 : root ∈ Z.S1 := (hOldObj.2.2.2.1 root false oldAsid rfl).1
          obtain ⟨ht', hu⟩ := assignTagA (tag := assignTagWordA .stage1) (E0.j.1.vs.al_mod hrootS1) (by decide)
          obtain ⟨hinv0, t0, hkt0, het0⟩ := hunm
          have hkt2 := HSs.keep (stUpd_keep hkx hkt0 (fun _ h => by cases h)) (fun _ _ h => by cases h)
            (fun _ h => by cases h)
          refine ⟨fun _ _ => ?_, fun ht2 => by rw [ht'] at ht2; cases ht2⟩
          rw [hu]
          refine ⟨fun j hj => by rw [hVsMem _ (.pt root j hrootS1 hj)]; exact hinv0 j hj, fun t hkt => ?_⟩
          rw [hkt2] at hkt; cases hkt; exact het0
        | stage2 =>
          have hrootX : root ∈ Z.X := hOldObj.2.1 root 0#u64 false oldAsid oldVa rfl
          have hr : root.val % 4096 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E0.j.1.ext.xal root hrootX))
          obtain ⟨ht', -⟩ := assignTagA (tag := assignTagWordA .stage2) hr (by decide)
          exact ⟨fun ht0 _ => (by rw [ht'] at ht0; cases ht0), fun ht2 => (by rw [ht'] at ht2; cases ht2)⟩
        | high =>
          have hrootY : root ∈ Z.Y := hOldObj.2.2.1 root false oldAsid rfl
          have hr : root.val % 4096 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E0.j.1.vs.yal root hrootY))
          obtain ⟨ht', hu⟩ := assignTagA (tag := assignTagWordA .high) hr (by decide)
          obtain ⟨hinv0, l1, hkl0, hel0⟩ := hunm
          have hkl2 := HSs.keep (stUpd_keep hkx hkl0 (fun _ h => by cases h)) (fun _ _ h => by cases h)
            (fun _ h => by cases h)
          refine ⟨fun ht0 _ => (by rw [ht'] at ht0; cases ht0), fun _ => ?_⟩
          rw [hu]
          refine ⟨fun j hj => by rw [hVsMem _ (.high root j hrootY hj)]; exact hinv0 j hj, fun l1' hkl => ?_⟩
          rw [hkl2] at hkl; cases hkl; exact hel0
      have hunmS2' : tagA (root ||| assignTagWordA k) = 1 →
          ((∀ j : U64, j.val < 1024 → dBitA (L.mem s2' (peAF (untagA (root ||| assignTagWordA k)) j)) 0 = false) ∧
          ∀ es, σ2'.kheap (specPtr (untagA (root ||| assignTagWordA k))) = some (.archObj (.ext (.stage2Root es))) →
            ∀ j : Fin 1024, es j = .invalidPTE) := by
        cases k with
        | stage1 =>
          have hrootS1 : root ∈ Z.S1 := (hOldObj.2.2.2.1 root false oldAsid rfl).1
          obtain ⟨ht', -⟩ := assignTagA (tag := assignTagWordA .stage1) (E0.j.1.vs.al_mod hrootS1) (by decide)
          exact fun ht1 => by rw [ht'] at ht1; cases ht1
        | stage2 =>
          have hrootX : root ∈ Z.X := hOldObj.2.1 root 0#u64 false oldAsid oldVa rfl
          have hr : root.val % 4096 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E0.j.1.ext.xal root hrootX))
          obtain ⟨-, hu⟩ := assignTagA (tag := assignTagWordA .stage2) hr (by decide)
          obtain ⟨hinv0, es0, hke0, hee0⟩ := hunm
          have hke2 := HSs.keep (stUpd_keep hkx hke0 (fun _ h => by cases h)) (fun _ _ h => by cases h)
            (fun _ h => by cases h)
          intro _
          rw [hu]
          refine ⟨fun j hj => by
            rw [hExtMem _ (rootFootE hrootX (E0.j.1.ext.xal root hrootX) hj)]; exact hinv0 j hj, fun es hke => ?_⟩
          rw [hke2] at hke; cases hke; exact hee0
        | high =>
          have hrootY : root ∈ Z.Y := hOldObj.2.2.1 root false oldAsid rfl
          have hr : root.val % 4096 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E0.j.1.vs.yal root hrootY))
          obtain ⟨ht', -⟩ := assignTagA (tag := assignTagWordA .high) hr (by decide)
          exact fun ht1 => by rw [ht'] at ht1; cases ht1
      obtain ⟨J3, -, -⟩ := assign_write_jointA E0 RS jx hjks hcpu2 hpP hi512 w hk2' hkind hzero hunmVs2 hunmS2'
      -- the writes
      have wP : WritesIn st s2' (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) (fun b => b = peAF p i) :=
        (writesIn_wr w.al).mono fun b hb => hb
      have wS' := writesIn_setCapA al_x al_x8 hs2
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vP : VsR (L.ksb s1) Pt (peAF p i) := vsW_pageA link (Or.inl hpP) hi512
      have offT : ∀ t ∈ Z.T, (peAF p i).val < t.val ∨ t.val + 4096 ≤ (peAF p i).val := fun t ht' => by
        have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht'
        exact (q.omega _ (vr.om _ vP)).2.1 t hth
      have osk3 : OSKeep st OS s2' (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) :=
        osKeep_ofA hO fun w' hw' hin => wP.mem_eq hw' (fun e => vr.os w' (e ▸ vP) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have hnew : capA st (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) (cslotAddrA dst) =
          assignMappedA k root (wa base i) := by rw [osk3.capA hx, hcx']
      have hkeep : ∀ u ∈ OS, u ≠ cslotAddrA dst →
          capA st (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) u = capA st s1 u := fun u hu e => by
        rw [osk3.capA hu, hco u hu e]
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2' u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA dst
        · subst e; rw [hcx']; exact hM
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht' =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht', 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG wc
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2' (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht' =>
        fld t (by rw [J1.tcbs]; exact ht') 3512#u64 (by simp) (by simp) (by simp)
      have HS2 : VsSpecA σ2' (poolSetA σ2' p (Function.update f (BitVec.ofNat 9 i.val)
          (poolEntA (root ||| assignTagWordA k)))) := by
        refine ⟨rfl, fun q0 => ?_, fun _ _ h => h⟩
        by_cases e : q0 = specPtr p
        · subst e
          exact Or.inr ⟨_, _, hk2', by simp [poolSetA, setObjA]; rfl, fun _ h => (by cases h),
            fun _ h => (by cases h)⟩
        · exact Or.inl (poolSetA_getO e)
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) (wa t K) = L.mem s2' (wa t K) := by
        intro t ht' K hK' h8
        have hta := J1.sr.core.tcbs t ht'
        have hvv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine wP.mem_eq (field_aligned hta (by omega) h8) (fun e => ?_)
        have := offT t ht'
        rw [← e] at this
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2' (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) t :=
        fun t ht' => by
          refine ⟨tw t ht' _ (by simp) (by simp), ?_, ?_⟩
          · rw [sbWordA_eq]; exact tw t ht' _ (by simp) (by simp)
          · rw [sbWordA8_eq]; exact tw t ht' _ (by simp) (by simp)
      have hj7' := hj7
      obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
      have hBw : ∀ b, (SlotWordA (cslotAddrA dst) b ∨ b = peAF p i) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hsl' | rfl
        · have hal : Aligned b := by rcases hsl' with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal (Or.inr ⟨slotWord_inOS hO hx hsl', Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
        · exact Or.inl (Or.inl (vr.om _ vP))
      have hsp : ∀ q', SchedPageA st Z OS (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) q' →
          SchedPageA st Z OS s1 q' := fun q' h => SchedPageA.backAssignA hx c1 hnew hkeep h
      have hks31 : L.ksb (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) = L.ksb s1 := hks3.trans hks1.symm
      have hcpu31 : L.cpu (L.wr s2' (peAF p i) (root ||| assignTagWordA k)) = L.cpu s1 := hcpu3.trans hcpu1.symm
      have G := JStage3A.keepGhostA (hw := Z.hw) (s' := L.wr s2' (peAF p i) (root ||| assignTagWordA k)) J1 hks31 hcpu31
      have hunm9 : UnmPtSpecA st Z m OS (L.wr s2' (peAF p i) (root ||| assignTagWordA k))
          (poolSetA σ2' p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA (root ||| assignTagWordA k)))) := by
        have hk1p : (stUpdA σ σ.curThread x' .restart).kheap (specPtr p) = some (.archObj (.asidPool f)) := hk1
        refine UnmPtSpecA.ofAssignA (Pt := Pt) (p := p) (i := i) (Nat.mod_eq_zero_of_dvd (E0.j.1.vs.pal p hpP)) hi512
          (fun _ h => E0.j.1.vs.al_mod h) E0.j.1.ext.xal E0.j.1.vs.yal
          (fun r hr e => (E0.j.1.ext.pgd _ (Or.inr ⟨r, hr, Or.inr rfl⟩)).1 (Or.inl (e ▸ hpP)))
          (fun y hy e => E0.j.1.ext.ypp y hy (e ▸ hpP))
          (fun u hu => by
            by_cases hs0 : IsSlotA Z.th u
            · exact J1.j.capObj hs0
            · rw [hnul u hu hs0]
              exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
                fun _ _ _ h => (by cases h), trivial⟩) hptal (fun u hu c hc qq asid va hk0 => ?_)
          (fun qq hqq j hj hne => ?_) link hks31 hcpu31 (fun qq ao hne h => ?_) hk1p J1.unmPt
        · by_cases e : u = cslotAddrA dst
          · subst e
            rw [hnew] at hc
            rw [← hc] at hk0
            rcases hk0 with h | h | h | h <;> cases k <;> simp [assignMappedA] at h
          · rw [← hkeep u hu e]; exact hc
        · have hv' : VsR (L.ksb s1) Pt (peAF qq j) := Or.inl ⟨qq, hqq, core.num.U64.wrapping_mul j 8#u64,
            by rw [wm8_valA hj]; omega, by rw [wm8_valA hj]; omega, rfl⟩
          rw [wP.mem_eq (vr.al _ hv') hne]
          exact wS'.mem_eq (vr.al _ hv') (fun h => vr.os _ hv' (slotWord_inOS hO hx h))
        · rw [poolSetA_getO hne]
          exact HSs.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
      have hbv : ∀ b, BufW Bf b → ¬ VsR (L.ksb (L.wr s2' (peAF p i) (root ||| assignTagWordA k)))
          (utVsPtA st Pp (Z.S1 ∪ T) Lv' (L.wr s2' (peAF p i) (root ||| assignTagWordA k))) b := by
        cases k with
        | high => exact hKt rfl _ hdec T Lv' hty
        | stage1 =>
          have hrootS1 : root ∈ Z.S1 := (hOldObj.2.2.2.1 root false oldAsid rfl).1
          have hr : root.val % 4096 = 0 := E0.j.1.vs.al_mod hrootS1
          obtain ⟨ht', -⟩ := assignTagA (tag := assignTagWordA .stage1) hr (by decide)
          have hv : root ||| assignTagWordA .stage1 = root :=
            UScalar.eq_of_val_eq (by rw [UScalar.val_or]; simp [assignTagWordA])
          have x : L.mem (L.wr s2' (peAF p i) (root ||| assignTagWordA .stage1)) (peAF p i) = root := by
            rw [L.mem_wr_same w.al, hv]
          have h3 : root &&& 3#u64 = 0#u64 := by
            apply UScalar.eq_of_val_eq
            rw [UScalar.val_and]
            rw [hv] at ht'
            exact (Nat.and_two_pow_sub_one_eq_mod root.val 2).trans ht'
          have hpr : p ≠ root := fun e => by
            obtain ⟨t, kt, -⟩ := E0.j.1.vs.pt root hrootS1
            rw [← e, hk] at kt
            cases kt
          refine bufVs_leafA (x := peAF p i) (r := root) J.bufOff J.bufVs J.sys.ent.vs hty hks3 hAsK
            (fun b hb ne => ?_) (Or.inr (Or.inl hrootS1)) (fun _ _ => x) (fun h => ?_) (fun h => ?_)
            (fun j hj => ?_)
          · have hb1 : Aligned b := vo.al b hb
            have hns : ¬ SlotWordA (cslotAddrA dst) b := fun h => vo.os b hb (slotWord_inOS hO hx h)
            have hvsR := RS.vs b hb
            rw [mem_wr_ne' w.al hb1 (Ne.symm ne), wS.mem_eq hb1 hns, ← hs1, mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
          · rw [x, h3] at h
            exact absurd h (by decide)
          · rw [x, h3] at h
            exact absurd h (by decide)
          · have ne : peAF p i ≠ peAF root j := fun e =>
              hpr (peAF_injA (Nat.mod_eq_zero_of_dvd (E0.j.1.vs.pal p hpP)) hr hi512 hj e).1
            have ar' : Aligned (peAF root j) := peAF_alignedA hr hj
            rw [mem_wr_ne' w.al ar' ne, hVsMem _ (.pt root j hrootS1 hj)]
            exact hunm.1 j hj
        | stage2 =>
          have hrootX : root ∈ Z.X := hOldObj.2.1 root 0#u64 false oldAsid oldVa rfl
          have hr : root.val % 4096 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E0.j.1.ext.xal root hrootX))
          obtain ⟨ht', -⟩ := assignTagA (tag := assignTagWordA .stage2) hr (by decide)
          have x : L.mem (L.wr s2' (peAF p i) (root ||| assignTagWordA .stage2)) (peAF p i) =
              root ||| assignTagWordA .stage2 := L.mem_wr_same w.al
          have h3 : (root ||| assignTagWordA .stage2) &&& 3#u64 = 1#u64 := by
            apply UScalar.eq_of_val_eq
            rw [UScalar.val_and]
            exact (Nat.and_two_pow_sub_one_eq_mod (root ||| assignTagWordA .stage2).val 2).trans ht'
          refine bufVs_growA J.bufOff J.bufVs hks3 fun q hq => ?_
          have same : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → b ≠ peAF p i →
              L.mem (L.wr s2' (peAF p i) (root ||| assignTagWordA .stage2)) b = L.mem s b := fun b hb ne => by
            have hb1 : Aligned b := vo.al b hb
            have hns : ¬ SlotWordA (cslotAddrA dst) b := fun h => vo.os b hb (slotWord_inOS hO hx h)
            have hvsR := RS.vs b hb
            rw [mem_wr_ne' w.al hb1 (Ne.symm ne), wS.mem_eq hb1 hns, ← hs1, mem_wr_ne' sA hb1 (Ne.symm hvsR.2)]
          have g := utVsPtA_wrA (N := ∅) (x := peAF p i) J.sys.ent.vs hty (poolSet_asidA hks3 hAsK) same
            (fun _ h => by rw [x, h3] at h; exact absurd h (by decide))
            (fun h => by rw [x, h3] at h; exact absurd h (by decide))
            (fun h => by rw [x, h3] at h; exact absurd h (by decide))
            (fun _ h => absurd h (Set.notMem_empty _)) hq
          exact Or.inl (g.resolve_right (Set.notMem_empty _))
      refine ⟨_, a, _, Z.hw, fun b => b = peAF p i, Ac',
        ⟨wP, fun Pt'' Ub'' vr'' link'' b e => by rw [e]; exact vsW_pageA link'' (Or.inl hpP) hi512,
          fun b e hbuf => J1.bufOff.page b hbuf p (Or.inl hpP)
            (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi512]; omega) (by rw [wm8_valA hi512]; omega)
            (by rw [e]; rfl),
          HS2, rfl, ?_, J3,
          ⟨⟨J1.sys.ent.heap, hbx, hO, hus, hty, by rw [hks3]; exact E0.sys.ent.ksw⟩, hsl⟩, hvok, hbv,
          W7.inv_of_capw J1.sq (wS'.trans wP) hBw, ac'.case.po, ?_, ?_, hunm9,
          ⟨J1.bufOff.os, fun b hb => by rw [hks31]; exact J1.bufOff.vs b hb,
            fun b hb q' hq' => J1.bufOff.page b hb q' (hsp q' hq'), J1.bufOff.vcw⟩,
          hj7, fun h => h, fun h => h, fun h => h, fun h => h,
          G.1, Set.subset_union_left, G.2.1, G.2.2.1, G.2.2.2.1, G.2.2.2.2.1, G.2.2.2.2.2, hsy⟩,
        rfl, rfl, hperf, rfl⟩
      · intro q0 dv pg h
        have hne : q0 ≠ specPtr p := fun e => by rw [e, hk2'] at h; cases h
        rw [poolSetA_getO hne]; exact h
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
          (fun t ht' => (J1.j.1.thT t).2 ht') HSs ib (fun t ht' => hMs2 _ (sbS t ht'))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht' q' sz' rr dv' m' e' a'' v' h => by
          by_cases e1 : sbWordA t = cslotAddrA dst
          · rw [e1, hnew] at h; cases k <;> cases h
          · rw [hkeep _ (sbS t ht') e1] at h
            have hn := J1.bufNative t ht'
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn))
  obtain ⟨s2'', σ2'', s3, a3, σ3, hw, P, Ac'', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, e3, ea, hperf, hhw⟩ := main
  subst hhw e3 ea
  refine ⟨x', _, σ3, Ac'', Z.S1 ∪ T, Lv', hkx, hset, hdec, fun calling args xSlot c0 rest => ?_, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩
  rw [specDecodeAssignA]
  exact hDec

end

end

end Fl4ProofsA64.P3
