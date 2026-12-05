/-
P3 (aarch64, A64-P3 Untyped; lead 04:55Z item 2): **MakePool's perform with the dead-object drop**, a sibling of
`makePool_perform_jA` (`P3/AsidCtrlTopA`, unchanged).

`makePool_perform_jA` needs `DeadDrop4KA` of the record it starts from. Here the record may still hold dead objects of
the childless parent untyped: they are dropped first (`utDrop_topA` with `utDropC_of`), `makePool_perform_jA` runs on
the dropped record, and its spec outcome is one of the spec perform from the undropped state, because `perform`
starts with `delete_objects`, which drops the same objects.

Named premises:
* [J] `zb` (`UtZombieA`): a `Zombie`'s count fits its object (`P3/UtSysPlaceA`, which derives from it the `SysPlace`
  over the dropped heap and slot set).
* [S] `othT`, `othC`: B, another core's current thread and current SC are not in the retyped page.
* [W] decode site: `RS` (with `SymL` [J]), `Dp` (`DecPre` re-read at the parent untyped), `P`, and `hdc` (the
  destination CNode is one a CNode cap names).
-/
import Fl4ProofsA64.P3.UtDropCA
import Fl4ProofsA64.P3.AsidCtrlTopA
import Fl4ProofsA64.P3.UtSysPlaceA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Spec: `delete_objects` after a drop -/

private theorem ut_nd_congrA {σ' α β : Type} (m : NonDet σ' α) (f : α → NonDet σ' β) {s t : σ'} (h : m s = m t) :
    NonDet.bind m f s = NonDet.bind m f t := by
  unfold NonDet.bind
  rw [h]

/-- Dropping a region's objects first does not change `delete_objects` of that region. -/
theorem ut_deleteObjects_dropA (ptr : Word) (bits : Nat) (σ : State Unit) :
    deleteObjects (Z := Unit) ptr bits (detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} σ) =
      deleteObjects (Z := Unit) ptr bits σ := by
  have key : ∀ ms : MachineState,
      detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1}
          { detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} σ with machineState := ms } =
        detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} { σ with machineState := ms } := by
    intro ms
    have k : (detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1}
          (detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} σ)).kheap =
        (detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} σ).kheap := by
      funext x
      unfold detype
      dsimp only
      split_ifs <;> rfl
    exact congrArg (fun h => ({ σ with kheap := h, machineState := ms } : State Unit)) k
  have run : ∀ t : State Unit, deleteObjects (Z := Unit) ptr bits t =
      ({r | ∃ ms ∈ (freeMemory ptr bits t.machineState).1,
          r = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} { t with machineState := ms.2 })},
        (freeMemory ptr bits t.machineState).2) := by
    intro t
    have e : deleteObjects (Z := Unit) ptr bits t =
        NonDet.bind (NonDet.bind (NonDet.gets fun s : State Unit => s.machineState) fun ms =>
          NonDet.bind (NonDet.selectF (freeMemory ptr bits ms)) fun r =>
            NonDet.bind (NonDet.modify fun st : State Unit => { st with machineState := r.2 }) fun _ => NonDet.pure r.1)
          (fun _ => NonDet.modify (detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1})) t := by
      unfold deleteObjects doMachineOp
      rfl
    rw [e]
    apply Prod.ext
    · apply Set.ext
      intro r
      constructor
      · intro h
        simp only [NonDet.bind, NonDet.gets, NonDet.selectF, NonDet.modify, NonDet.pure, Set.mem_singleton_iff,
          Set.mem_ofPred_eq] at h
        obtain ⟨x, ⟨y, hy, z, ⟨hz, ez⟩, w, ew, hx⟩, hr⟩ := h
        subst hy
        subst ew
        subst hx
        refine ⟨z.1, hz, ?_⟩
        rw [hr, ez]
      · rintro ⟨ms, hms, rfl⟩
        simp only [NonDet.bind, NonDet.gets, NonDet.selectF, NonDet.modify, NonDet.pure, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        exact ⟨(ms.1, { t with machineState := ms.2 }),
          ⟨_, rfl, (ms, t), ⟨hms, rfl⟩, _, rfl, rfl⟩, rfl⟩
    · apply propext
      simp [NonDet.bind, NonDet.gets, NonDet.selectF, NonDet.modify, NonDet.pure]
  rw [run, run]
  have em : (detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} σ).machineState = σ.machineState := rfl
  rw [em]
  simp only [key]

/-- The spec's MakePool perform does not see a drop of its page's objects. -/
theorem ut_makePool_dropA (frame : Word) (dest parent : CslotPtr) (base : Asid) (σ : State Unit) :
    (fl4ArchPerformInvocation (Z := Unit)
        (.spec (.invokeASIDControl (.makePool frame dest parent base)))).run
          (detype {x | frame ≤ x ∧ x ≤ frame + 2 ^ pageBits - 1} σ) =
      (fl4ArchPerformInvocation (Z := Unit)
        (.spec (.invokeASIDControl (.makePool frame dest parent base)))).run σ := by
  have h : performAsidControlInvocation (Z := Unit) (.makePool frame dest parent base)
        (detype {x | frame ≤ x ∧ x ≤ frame + 2 ^ pageBits - 1} σ) =
      performAsidControlInvocation (Z := Unit) (.makePool frame dest parent base) σ := by
    unfold performAsidControlInvocation
    exact ut_nd_congrA _ _ (ut_deleteObjects_dropA frame pageBits σ)
  unfold fl4ArchPerformInvocation archPerformInvocation archNoReturn
  exact ut_nd_congrA _ _ (ut_nd_congrA _ _ h)

/-- A thread update commutes with a drop that keeps the thread. -/
theorem ut_detype_updA {D : Set ObjRef} {σ : State Unit} {t : ObjRef} {x : Tcb} (ht : t ∉ D) (st' : ThreadState) :
    stUpdA (detype D σ) t x st' = detype D (stUpdA σ t x st') := by
  unfold stUpdA setObjA detype
  refine congrArg (fun k => ({ σ with kheap := k } : State Unit)) (funext fun q => ?_)
  by_cases e : q = t
  · subst e
    simp [ht]
  · simp [Function.update_of_ne e]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The reachable VSpace pages grow with the pool candidates. -/
theorem utVsPtA_monoA {P Q Tb : Set U64} {Lv : U64 → Nat} {s : S} (h : P ⊆ Q) :
    utVsPtA st P Tb Lv s ⊆ utVsPtA st Q Tb Lv s := by
  have hp : PoolSet st P s ⊆ PoolSet st Q s := fun _ x => ⟨h x.1, x.2⟩
  have hr : ∀ p, VsReach st (PoolSet st P s) ∅ Lv s p → VsReach st (PoolSet st Q s) ∅ Lv s p := fun p r => by
    induction r with
    | hr hR => exact .hr hR
    | root0 hq ho h8 hn h0 => exact .root0 (hp hq) ho h8 hn h0
    | root2 hq ho h8 h2 => exact .root2 (hp hq) ho h8 h2
    | step _ hl ho h8 h3 ih => exact .step ih hl ho h8 h3
  exact Set.union_subset_union hp fun _ x => ⟨x.1, hr _ x.2⟩

set_option maxHeartbeats 2000000 in
/-- **MakePool's perform with the drop** (module docstring). -/
theorem makePool_perform_dropA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    {parent dest : CslotPtr} {frame fi i base : U64}
    (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
    (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hcd : capA st s (cslotAddrA dest) = .Null)
    (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64) (hbase : base.val = i.val * 512)
    (hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s
      (.Untyped frame 12#u64 fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex (cslotAddrA parent))
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s →
      specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA frame 12)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA frame 12)
    (hn : nA.val = fl4A64Platform.s2IpaBits) :
    (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let s2 ← obj.Slot.set_cap st (cslotAddrA parent) s1 (.Untyped frame 12#u64 4096#u64 false)
      let s3 ← st.clear_free s2 frame 4096#u64
      let s4 ← cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest)
      let s5 ← vspace.set_asid_table st s4 i frame
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a)) ⦃ res =>
        ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ∃ σ' rv, (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
            (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run σ1).1 ∧
          ∃ Z' : XSetsA,
            res = (.Ok (), res.2.1, a) ∧
            Z' = { dropZA (utDA frame 12) Z with Pp := insert frame (dropZA (utDA frame 12) Z).Pp, G := Z'.G } ∧
            JAtZAX (L := L) AR Z' res.2.1 a σ' (dropMA (utDA frame 12) m) ∧
            TreeA st (dropSetA (utDA frame 12) OS) Z'.G.chains Z'.G.par res.2.1 ∧
            (CarryA (dropZA (utDA frame 12) Z) (L.mem s) (detype (utDA frame 12) σ) →
              CarryA Z' (L.mem res.2.1) σ') ∧
            -- (vsx-D D1) what the full-record lift needs: the dropped record, its decode site, the dead-drop
            -- fact, the slots, and MakePool's exposed footprint/spec shape from the dropped restart state
            JStage3A st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) (dropSetA (utDA frame 12) OS) U Ac
              (dropSetA (utDA frame 12) Pp) Tb Lv ia ie (dropSetA (utDA frame 12) N) (dropSetA (utDA frame 12) E)
              (dropSetA (utDA frame 12) Rp) (dropBfA (utDA frame 12) Bf) stack κ n (J5A st)
              (J7A st (J7R2A st ar nA)) s a (detype (utDA frame 12) σ) (dropMA (utDA frame 12) m) ∧
            RsSiteA (L := L) (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) (dropSetA (utDA frame 12) OS) Ac
              (dropSetA (utDA frame 12) Pp) Tb Lv s ∧
            DeadDrop4KA (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) frame fi ∧
            AbsSlotA (dropThA (utDA frame 12) Z.th) parent ∧ AbsSlotA (dropThA (utDA frame 12) Z.th) dest ∧
            MakePoolExpoA st (dropHA (utDA frame 12) H) (dropSetA (utDA frame 12) OS) s res.2.1
              (detype (utDA frame 12) σ1) σ' parent dest frame i base ∧
            -- (group J5) J5's MDB facts at the grown ghost
            (MdbInvA st Z'.G.chains Z'.G.par res.2.1 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z'.G.chains res.2.1 ∧
              HandlersActiveA st Z'.G.chains res.2.1) ⦄ := by
  have e12 : (12#u64 : U64).val = 12 := rfl
  have hcap : obj.Slot.cap st (cslotAddrA parent) s = ok (.Untyped frame 12#u64 fi false) := by rw [capA_eq, hcp]
  have C := utDropC_of J Dp P hcap hnc RS.sym (by rw [e12]; exact othT) (by rw [e12]; exact othC) hn
  have top := utDrop_topA J C
  rw [e12] at C top
  obtain ⟨J', Y'⟩ := top
  have hxO : cslotAddrA parent ∈ OS := P.src
  have P3 : PlaceA Z.th (L.ksb s) := J.j.1.place
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  -- the parent and destination slots are kept
  have xS : IsSlotA Z.th (cslotAddrA parent) := hAp.isSlot P3
  have xS' : IsSlotA (dropThA (utDA frame 12) Z.th) (cslotAddrA parent) := by
    by_contra h
    have := C.gone _ hxO xS h
    rw [hcp] at this
    cases this
  have xK : specPtr (cslotAddrA parent) ∉ utDA frame 12 := C.slotOff _ xS'
  obtain ⟨-, -, hfi⟩ := J.sys.sysl.sys.ur.utv J.sys.sysl.sys.stz.1.1 hxO hcp
  rw [e12] at hfi
  have hpar : parent.1 ∉ utDA frame 12 := by
    obtain ⟨q, k, hk, h1, h2⟩ := ut_ownerA P3 (th' := dropThA (utDA frame 12) Z.th)
      (fun _ _ h => (dropThA_someA.1 h).2) xS'
    obtain ⟨kq, hq⟩ := dropThA_someA.1 hk
    obtain ⟨q', e, hv⟩ := AbsSlotA.v P3 hAp
    obtain ⟨j, kd, hkd, hj, hval⟩ : ∃ j, SlotVA Z.th (cslotAddrA parent) q' j := by
      rcases hv with ⟨-, hv⟩ | ⟨-, i', -, -, hv⟩
      · exact ⟨_, hv⟩
      · exact ⟨_, hv⟩
    have eq : q' = q := by
      by_contra ne
      rcases P3.apart q' q kd k hkd hq ne with g | g <;> omega
    rw [e, eq]
    exact kq
  have hdest : dest.1 ∉ utDA frame 12 := by
    obtain ⟨y, hy, q, r, gs, g, hc, e⟩ := hdc
    have yS : IsSlotA Z.th y := by
      by_contra h
      rw [J.j5.2.2 y hy h] at hc
      cases hc
    have yS' : IsSlotA (dropThA (utDA frame 12) Z.th) y := by
      by_contra h
      have := C.gone y hy yS h
      rw [hc] at this
      cases this
    have := C.noCap y yS'
    rw [show capAtA (L.mem s) y = capA st s y from rfl, hc] at this
    rw [e]
    exact this
  have hAp' : AbsSlotA (dropThA (utDA frame 12) Z.th) parent := absSlot_dropA.2 ⟨hAp, hpar⟩
  have hAd' : AbsSlotA (dropThA (utDA frame 12) Z.th) dest := absSlot_dropA.2 ⟨hAd, hdest⟩
  have E' := J'.toJEntA
  have RS' : RsSiteA (L := L) (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) (dropSetA (utDA frame 12) OS) Ac
      (dropSetA (utDA frame 12) Pp) Tb Lv s :=
    { pl := by
        obtain ⟨Rq', Nt', h⟩ := utSysPlace_recA J Dp P hcap hnc J.zombieBnd (D := utDA frame 12) (by rw [e12]; exact C.heapB)
          (by rw [e12]; exact C.slotsB)
        exact ⟨Rq', Nt', _, _, h⟩
      sym := Y'
      run := RS.run
      cur := RS.cur
      vs := fun b hb => RS.vs b (hb.imp (fun h => ptw_mono (utVsPtA_monoA
        (show dropSetA (utDA frame 12) Pp ⊆ Pp from fun _ h => h.1)) h) id)
      vc := fun v hv => RS.vc v hv.1
      sub := J'.j5.2.1 }
  have hT' : OffAsE (dropZA (utDA frame 12) Z).Pp (dropZA (utDA frame 12) Z).S1 (dropZA (utDA frame 12) Z).X
      (dropZA (utDA frame 12) Z).Y (dropZA (utDA frame 12) Z).T2 (L.ksb s) := by
    intro q j hj h
    refine hT q j hj ?_
    rcases h with h | h
    · rcases h with h | ⟨r, hr, e⟩
      · exact Or.inl (Or.inl h.1)
      · exact Or.inl (Or.inr ⟨r, hr.1, e⟩)
    · rcases h with h | h | ⟨y, hy, e⟩
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inr (Or.inr (Or.inr ⟨y, hy.1, e⟩))
  have hTr' : TreeA st (dropSetA (utDA frame 12) OS) (dropZA (utDA frame 12) Z).G.chains
      (dropZA (utDA frame 12) Z).G.par s :=
    J'.j.1.cdt.tree.grow J'.j5.2.1 fun y hy h => J'.j5.2.2 y hy h
  have hD : DeadDrop4KA (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) frame fi := by
    have hRin : RegionIn H frame.val (frame.val + 2 ^ 12) := C.regionIn
    have mem : ∀ z : U64, frame.val ≤ z.val → z.val < frame.val + fi.val → specPtr z ∈ utDA frame 12 := by
      intro z h1 h2
      have hpal := (J.sys.sysl.sys.ur.utv J.sys.sysl.sys.stz.1.1 hxO hcp).1
      rw [e12] at hpal
      have hpfit : frame.val + 2 ^ 12 ≤ 2 ^ 64 := al_fit hpal (by omega) frame.bv.isLt
      have hwf : SpNoOvA frame 12 := by
        obtain ⟨ac, -, hr⟩ := ut_absRelA J.j.1.st hAp
        have h := hr.1
        rw [show capAtA (L.mem s) (cslotAddrA parent) = capA st s (cslotAddrA parent) from rfl, hcp] at h
        exact h
      exact (utD_memA (by omega) hpfit (ut_spNoOvA (by omega) hwf) z).2 ⟨h1, by omega⟩
    refine utDrop_deadDropA mem ?_ ?_
    · rcases J.idleAnchor _ hxO frame 12#u64 fi false hcp with g | g
      · exact Or.inl g
      · exact Or.inr (by rw [e12] at g; omega)
    · rintro q bytes (⟨e, -⟩ | ⟨e, -⟩ | ⟨kind, hk, e⟩ | ⟨k, hk, e⟩)
      · omega
      · omega
      · rw [e]
        cases kind with
        | cnode r => exact Nat.two_pow_pos _
        | tcb => decide
        | other z => exact J.thPos q z hk
      · rw [e]; exact Nat.two_pow_pos _
  have main := makePool_perform_jA (L := L) E' RS' hT' (fun y hy j hj => hYAs y hy.1 j hj) hTr' J'.j5.2.2
    (fun y hy => hcO y hy.1) (parent := parent) (dest := dest) (frame := frame) (fi := fi) (i := i) (base := base)
    hAp' hAd' hcp hnc hcd hi hfree hbase hD
  refine WP.spec_mono main fun res h => ?_
  obtain ⟨σ1d, hst, σ', rv, hrun, Z', hres, hPp, hJ, hTree, hC, hX⟩ := h
  -- the spec's restart on both records
  have curK : σ.curThread ∉ utDA frame 12 := C.curThread
  obtain ⟨Rp0, Nt0, extra0, sp0, hP0⟩ := RS.pl
  obtain ⟨xT, hkT, -, hst0, -⟩ := J.toJEntA.restartA hP0 RS.sym RS.run RS.cur RS.vs RS.vc
  obtain ⟨Rp1, Nt1, extra1, sp1, hP1⟩ := RS'.pl
  obtain ⟨xT', hkT', -, hst1, -⟩ := E'.restartA hP1 RS'.sym RS'.run RS'.cur RS'.vs RS'.vc
  have exT : xT' = xT := by
    change (if σ.curThread ∈ utDA frame 12 then none else σ.kheap σ.curThread) = some (.tcb xT') at hkT'
    rw [ite_eq_right curK, hkT] at hkT'
    injection hkT' with h1
    injection h1 with h2
    exact h2.symm
  have eσ : σ1d = detype (utDA frame 12) (stUpdA σ σ.curThread xT .restart) := by
    have h := hst.symm.trans hst1
    have h1 := (Prod.mk.inj h).1
    have h3 := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 h1)
    simp only at h3
    rw [h3, exT]
    exact ut_detype_updA curK _
  have eD : utDA frame 12 = {x | specPtr frame ≤ x ∧ x ≤ specPtr frame + 2 ^ pageBits - 1} := rfl
  refine ⟨_, hst0, σ', rv, ?_, Z', hres, hPp, hJ, hTree, hC, J', RS', hD, hAp', hAd', ?_⟩
  · rw [eσ, eD, ut_makePool_dropA] at hrun
    exact hrun
  · rw [eσ] at hX
    exact ⟨hX.1, hX.2 J'.j5.1⟩

end

end

end Fl4ProofsA64.P3
