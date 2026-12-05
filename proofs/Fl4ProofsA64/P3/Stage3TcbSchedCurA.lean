/-
P3 (aarch64, A64-P3 Stage 4, tcbsched): **the tail of SetSchedParams on the caller**.

* **`BodyOKA.ofChooseA`**: the body-end facts across a step that ends in `choose_new_thread` and keeps the clock, the
  current thread / SC / SC object, the consumed time and the release queue (a `set_priority` of the current thread).
* **`JStage3A.tgtConcA`**: a thread with an active SC outside the release queue has the concrete facts
  `set_priority` of the current thread reads (release bit clear, SC word non-zero and active).

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbSchedFrameA
import Fl4ProofsA64.P3.Stage3TcbPrioCurA
import Fl4ProofsA64.P3.Stage3BodyOKA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- **`BodyOKA` across a step ending in `choose_new_thread`** (module docstring). -/
theorem Sched.BodyOKA.ofChooseA {σ σ' : State Unit} {m : McState} (B : Sched.BodyOKA σ m)
    (hact : σ'.schedulerAction = .chooseNewThread) (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hcsc : σ'.curSc = σ.curSc) (hcons : σ'.consumedTime = σ.consumedTime)
    (hrel : σ'.releaseQueue = σ.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → σ.kheap σ.curSc = some (.schedContext y' k)) :
    Sched.BodyOKA σ' m := by
  refine ⟨⟨?_, fun y' k hk h1 h2 => ?_, fun h x hx => absurd h (by rw [hact]; intro e; cases e)⟩,
    fun t e => ?_, fun h => ?_, fun y' k hk h1 h2 h3 o ho => ?_⟩
  · have := B.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hcsc] at hk h1
    have hk0 := hobj y' k hk
    have hc : σ.consumedTime ≠ 0 := by
      rcases h2 with h | h
      · rwa [hcons] at h
      · rw [hact] at h; cases h
    obtain ⟨b1, b2⟩ := B.budget y' k hk0 h1 (Or.inl hc)
    refine ⟨fun z j hz => ?_, fun hpos z j hz hna => ?_⟩
    · rw [hcsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hcons, htime]; exact b1 y' k hk0
    · rw [hcsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hcsc] at hna
      rw [hcons] at hpos
      rw [hcons, htime]; exact b2 hpos y' k hk0 hna
  · rw [hact] at e; cases e
  · rw [hcsc] at h ⊢; exact B.scNotIdle h
  · rw [hcsc] at hk h2
    rw [hcons] at h3
    rw [hrel]
    exact B.owner y' k (hobj y' k hk) h1 h2 h3 o ho

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **A thread with an active SC outside the release queue has the concrete scheduling facts** (module docstring). -/
theorem JStage3A.tgtConcA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) (hT : TgtA (specPtr t) σ) (hon : L.mem s (affA t) = L.cpu s) :
    (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA t) ≠ 0#u64 ∧ L.mem s (scA t) ∈ Ac := by
  obtain ⟨⟨x, sc, hx, hsc, y0, k0, hy0, hact⟩, hnr⟩ := hT
  refine ⟨(J.sr.toSchedSRN.relOn ht hon).2 hnr, ?_⟩
  obtain ⟨x', hx', hxo⟩ := J.sr.sch.tcb t ht
  rw [hx] at hx'
  have ex : x = x' := KernelObject.tcb.inj (Option.some.inj hx')
  subst ex
  have hw0 : L.mem s (scA t) ≠ 0#u64 := fun e => by
    rw [hsc, optScA, if_pos e] at hxo; cases hxo
  refine ⟨hw0, ?_⟩
  have hwC : L.mem s (scA t) ∈ Z.C := J.sr.rest.scMem t ht hw0
  have hwH : L.mem s (scA t) ∈ H.scs := by rw [J.scs]; exact hwC
  rw [hsc, optScA, if_neg hw0] at hxo
  have esc : sc = scRenA m (L.mem s (scA t)) := Option.some.inj hxo
  obtain ⟨y, k, ey, eyr⟩ := J.sr.rest.refillMax _ hwC
  rw [← esc] at ey
  rw [hy0] at ey
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj ey)
  have hpos : 0 < y0.scRefillMax := by simpa [scActive, activeSc] using hact
  have hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64 := by
    have e2 : L.rmax s (L.mem s (scA t)) = L.mem s (wa (L.mem s (scA t)) 72#u64) := by
      unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e2]
    intro e
    rw [e] at eyr
    simp at eyr
    omega
  obtain ⟨-, -, -, -, hS⟩ := J.sys.ent.bxi
  exact (hS.act _ hwH).2 hrm


set_option maxHeartbeats 8000000 in
/-- **`set_mcp`, then `set_priority`, of the current thread from any record state** (the tail of SetSchedParams on
the caller; module docstring). -/
theorem JStage3A.sspTailCurA {s : S} {a : A}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (sact : SActA σ) {t mcp prio : U64} (ht : t ∈ Z.T) (hwm : mcp.val < 256) (hwp : prio.val < 256)
    (htc : specPtr t = σ.curThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (hrun : ∀ y, σ.kheap (specPtr t) = some (.tcb y) → runnable y.tcbState = true) (hT : TgtA (specPtr t) σ) :
    ∃ sm s3 σ3 yd, obj.Tcb.set_mcp st t s mcp = ok sm ∧ sched.set_priority st sm t prio = ok s3 ∧
      σ.kheap (specPtr t) = some (.tcb yd) ∧
      setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 prio.val)
        (mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val)) = ({((), σ3)}, False) ∧
      Sched.BodyKeepA σ (mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val)) ∧
      (∀ y' k, σ3.kheap σ.curSc = some (.schedContext y' k) →
        (mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val)).kheap σ.curSc = some (.schedContext y' k)) ∧
      σ3.schedulerAction = .chooseNewThread ∧
      σ3.curTime = σ.curTime ∧ σ3.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
      σ3.curThread = σ.curThread ∧ σ3.curSc = σ.curSc ∧ σ3.consumedTime = σ.consumedTime ∧
      σ3.releaseQueue = σ.releaseQueue ∧
      (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
        J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m) := by
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  obtain ⟨yd, hyd, -⟩ := J.mcp t ht
  set sm := L.wr s (mcpA t) mcp with hsm
  set σm := mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val) with hσm
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hMcp : obj.Tcb.set_mcp st t s mcp = ok sm := eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_mcp.wr s t mcp)
  obtain ⟨blkM, KM⟩ := J.setMcp_stepA (st := st) ht hwm hyd
  have hbd : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := BXI.blk J.sys.ent.bxi
  have h0 : H 0#u64 = none := J.sys.sysl.ly.h0
  have dM : DMD st H Z.Cs 0#u64 s sm := by
    have ha := field_aligned (K := 3440#u64) hta (by simp) (by simp)
    exact DMD.ofNone hbd h0 J.symL J.sys.sysl.vr ((writesIn_wr ha).mono fun b e => by
        subst e
        exact Or.inl (Or.inl ⟨t, htT, 3440#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩,
          rfl⟩))
      ((LvF.wrT (LvC.of_blk hbd) htT (K0 := 3440#u64) (v := mcp) (by simp) (by simp) (j := 3440) (by simp)).junk
        (fun _ _ e => by obtain ⟨-, rfl⟩ := e; unfold LvO; omega) (fun _ _ e => False.elim e)
        (fun _ _ e => False.elim e) (fun _ _ e => False.elim e))
  have wM : WritesIn st s sm (SchedStepNWA (st := st) N E Rp _ m σ s) :=
    (tcbSetMCPriority_partA (PartFrA.refl N E Rp _ m s σ) J.iplaced.e.tcb ht mcp
      (BitVec.ofNat 8 mcp.val) hyd).wr
  obtain ⟨syslM, symLM, userM, -, j7M⟩ := J.p1StepA hA hPl wM dM (fun k hk => by rw [h0] at hk; cases hk) blkM
  have Jm := KM syslM symLM userM (j7M σm m)
  have khm : ∀ q, q ≠ specPtr t → σm.kheap q = σ.kheap q := fun q hq => by
    simp only [hσm, mcpStateA, updKSc_kheap, Function.update_of_ne hq]
  have khT : σm.kheap (specPtr t) = some (.tcb { yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }) := by
    simp only [hσm, mcpStateA, updKSc_kheap, Function.update_self]
  have sactM : SActA σm :=
    ⟨fun u hu => sact.f1 u hu, by
      obtain ⟨x, hx, hs⟩ := sact.f2
      refine ⟨{ yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }, ?_, ?_⟩
      · show σm.kheap σ.curThread = _
        rw [← htc]; exact khT
      · rw [htc] at hyd; rw [hyd] at hx
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
        exact hs⟩
  have hrunM : runnable ({ yd with tcbMcpriority := BitVec.ofNat 8 mcp.val } : Tcb).tcbState = true := hrun yd hyd
  have hTM : TgtA (specPtr t) σm := by
    obtain ⟨⟨x, sc, hx, hsc, y0, k0, hy0, hact⟩, hnr⟩ := hT
    rw [hyd] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    have hne : sc ≠ specPtr t := fun e => by rw [e, hyd] at hy0; cases hy0
    exact ⟨⟨{ yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }, sc, khT, hsc, y0, k0, by rw [khm sc hne]; exact hy0, hact⟩,
      hnr⟩
  have hon : L.mem sm (affA t) = L.cpu sm := by
    have x1 : (L.mem sm (affA t)).val < 1 := lt_of_lt_of_eq (hCs _ (Jm.sr.core.aff t ht)) h1
    have y1 : (L.cpu sm).val < 1 := lt_of_lt_of_eq (hCs _ Jm.sr.sch.cpuCs) h1
    exact UScalar.eq_of_val_eq (by rw [Nat.lt_one_iff.mp x1, Nat.lt_one_iff.mp y1])
  obtain ⟨hrel, hsc0, hscA⟩ := Jm.tgtConcA ht hTM hon
  have htcM : specPtr t = σm.curThread := htc
  obtain ⟨s3, σ3, hsp3, hSet3, kh3, act3, time3, last3, cur3, csc3, cons3, rel3, blk3, J3⟩ :=
    Jm.prioCurA (st := st) (ar := ar) hCs h1 sactM ht hwp htcM hidles khT hrunM hTM hrel hsc0 hscA
  refine ⟨sm, s3, σ3, yd, hMcp, hsp3, hyd, hSet3, ?_, fun y' k h => ?_, act3, time3, last3, cur3, csc3, cons3, rel3, J3⟩
  · exact Sched.BodyKeepA.ofTcbUpd (y' := { yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }) hyd rfl
  · have hne : σ.curSc ≠ specPtr t := fun e => by
      rw [e, kh3, Function.update_self] at h; cases h
    rw [kh3, Function.update_of_ne hne] at h
    exact h

end

end

end Fl4ProofsA64.P3
