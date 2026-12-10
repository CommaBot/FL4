/-
P3 (aarch64, A64-P3 setipcbuf): **the caller's restart and one deletion of a slot, keeping frame-word agreement** on a
guard set `Ag` (the guarded twin of `JSyscallA.restartDelA`).

* **`JSyscallA.delRestartWGA`**: `DelWTopGA` at the caller's restarted state, from the entry agreement `FrAgA st OS Ag s σ`
  (the restart writes only the caller's state word, which no live frame word is: `JStage3TA.frw_offStepNA`).
* **`JSyscallA.restartDelGA`**: `restartDelA` with the loop record at `DelWTopGA st Ag`; its post (`WPostA`) carries
  `FrAgA` at the deletion's end (`Std6GA.frAg`), through the delframe engine (`delHypsA_topGA`, `Vcpu.vcpuHookA`).

Named premise: the entry agreement `hag` ([S], Architect ruling (b′) 2026-12-05 20:24Z: the entry-state 128-word
agreement of the new IPC buffer), plus those of `JSyscallA.restartDelA`. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbDelStepA
import Fl4ProofsA64.P3.Stage3ReplyWA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64}

/-- **`DelWTopGA` at the caller's restarted state**, from the entry agreement (module docstring). -/
theorem JSyscallA.delRestartWGA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hCl : Clock a σ.machineState) (hCnt : CounterStepA σ)
    (hag : FrAgA st OS Ag s σ)
    (x : Fl4SpecA64.Tcb) (hkx : σ.kheap σ.curThread = some (.tcb x)) :
    DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hT : TreeA st OS Z.G.chains Z.G.par s := J.delTreeA
  have hPar : ParentAdjA st Z.G.chains Z.G.par s := J.j5.1.1.parentAdj
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨x', hkx', -, -, J', -, hOK, -⟩ := J.toJStage3A.of_restartCurA (J.toJStage3A.sysPlace hext hsl hcov)
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  obtain rfl : x' = x := by
    rw [hkx] at hkx'
    cases hkx'
    rfl
  have noSw : ∀ u, (stUpdA σ σ.curThread x' .restart).schedulerAction ≠ .switchThread u := fun u h => by
    have h' : σ.schedulerAction = .switchThread u := h
    rw [J.act] at h'
    cases h'
  have sact : SActA (stUpdA σ σ.curThread x' .restart) :=
    { f1 := fun u h => absurd h (noSw u)
      f2 := ⟨{ x' with tcbState := .restart }, by simp [stUpdA, setObjA], Or.inr (Or.inl rfl)⟩ }
  have JT := J'.toTA sact noSw
  have JL : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x' .restart) m :=
    { JT with j7 := J7A.toLA JT.j7 }
  -- the entry agreement at the restarted state
  have JT0 := J.toJStage3A.toTA J.sact J.noSwitch
  have JL0 : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      s a σ m := { JT0 with j7 := J7A.toLA JT0.j7 }
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hta : TcbAddr (L.curW s) := J.sr.core.tcbs _ htZ
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have fa : FrAgA st OS Ag (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x' .restart) :=
    FrAgA.stepA hag (fun b lv => FrameWordLive.keepA (fun u hu => hOK.capA hu) lv)
      (fun b al lv => mem_wr_ne' sA al fun e =>
        JL0.frw_offStepNA J.sys.sysl.fo al lv
          (e ▸ Or.inl (Or.inr (stA_tcbStepWA (fun t ht => J.sr.core.tcbs t ht) htZ)))) rfl
  have fx : DelCapFxA st Z H (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
    { fhSlot := fun t ht => isSlot_fhA ((J'.sr.thT t).2 ht)
      tmoSlot := fun t ht => isSlot_tmoA ((J'.sr.thT t).2 ht)
      fhOK := J'.fhOK
      vfh := J'.vfh
      ptCapIn := J'.ptCapIn }
  have X : DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x' .restart) Z.G :=
    ⟨⟨Z.Q, Z.R, Z.hw, Ac, Bf, stack, JL, Std6GA.ofJA J' fa⟩, ParentAdjA.keepOS hT.lk hOK hPar, J'.zombieNoVcpu,
      J'.sys.sysl.bh, J'.sys.sysl.ct, fx⟩
  have V : ValidMachineTimeA (stUpdA σ σ.curThread x' .restart) := J.validTime
  have CE : CurEntryGA (stUpdA σ σ.curThread x' .restart) :=
    (CurEntryGA.of_cur J.toJStage3EntryA.curInv J.toJStage3EntryA.offReady J.sr.inv).keepA
      (tcbW_tmA (x' := { x' with tcbState := .restart }) hkx' (fun _ h => h)).2.2.2 (BitVec.le_refl _)
  exact ⟨⟨⟨L.ksb_wr _ _ _, by rw [LawfulStore.cpu_wr]⟩, X, J'.schedValid⟩, V, hCl, hCnt, CE⟩

set_option maxHeartbeats 4000000 in
/-- **The caller's restart, then the deletion of the slot `sl`, keeping the agreement on `Ag`** (module docstring). -/
theorem JSyscallA.restartDelGA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (hag : FrAgA st OS Ag s σ)
    (sl : Fl4SpecA64.CslotPtr) (hAd : AbsSlotA Z.th sl) :
    ∃ x, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      DStateA st Z.th OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x .restart) Z.G ∧
      cdt.delete st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) true ⦃ res =>
        ∃ σ' G', DStateA st Z.th OS res.2.1 σ' G' ∧
          ((res.1 = .Ok () ∧ capA st res.2.1 (cslotAddrA sl) = .Null ∧ ((.ok (), σ') ∈ ((capDeleteGA Fl4SpecA64.fl4FinaliseCap sl).run
              (stUpdA σ σ.curThread x .restart)).1) ∧ ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s res.2.1 y) ∨
            (res.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((capDeleteGA Fl4SpecA64.fl4FinaliseCap sl).run
              (stUpdA σ σ.curThread x .restart)).1)) ∧
          WPostA
            (DelWBodyA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
            (DelWBodyPA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
            res.1 res.2.1 res.2.2 σ' G' ⦄ := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨x, heq, hset, D1, hW1⟩ := decDel_restartWA J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur RS.vs RS.vc J.delTreeA J.j5.2.1 J.j5.2.2 J.delSiteA
    (W := DelWBodyA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
    (fun x hkx _ => ⟨J.delRestartWGA hPl hsl hcov hext hCl hCnt hag x hkx, J.delRestartBodyA x hkx⟩)
  obtain ⟨_, -, heq', -, -, -, hOK, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur RS.vs RS.vc
  refine ⟨x, heq, hset, D1, ?_⟩
  refine WP.spec_mono (delete_exposedGA J.toJEntA.sys.ent.os J.delCanA
    (J.delHypsTopA hPl P hCs) sl hAd _ a _ Z.G D1 hW1) ?_
  rintro r ⟨σ', G', D', -, -, hres, hW'⟩
  rcases hres with ⟨h1, ⟨v, hv⟩, hnul, -, hch⟩ | ⟨h1, hv⟩
  · refine ⟨σ', G', D', Or.inl ⟨h1, hnul, capDeleteGA_ok hv, fun y hy hne => ?_⟩, hW'⟩
    have e : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = capA st s y := hOK.capA hy
    rcases hch y hy hne with h | h | h
    · exact Or.inl (h.trans e)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact ⟨σ', G', D', Or.inr ⟨h1, capDeleteGA_err hv⟩, hW'⟩

end

end

end Fl4ProofsA64.P3
