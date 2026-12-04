/-
P3 (aarch64, A64-P3 Untyped, J8 `hTs`): **the reset's invariant across the preemption point's timestamp**.

* The record without `SysL` is the shared `JStage3TA.timestampA` (`P3/Stage3PreemptTA`); `SysL` and the timing
  facts are proved here.
* **`UtRstInvA.timestampA`**: `preemption_point_refinesA`'s `hTs`, with the timing facts carried beside the invariant
  (they are re-established).

Named premises:
* [J] `V`, `CI`, `R`, `Act`: the entry's timing facts (`ValidMachineTimeA`, `CurInvA`, `OffReadyA`, `ActIdleA`);
  returned again after the step.
* [P] `P`, `hClock` (the clock relation), `C` (`CounterStepA`), `hNow` (the raw counter read is the spec's
  `getCurrentTime`), `hAr` (the arch relation after the timestamp), `hnd` (one domain).
* [J] `hvp`: no VSpace word of `Pp ∪ Tb`, and no ASID-table word, is a preemption-point word.

New theorems only.
-/
import Fl4ProofsA64.P3.UtRec6KeepA
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.UtRstReadyA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3EntryProjA
import Fl4ProofsA64.P3.ScTimeA
import Fl4ProofsA64.P1.QueueKeeps

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {Rq Nt : Set U64}
  {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}

/-- **`CurEntryA` from the current-SC facts the reset loop carries**: the current TCB is bound to the current SC and
outside the release queue (`CurInvA`), the current head is ready with its consumption (`OffReadyA`), and a TCB bound
to an SC is that SC's thread (`ScInvA.back`). -/
theorem CurEntryA.of_cur {m : Fl4SpecA64.McState} {σ : State Unit} (CI : CurInvA σ) (R : OffReadyA σ)
    (inv : ScInvA m σ) : CurEntryA σ := fun _ => by
  refine ⟨fun y k hk _ => ?_, fun t x hx hs hrq => ?_⟩
  · have h := R y k hk
    have e0 : ((Fl4SpecA64.refillHd y).rTime + 0).toNat = (Fl4SpecA64.refillHd y).rTime.toNat := by simp
    simp only [Fl4SpecA64.refillReady, Fl4SpecA64.refillReady', decide_eq_true_eq, BitVec.le_def]
    omega
  · obtain ⟨ct, hct, hsc, -⟩ := CI.tcb
    obtain ⟨y, n, hy, hyt⟩ := inv.back t x _ hx hs
    obtain ⟨y2, n2, hy2, hyt2⟩ := inv.back σ.curThread ct σ.curSc hct hsc
    rw [hy] at hy2
    have e := KernelObject.schedContext.inj (Option.some.inj hy2)
    obtain ⟨e1, -⟩ := e
    subst e1
    rw [hyt2] at hyt
    have := Option.some.inj hyt
    subst this
    exact CI.notRel hrq

set_option maxHeartbeats 2000000 in
/-- **`preemption_point_refinesA`'s `hTs`** (module docstring). -/
theorem UtRstInvA.timestampA {ar : machine.Arch A} {p sb x i : U64}
    (I : UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄) :
    sched.update_timestamp st ar s a ⦃ r => ∃ σ1, ((), σ1) ∈ (updateTimeStamp (Z := Unit) σ).1 ∧
      UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex r.1 r.2 σ1 i ∧
      (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧ ValidMachineTimeA σ1 ∧ CurInvA σ1 ∧ OffReadyA σ1 ∧
      ActIdleA σ1 ∧ Clock r.2 σ1.machineState ⦄ := by
  have J := I.rec_
  have E0 := J.yieldQueueA
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (update_timestamp_refinesA E0 a P hClock hnd V C CI R Act)
    (update_timestamp_wordsA E0.sched.toSchedSRN a P hClock)) hAr)
    ((J.toTA I.sact I.noSwitch).timestampA (fun b hb => hvp b (hb.imp (ptw_mono utVsPtA_sub) id)) P hClock hnd V C hNow
      (CurEntryA.of_cur CI R J.sr.inv) hAr)) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨⟨τ, hτ, E1, hCl, V1, CI1, R1, Act1, -, -, F⟩, now, -, -, es⟩, har⟩, σT, memT, JT, -, -, -⟩
  dsimp only at hτ E1 hCl F es har memT JT ⊢
  have eτ := fl4UpdateTimestamp_eqA σ
  rw [hτ] at eτ
  have eτ' : τ = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have mem : ((), τ) ∈ (updateTimeStamp (Z := Unit) σ).1 := by
    rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNow, hτ]
    exact Set.mem_singleton _
  have kh : τ.kheap = σ.kheap := by rw [eτ']; rfl
  have um : τ.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [eτ']; rfl
  have irqN : τ.interruptIrqNode = σ.interruptIrqNode := by rw [eτ']; rfl
  have cdt : τ.cdt = σ.cdt := by rw [eτ']; rfl
  have orig : τ.isOriginalCap = σ.isOriginalCap := by rw [eτ']; rfl
  have HS : SpecSchedA σ τ :=
    { kh := fun q => Or.inl (by rw [kh])
      irqS := by rw [eτ']; rfl
      irqN := irqN
      asid := by rw [eτ']; rfl
      vcur := by rw [eτ']; rfl
      cdt := cdt
      orig := orig }
  have SSm : SchedSameA σ { τ with curTime := σ.curTime, consumedTime := σ.consumedTime } :=
    { kh := fun q ko _ => by show τ.kheap q = some ko ↔ σ.kheap q = some ko; rw [kh]
      cur := by rw [eτ']; rfl
      idle := by rw [eτ']; rfl
      csc := by rw [eτ']; rfl
      rq := by rw [eτ']; rfl
      rls := by rw [eτ']; rfl
      time := rfl
      cons := rfl }
  have SSz : SSzA σ τ := fun q y k h => ⟨y, by rw [← kh]; exact h⟩
  -- the two node words
  have hc0 := J.sq.cur
  have nd := J.sq.nodes _ hc0
  have d48 : layout.node.CUR_TIME.val < 4288 := by simp [layout.node.CUR_TIME]
  have d40 : layout.node.CONSUMED.val < 4288 := by simp [layout.node.CONSUMED]
  have v48 : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have v40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have a48 := nodeAt_aligned nd d48 (by rw [v48])
  have a40 := nodeAt_aligned nd d40 (by rw [v40])
  obtain ⟨tA, etA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CUR_TIME := ⟨_, rfl⟩
  obtain ⟨cA, ecA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CONSUMED := ⟨_, rfl⟩
  rw [← etA] at a48
  rw [← ecA] at a40
  obtain ⟨used, es'⟩ : ∃ used, s' = L.wr (L.wr s tA now) cA used := by
    have es2 : s' = L.wr (L.wr s tA now) cA (wa (L.mem s (L.nodeA s layout.node.CONSUMED))
        (core.num.U64.wrapping_sub now (L.curTime s))) := by
      rw [etA, ecA]; exact es
    exact ⟨_, es2⟩
  have hw : WritesIn st s s' (fun b => b = tA ∨ b = cA) := by
    rw [es']
    exact (writesIn_wr (st := st) (s := s) (v := now) a48).trans (writesIn_wr (st := st) (v := used) a40)
  have kb : L.ksb s' = L.ksb s := hw.1
  have cpu : L.cpu s' = L.cpu s := hw.2.1
  have tv : tA.val = L.nodeBase s (L.cpu s) + 48 := by rw [etA, nodeAt_val nd d48, v48]
  have cv : cA.val = L.nodeBase s (L.cpu s) + 40 := by rw [ecA, nodeAt_val nd d40, v40]
  have hnb : L.nodeBase s (L.cpu s) = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 := rfl
  have memk : ∀ b : U64, Aligned b → b.val ≠ tA.val → b.val ≠ cA.val → L.mem s' b = L.mem s b := fun b hb n1 n2 =>
    hw.mem_eq hb (fun h => h.elim (fun e => n1 (by rw [e])) (fun e => n2 (by rw [e])))
  have hcpu128 : (L.cpu s).val < 128 := by
    obtain ⟨k, -, hk, h⟩ := J.j.1.csN
    have := (h _).1 hc0
    omega
  -- the words written are node words, in no object
  have hblk := BXI.blk J.sys.ent.bxi
  have Lc := LvC.of_blk hblk
  have inKs : ∀ b : U64, (b = tA ∨ b = cA) → (L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 := by
    rintro b (e | e) <;> rw [e]
    · rw [tv, hnb]; omega
    · rw [cv, hnb]; omega
  have offT : ∀ b : U64, (b = tA ∨ b = cA) → ∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht
    have d := nd.disj t ht
    have g := inKs b hb
    rcases hb with e | e <;> rw [e]
    · rw [tv]; unfold LawfulStore.nodeBase at d ⊢; omega
    · rw [cv]; unfold LawfulStore.nodeBase at d ⊢; omega
  have offK : ∀ q k, H q = some k → (∀ y, k ≠ .other y) → ∀ b : U64, q.val ≤ b.val → b.val < q.val + 2 ^ k.bits →
      ¬ (b = tA ∨ b = cA) := by
    intro q k hq ne b h1 h2 hb
    have g := inKs b hb
    rcases J.ko.1 q k hq ne with g' | g' <;> omega
  have offW : ∀ b : U64, Aligned b → ¬ (b = tA ∨ b = cA) → L.mem s' b = L.mem s b := fun b hb n => hw.mem_eq hb n
  have wS : WritesIn st s s' (SchedStepWA (st := st) Z m σ s) :=
    hw.mono fun b hb => Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (inKs b hb)))))
  have osk : OSKeep st OS s s' := J.osKeep_stepA wS
  have tcbK : ∀ t ∈ Z.T, ∀ b : U64, Aligned b → t.val ≤ b.val → b.val < t.val + 4096 → L.mem s' b = L.mem s b := by
    intro t ht b hb h1 h2
    have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    refine offW b hb (fun h => ?_)
    rcases offT b h t htH with g | g <;> omega
  have tAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun t ht K h1 h2 =>
    field_aligned (J.sr.core.tcbs t ht) h1 h2
  have tK : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K h1 h2
    have f := (J.sr.core.tcbs t ht).fits
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact tcbK t ht _ (tAl t ht K h1 h2) (by omega) (by omega)
  -- the system invariants
  have hN1 : L.wr s tA now = L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now := by rw [etA]
  have e2 : s' = L.wr (L.wr s tA now) (L.nodeAt (L.wr s tA now) (L.cpu (L.wr s tA now)) layout.node.CONSUMED)
      used := by
    rw [es', L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), ← ecA]
  have lf48 : LowFree layout.node.CUR_TIME.val := by rw [v48]; unfold LowFree; omega
  have lf40 : LowFree layout.node.CONSUMED.val := by rw [v40]; unfold LowFree; omega
  have bx1 := nodew_bxc (o := layout.node.CUR_TIME) (v := now) J.sys.ent.bxi lf48 (by rw [v48]; omega)
    (by rw [v48]; omega)
  rw [← hN1] at bx1
  have bx2 := nodew_bxc (o := layout.node.CONSUMED) (v := used) bx1.1.1 lf40 (by rw [v40]; omega)
    (by rw [v40]; omega)
  rw [← e2] at bx2
  have blk2 := BXI.blk bx2.1.1
  have sq2 : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨-, hB, hX, hSg, -⟩ := J.sys.ent.bxi
    have n1 := node_bx (o := layout.node.CUR_TIME) (v := now) J.sq hB hX hSg lf48 (by rw [v48]; omega)
      (by rw [v48]; omega)
    rw [← hN1] at n1
    obtain ⟨q1, hB1, hX1, hSg1, -⟩ := n1
    have n2 := node_bx (o := layout.node.CONSUMED) (v := used) q1 hB1 hX1 hSg1 lf40 (by rw [v40]; omega)
      (by rw [v40]; omega)
    rw [← e2] at n2
    exact n2.1
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  have dfw : ∀ b : U64, (b = tA ∨ b = cA) →
      ∃ c ∈ Z.Cs, ∃ o : U64, o.val < 4288 ∧ o.val ≠ 88 ∧ o.val ≠ 8 ∧ b = L.nodeAt s c o := by
    rintro b (e | e)
    · exact ⟨_, hc0, _, d48, by rw [v48]; omega, by rw [v48]; omega, e.trans etA⟩
    · exact ⟨_, hc0, _, d40, by rw [v40]; omega, by rw [v40]; omega, e.trans ecA⟩
  have d : DF st H Z.Cs (L.curW s) ∅ s s' := by
    refine ⟨hw.mono fun b hb => ?_, (LvF.ofCwN Lc hw fun b _ hb => ?_).mono (LvF.none_le _)⟩
    · obtain ⟨c, hc, o, o1, o2, -, e⟩ := dfw b hb
      exact Or.inl (Or.inr (Or.inl ⟨c, hc, o, o1, o2, e⟩))
    · obtain ⟨c, hc, o, o1, o2, o3, e⟩ := dfw b hb
      exact Or.inr ⟨c, hc, o, o1, o2, o3, s, rfl, e⟩
  obtain ⟨sysl2, Y2⟩ := SysL.dfB (Bw := fun _ => False) I.place J.sys.ent.bxi I.run hKo (fun _ h => h.elim)
    (fun _ _ _ _ _ h => h) J.sys.sysl I.symL (DFB.ofDF d)
  -- the record without `SysL` is the shared module's, at the same spec outcome
  have eT : σT = τ := by
    have e : (updateTimeStamp (Z := Unit) σ).1 = {((), τ)} := by
      rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNow, hτ]
    rw [e] at memT
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 memT)).2
  rw [eT] at JT
  have X := utTA_extraA J JT kh
  have sv : SchedValidA τ := J.schedValid.congr SSm.rq SSm.rls (by rw [eτ']; rfl) SSm.cur SSm.idle SSm.csc
    (fun q y k h => by rw [kh]; exact h) (fun t y h => ⟨y, by rw [kh]; exact h, rfl⟩)
    (fun t y h => ⟨y, by rw [← kh]; exact h, rfl, rfl⟩)
  have K6 := utRec6_keepA J (s' := s') (σ' := τ) (fun u hu => osk.capA hu) kh
    (fun v hv o ho h8 => by
      obtain ⟨-, -, al, out, -⟩ := utVc_wordA J hv ho h8
      refine offW _ al (fun h => ?_)
      have := inKs _ h
      omega)
    (fun t ht K hK => by
      rcases hK with rfl | rfl <;> exact tK t ht _ (by simp) (by simp))
  have J2 := JT.toJA sysl2 X.1 X.2.1 (heapWin := J.heapWin) (coresAll := J.coresAll)
    (utWin := K6.1) (devWin := J.devWin.keepA (fun u hu => osk.capA hu)) (vcBack := K6.2.1) (runBack := K6.2.2.1) (vcSnap := K6.2.2.2.1) (vcOS := J.vcOS)
    (userFr := K6.2.2.2.2) (bfSpec := J.bfSpec)
    (ptCapIn := fun y hy q asid va h => J.ptCapIn y hy q asid va ((osk.capA (J.j5.2.1 y hy)).symm.trans h))
    (symL := Y2)
    (fhOK := fun t ht => by
      rw [osk.capA (J.j5.2.1 _ (isSlot_fhA ((J.sr.thT t).2 ht)))]
      exact J.fhOK t ht)
    (zwf := J.zwf.keepW fun y hy => osk.capA (J.j5.2.1 y hy))
    (schedValid := sv)
  have curW : L.curW s' = L.curW s := by
    have d2 : layout.node.CUR_THREAD.val < 4288 := by simp [layout.node.CUR_THREAD]
    have al := nodeAt_aligned nd d2 (by simp [layout.node.CUR_THREAD])
    have g : (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD).val =
        L.nodeBase s (L.cpu s) + layout.node.CUR_THREAD.val := nodeAt_val nd d2
    have n48 : layout.node.CUR_THREAD.val ≠ 48 ∧ layout.node.CUR_THREAD.val ≠ 40 := by
      simp [layout.node.CUR_THREAD]
    unfold LawfulStore.curW
    rw [cpu, nodeAt_of_ksb kb]
    exact memk _ al (by omega) (by omega)
  have run : Runnable (L.mem s' (stA (L.curW s'))) := by
    have ct := I.rec_.sq.curT
    have ctZ : L.curW s ∈ Z.T := J.sr.curT
    rw [curW, stA_eq, tK _ ctZ _ (by simp) (by simp), ← stA_eq]
    exact I.run
  refine ⟨τ, mem, ?_, fun y hy => osk.capA hy, V1, CI1, R1, Act1, hCl⟩
  exact
    { sact := JT.sact
      noSwitch := JT.noSwitch
      rec_ := J2
      symL := Y2
      clr := ⟨I.clr.obj, fun c hc => by
        have := I.clr.nodes c hc
        unfold LawfulStore.nodeBase at this ⊢
        rw [kb]; exact this, by rw [kb]; exact I.clr.ks⟩
      place := SysPlace.keepO I.place osk kb
      run := run
      cap := by rw [osk.capA I.place.src]; exact I.cap
      noch := by
        have htr : TreeA st OS Z.G.chains Z.G.par s :=
          J.j.1.cdt.tree.grow J.j5.2.1 (fun y hy hn => J.j5.2.2 y hy hn)
        have hx : x ∈ OS := I.place.src
        have hxG : x ∈ Z.G.chains.flatten :=
          (htr.lk.members x).2 ⟨hx, by rw [I.cap]; exact fun e => by cases e⟩
        have x0 : x ≠ 0#u64 := I.place.os.nz x hx
        rw [utNoChild_congrA (s := s) (s' := s') (x := x) (fun y hy h0 => ?_) x0]
        · exact I.noch
        · have hyO : y ∈ OS := by
            rcases hy with e | e
            · rw [e]; exact hx
            · rw [e]
              exact ((htr.lk.members _).1 (htr.lk.next_memA hxG (e ▸ h0))).1
          have k := osk y hyO
          exact ⟨k.1, k.2.1, k.2.2.2⟩
      heap := by rw [kh]; exact I.heap
      link := by rw [cdt]; exact I.link
      orig := by rw [orig]; exact I.orig
      zero := by rw [um]; exact I.zero }

end

end

end Fl4ProofsA64.P3
