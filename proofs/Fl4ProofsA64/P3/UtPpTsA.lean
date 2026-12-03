/-
P3 (aarch64, A64-P3 Untyped, J8 `hTs`): **the reset's invariant across the preemption point's timestamp**.

* `utPp_j5A`, `utPp_j7A`: the concrete J5 / J7 across a scheduler-word write (any spec state).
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
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.UtRstReadyA
import Fl4ProofsA64.P3.Stage3RestartA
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
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {Rq Nt : Set U64}
  {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}

theorem utPp_j5A
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    (osk : OSKeep st OS s s') (kb : L.ksb s' = L.ksb s)
    (hirq : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i))
    (σ' : State Unit) : J5A st Z H OS s' σ' m := by
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5 : J5A st Z H OS s' σ' m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb hirq⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  exact j5

theorem utPp_j7A
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    (wS : WritesIn st s s' (SchedStepWA (st := st) Z m σ s)) (osk : OSKeep st OS s s') (kb : L.ksb s' = L.ksb s)
    (σ' : State Unit) : J7A st (J7R2A st nA) Z H OS s' σ' m := by
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have j7 : J7A st (J7R2A st nA) Z H OS s' σ' m := by
    obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut⟩ := J.j7
    have vsr : VsKeep st (L.ksb s) Pt s s' := fun b hb => by
      refine wS.mem_eq (vr.al _ hb) ?_
      by_cases h : AsW (L.ksb s) b
      · obtain ⟨o, o1, o2, -, e⟩ := h
        have ev : b.val = (L.ksb s).val + o.val := by
          rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact J.asid_offStepA (by omega) (by omega)
      · exact J.vsr_offStepA vr hb h
    have tab : TabKeep st s s' := ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
      S1aCapCol.ofOSK osk cc, CapInv.keepO vcc osk, CapInv.keepO dfa osk,
      HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p ?_,
      by rw [kb]; exact vcw, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
      R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk⟩
    · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
      exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)
    · unfold SchedPageA at hp ⊢
      rcases hp with hp | hp | hp | hp | hp | hp | hp | ⟨u, hu, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      · rw [osk.capA hu] at hp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, hp⟩))))))
  exact j7

/-- **The record's words outside the scheduler's are in a TCB or an `other` object of the typed heap** (the
non-scheduler disjuncts of `ut_rd_whereA`). -/
theorem utPp_objA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    {b : U64}
    (h : EFoot Z.T E Rp Bf b ∨ NFoot N Z.T b ∨ (∃ r ∈ Rp, b = rNextA r ∨ b = rPrevA r) ∨
      ∃ t ∈ Z.T, b = mcpA t ∨ b = yieldA t ∨ b = sbWordA t ∨ b = wa (sbWordA t) 8#u64 ∨ b = wa t 3512#u64 ∨
        b = wa t 3664#u64) :
    (∃ t ∈ Z.T, t.val ≤ b.val ∧ b.val < t.val + 4096) ∨
      ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ b.val ∧ b.val < q.val + len := by
  have tcb : ∀ t ∈ Z.T, ∀ {c : U64}, t.val + 224 ≤ c.val → c.val < t.val + 4096 →
      (∃ t ∈ Z.T, t.val ≤ c.val ∧ c.val < t.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ c.val ∧ c.val < q.val + len :=
    fun t ht c h1 h2 => Or.inl ⟨t, ht, by omega, h2⟩
  have other : ∀ q len, Z.th q = some (.other len) → ∀ c : U64, q.val ≤ c.val → c.val < q.val + len →
      (∃ t ∈ Z.T, t.val ≤ c.val ∧ c.val < t.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ c.val ∧ c.val < q.val + len :=
    fun q len h c h1 h2 => Or.inr ⟨q, len, h, h1, h2⟩
  have tf : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 →
      (∃ t' ∈ Z.T, t'.val ≤ (wa t K).val ∧ (wa t K).val < t'.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ (wa t K).val ∧ (wa t K).val < q.val + len := by
    intro t ht K h1 h2
    have hf := (ut_tcbThA J ht).2
    have e : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨t, ht, by omega, by omega⟩
  have ibuf : ∀ t ∈ Z.T, b = sbWordA t ∨ b = wa (sbWordA t) 8#u64 →
      (∃ t ∈ Z.T, t.val ≤ b.val ∧ b.val < t.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ b.val ∧ b.val < q.val + len := by
    intro t ht h
    have g := ut_sbValA J ht
    refine Or.inl ⟨t, ht, ?_, ?_⟩ <;> rcases h with h | h <;> rw [h] <;> omega
  rcases h with h | h | ⟨r, hr, h⟩ | ⟨t, ht, h⟩
  · rcases h with ⟨e, he, hv⟩ | ⟨r, hr, hv⟩ | ⟨t, ht, hv⟩ | hv
    · exact other e _ (J.ipcPlace.endpoint e he) b (by omega) (by omega)
    · exact other r _ (J.ipcPlace.reply r hr) b (by omega) (by omega)
    · have hf := (ut_tcbThA J ht).2
      rcases hv with ⟨h1, h2⟩ | h2
      · refine tcb t ht ?_ ?_ <;> (unfold TOffN at h2; omega)
      · unfold TL at h2
        refine tcb t ht ?_ ?_ <;> omega
    · obtain ⟨q, len, h1, h2, h3⟩ := J.ipcPlace.buffer b hv
      exact other q len h1 b h2 h3
  · rcases h with ⟨c, hc, h1, h2⟩ | ⟨t, ht, e⟩
    · exact other c _ (J.ipcPlace.notification c hc) b h1 (by omega)
    · rcases e with e | e | e | e | e | e <;> rw [e]
      · rw [stA_eq]; exact tf t ht _ (by simp) (by simp)
      · exact tf t ht 3336#u64 (by simp) (by simp)
      · have eb : badgeRegA t = wa t 256#u64 := by
          unfold badgeRegA layout.tcb.REGS layout.reg.BADGE layout.reg.X0
          apply UScalar.eq_of_val_eq
          simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
        rw [eb]; exact tf t ht _ (by simp) (by simp)
      · exact tf t ht 3448#u64 (by simp) (by simp)
      · exact tf t ht 3496#u64 (by simp) (by simp)
      · exact tf t ht 3504#u64 (by simp) (by simp)
  · have hth := J.ipcPlace.reply r hr
    have hf := J.j.1.place.fit r _ hth
    simp only [ObjKindA.size] at hf
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    rcases h with e | e <;> rw [e]
    · exact other r _ hth _ (by omega) (by omega)
    · exact other r _ hth _ (by omega) (by omega)
  · rcases h with e | e | e | e | e | e
    · rw [e]; exact tf t ht 3440#u64 (by simp) (by simp)
    · rw [e]; exact tf t ht 3472#u64 (by simp) (by simp)
    · exact ibuf t ht (Or.inl e)
    · exact ibuf t ht (Or.inr e)
    · rw [e]; exact tf t ht 3512#u64 (by simp) (by simp)
    · rw [e]; exact tf t ht 3664#u64 (by simp) (by simp)

set_option maxHeartbeats 2000000 in
/-- **`preemption_point_refinesA`'s `hTs`** (module docstring). -/
theorem UtRstInvA.timestampA {ar : machine.Arch A} {p sb x i : U64}
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄) :
    sched.update_timestamp st ar s a ⦃ r => ∃ σ1, ((), σ1) ∈ (updateTimeStamp (Z := Unit) σ).1 ∧
      UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex r.1 r.2 σ1 i ∧
      (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧ ValidMachineTimeA σ1 ∧ CurInvA σ1 ∧ OffReadyA σ1 ∧
      ActIdleA σ1 ∧ Clock r.2 σ1.machineState ⦄ := by
  have J := I.rec_
  have E0 := J.yieldQueueA
  refine WP.spec_mono (WP.spec_and (WP.spec_and (update_timestamp_refinesA E0 a P hClock hnd V C CI R Act)
    (update_timestamp_wordsA E0.sched.toSchedSRN a P hClock)) hAr) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨τ, hτ, E1, hCl, V1, CI1, R1, Act1, -, -, F⟩, now, -, -, es⟩, har⟩
  dsimp only at hτ E1 hCl F es har ⊢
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
      cdt := cdt
      orig := orig }
  have SSm : SchedSameA σ τ :=
    { kh := fun q ko _ => by rw [kh]
      cur := by rw [eτ']; rfl
      idle := by rw [eτ']; rfl
      csc := by rw [eτ']; rfl
      rq := by rw [eτ']; rfl
      rls := by rw [eτ']; rfl }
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
    hw.mono fun b hb => Or.inl (Or.inr (Or.inl (Or.inr (inKs b hb))))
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
  have ppw : ∀ b : U64, (b = tA ∨ b = cA) → PPW st s b := by
    rintro b (e | e)
    · exact Or.inr (Or.inl (e.trans etA))
    · exact Or.inr (Or.inr (e.trans ecA))
  have vsk : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → L.mem s' b = L.mem s b := fun b hb =>
    offW b (hvp b hb).1 (fun h => (hvp b hb).2 (ppw b h))
  have hvsT : VsTy st (L.ksb s') Pp Tb Lv s' := by
    rw [kb]
    exact VsTy.keepZ (Pt := Pp ∪ Tb) Set.subset_union_left Set.subset_union_right J.sys.ent.vs (VsZ.of_keep vsk)
  have hTable (j : U64) : L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) :=
    vsk _ (.inr (asW_at _ j))
  -- the IPC relations
  have wordE : ∀ q k, H q = some k → (∀ y, k ≠ .other y) → 4 ≤ k.bits → ∀ b : U64, Aligned b → q.val ≤ b.val →
      b.val < q.val + 2 ^ k.bits → L.mem s' b = L.mem s b := fun q k hq ne _ b hb h1 h2 =>
    offW b hb (offK q k hq ne b h1 h2)
  have offObj : ∀ b : U64,
      ((∃ t ∈ Z.T, t.val ≤ b.val ∧ b.val < t.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ b.val ∧ b.val < q.val + len) → ¬ (b = tA ∨ b = cA) := by
    intro b h hb
    have g := inKs b hb
    rcases h with ⟨t, ht, h1, h2⟩ | ⟨q, len, hq, h1, h2⟩
    · have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      rcases offT b hb t htH with k | k <;> omega
    · have k := J.j.1.place.ks q _ hq (fun h => by cases J.j.1.place.irqK hq h)
      simp only [ObjKindA.size, ksSizeA] at k
      omega
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') τ := by
    refine J.ep.frame J.iplaced.e (fun b hb hf => ?_)
      ⟨fun q y hk => by rw [kh]; exact hk, fun q y hk => ⟨y, by rw [kh]; exact hk, rfl⟩,
        fun q y hk => ⟨y, by rw [kh]; exact hk, rfl, rfl, rfl, rfl, rfl⟩, um⟩
    exact offW b hb (offObj b (utPp_objA J (Or.inl hf)))
  have ntfn : NtfnStateRel N Z.T (L.mem s') τ := by
    refine J.ntfn.frame J.iplaced.n (fun b hb hf => ?_)
      ⟨fun q y hk => by rw [kh]; exact hk, fun q y hk => ⟨y, by rw [kh]; exact hk, rfl, rfl, rfl⟩⟩
    exact offW b hb (offObj b (utPp_objA J (Or.inr (Or.inl hf))))
  have reply : ReplyStackRelA (L.mem s') Rp Z.C τ (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ y k h => ⟨y, k, by rw [kh]; exact h, rfl⟩)
      (fun r _ y h => ⟨y, by rw [← kh]; exact h, rfl⟩)
    have al : Aligned (rNextA r) ∧ Aligned (rPrevA r) := by
      obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr
      have e8 : (rPrevA r).val = r.val + 8 := by
        unfold rPrevA layout.reply.PREV
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
      have e16 : (rNextA r).val = r.val + 16 := by
        unfold rNextA layout.reply.NEXT
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
      constructor <;> show _ % 8 = 0 <;> omega
    have k : ∀ b, (b = rNextA r ∨ b = rPrevA r) → ¬ (b = tA ∨ b = cA) := fun b h =>
      offObj b (utPp_objA J (Or.inr (Or.inr (Or.inl ⟨r, hr, h⟩))))
    exact ⟨offW _ al.1 (k _ (Or.inl rfl)), offW _ al.2 (k _ (Or.inr rfl))⟩
  have bufCover : BufCover st Z.T Bf s' τ := by
    intro t ht y b sb w hy hb hl
    have g := ut_sbValA J ht
    have al := (J.sr.core.tcbs t ht).align
    have f := (J.sr.core.tcbs t ht).fits
    have hib : IbSame (L := L) s s' t := by
      refine ⟨tK t ht _ (by simp) (by simp), ?_, ?_⟩
      · exact tcbK t ht _ (by unfold Aligned; rw [g.1]; omega) (by omega) (by omega)
      · exact tcbK t ht _ (by unfold Aligned; rw [g.2]; omega) (by omega) (by omega)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover t ht y b sb w (by rw [← kh]; exact hy) hb hl
  have scCov : ScCovA Z.C m τ := fun q y k h => J.scCov q y k (by rw [← kh]; exact h)
  have idle : IdleNoFaultA m τ := fun c hc => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc
    exact ⟨y, by rw [kh]; exact hy, hf⟩
  have sinv : SInvXA τ m n := J.sinv.of_spec SSm (SpecIrqA.of_eq J.sinv.irqN kh irqN)
  have hirqW : ∀ j : U64, j.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) j) = L.mem s (irqStAddrA (L.ksb s) j) := by
    intro j hj
    have eI : irqStAddrA (L.ksb s) j = irqWordA (L.ksb s) j := rfl
    have hv := irqWordA_val J.sr.ksFit hj
    have hal : Aligned (irqWordA (L.ksb s) j) := by
      have := J.sr.toSchedSRN.ksb_al
      show _ % 8 = 0
      omega
    rw [eI]
    refine offW _ hal (fun h => ?_)
    have g := inKs _ h
    omega
  have J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s' a' τ
      m :=
    JStage3A.of_schedWr J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) wS HS SSz um har
      (fun _ _ => rfl) ⟨utFr_entA J.sys.ent blk2 kb hvsT, sysl2⟩ sq2 (poolOff_keepTableA (Z := Z) J.poolOff kb hTable)
      E1.sched scCov ep ntfn reply bufCover idle E1.mcp E1.links sinv (utPp_j5A J osk kb hirqW τ)
      (utPp_j7A J wS osk kb τ)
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
    { rec_ := J2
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
      vs := fun b hb => I.vs b (kb ▸ hb)
      heap := by rw [kh]; exact I.heap
      link := by rw [cdt]; exact I.link
      orig := by rw [orig]; exact I.orig
      zero := by rw [um]; exact I.zero }

end

end

end Fl4ProofsA64.P3
