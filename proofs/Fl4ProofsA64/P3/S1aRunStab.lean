import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P3.EpRelA

/-!
P3 (aarch64, W36 slot 4): **`RunCtx` is stable under every write that avoids its footprint** (`RunCtx.of_writes`), and the two writes every step makes between entries: **`RunCtx.wrFip`** (the entry prefix's `FAULT_IP` write of the current thread)
and **`RunCtx.userRegs`** (a user step: any thread's saved registers `r < 37` change).

`RcFoot st c s b`: the words `RunCtx` reads: the current thread's `STATE`, `FLAGS`, yield, `SC`, `IN_QUEUES` and IPC-buffer words, its slot 0 and slot 2 (both words of each cap), and the seven node words (`CUR_THREAD`, `IDLE_THREAD`,
`SCHED_ACTION`, `CUR_SC`, `REPROGRAM`, `TIMER_MIN`, `RELEASE_HEAD`). `RunCtx.of_writes`: a `WritesIn st s s' A` keeps `RunCtx` when every written word is either outside `RcFoot` or ends with the value it had (the `Or`).
**`RunCtx` mentions no saved register**, so `wrFip` and `userRegs` hold with no further premise but the TCB placement (`TcbPlaced T`, distinct TCBs are `2 ^ 12` apart).
Premises: none (hypotheses only). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- **The words `RunCtx` reads** (module docstring). -/
def RcFoot (st : machine.Store S) [L : LawfulStore st] (c : U64) (s : S) (b : U64) : Prop :=
  b = slotIdx c 0#u64 ∨ b = wa (slotIdx c 0#u64) 8#u64 ∨ b = slotIdx c 2#u64 ∨ b = wa (slotIdx c 2#u64) 8#u64 ∨
  b = stA c ∨ b = wa c 3456#u64 ∨ b = scA c ∨ b = yieldA c ∨ b = wa c 3512#u64 ∨ b = inqA c ∨
  b = L.nodeAt s (L.cpu s) layout.node.CUR_THREAD ∨ b = L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD ∨
  b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨ b = L.nodeAt s (L.cpu s) layout.node.CUR_SC ∨
  b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨ b = L.nodeAt s (L.cpu s) layout.node.TIMER_MIN ∨
  b = L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD

/-- **The words `RunCtx0` reads**: `RcFoot` without the IPC buffer's three words (slot 2 and the TCB's buffer word). -/
def RcFoot0 (st : machine.Store S) [L : LawfulStore st] (c : U64) (s : S) (b : U64) : Prop :=
  b = slotIdx c 0#u64 ∨ b = wa (slotIdx c 0#u64) 8#u64 ∨
  b = stA c ∨ b = wa c 3456#u64 ∨ b = scA c ∨ b = yieldA c ∨ b = inqA c ∨
  b = L.nodeAt s (L.cpu s) layout.node.CUR_THREAD ∨ b = L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD ∨
  b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨ b = L.nodeAt s (L.cpu s) layout.node.CUR_SC ∨
  b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨ b = L.nodeAt s (L.cpu s) layout.node.TIMER_MIN ∨
  b = L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD

/-- **`RunCtx0` survives a write that avoids its footprint `RcFoot0`** (module docstring; the main lemma, `RunCtx.of_writes` is its corollary). -/
theorem RunCtx0.of_writes {T : Set U64} {c sc cn : U64} {s s' : S} {A : U64 → Prop} (R : RunCtx0 st T c sc cn s)
    (w : WritesIn st s s' A) (hA : ∀ b, A b → ¬ RcFoot0 st c s b ∨ L.mem s' b = L.mem s b) : RunCtx0 st T c sc cn s' := by
  have hk := w.1
  have hc := w.2.1
  have c4 := R.taddr.align
  have c5 := R.taddr.fits
  have kp : ∀ b, RcFoot0 st c s b → Aligned b → L.mem s' b = L.mem s b := fun b hF hb => by
    by_cases hAb : A b
    · exact (hA b hAb).resolve_left (fun h => h hF)
    · exact w.2.2 b hb hAb
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → RcFoot0 st c s (L.nodeAt s (L.cpu s) o) →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8 hF
    rw [hc, nodeAt_of_ksb hk]
    exact kp _ hF (nodeAt_aligned R.placed ho h8)
  have tw : ∀ K b : U64, b = wa c K → K.val < 4096 → K.val % 8 = 0 → RcFoot0 st c s b → L.mem s' b = L.mem s b := by
    intro K b hb hK h8 hF
    refine kp b hF ?_
    unfold Aligned
    rw [hb, tw_val c5 hK]
    omega
  have cp : ∀ i : U64, i.val < 7 → RcFoot0 st c s (slotIdx c i) → RcFoot0 st c s (wa (slotIdx c i) 8#u64) →
      capA st s' (slotIdx c i) = capA st s (slotIdx c i) := by
    intro i hi h1 h2
    have v1 : (slotIdx c i).val = c.val + i.val * 32 := slotIdx_val c5 hi
    have v2 : (wa (slotIdx c i) 8#u64).val = c.val + i.val * 32 + 8 := by
      rw [core.num.U64.wrapping_add_val_eq]
      simp [U64.size_def, U64.numBits, v1]
      omega
    unfold capA
    rw [kp _ h1 (by unfold Aligned; omega), kp _ h2 (by unfold Aligned; omega)]
  have hst : stA c = wa c 3328#u64 := stA_eq c
  have n0 : RcFoot0 st c s (slotIdx c 0#u64) := Or.inl rfl
  have n1 : RcFoot0 st c s (wa (slotIdx c 0#u64) 8#u64) := Or.inr (Or.inl rfl)
  have eCur : L.curW s' = L.curW s := nd layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD]) (by unfold RcFoot0; simp)
  have eIdle : L.idleW s' = L.idleW s := nd layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD])
    (by simp [layout.node.IDLE_THREAD]) (by unfold RcFoot0; simp)
  have eAct : L.actionW s' = L.actionW s := nd layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
    (by simp [layout.node.SCHED_ACTION]) (by unfold RcFoot0; simp)
  have eCsc : L.cscW s' = L.cscW s := nd layout.node.CUR_SC (by simp [layout.node.CUR_SC])
    (by simp [layout.node.CUR_SC]) (by unfold RcFoot0; simp)
  have eRep : L.mem s' (L.nodeA s' layout.node.REPROGRAM) = L.mem s (L.nodeA s layout.node.REPROGRAM) :=
    nd layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by unfold RcFoot0; simp)
  have eTm : L.mem s' (L.nodeA s' layout.node.TIMER_MIN) = L.mem s (L.nodeA s layout.node.TIMER_MIN) :=
    nd layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by unfold RcFoot0; simp)
  have eRh : L.mem s' (L.nodeA s' layout.node.RELEASE_HEAD) = L.mem s (L.nodeA s layout.node.RELEASE_HEAD) :=
    nd layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by unfold RcFoot0; simp)
  have pl : NodePlaced st T s' (L.cpu s') := by
    obtain ⟨a1, a2, a3⟩ := R.placed
    have e : L.nodeBase s' (L.cpu s') = L.nodeBase s (L.cpu s) := by simp [LawfulStore.nodeBase, hk, hc]
    exact ⟨by rw [e]; exact a1, by rw [e]; exact a2, by rw [e]; exact a3⟩
  refine { R with
    cur := eCur.trans R.cur
    nidle := ?_
    run := ?_
    flags := ?_
    yld := ?_
    scw := ?_
    inq := ?_
    cnode := ?_
    placed := pl
    csc := eCsc.trans R.csc
    act := eAct.trans R.act
    repr := eRep.trans R.repr
    tmin := eTm.trans R.tmin
    rhd := eRh.trans R.rhd }
  · rw [eIdle]; exact R.nidle
  · rw [tw 3328#u64 (stA c) hst (by simp) (by simp) (by unfold RcFoot0; simp)]; exact R.run
  · rw [tw 3456#u64 _ rfl (by simp) (by simp) (by unfold RcFoot0; simp)]; exact R.flags
  · rw [tw 3472#u64 (yieldA c) rfl (by simp) (by simp) (by unfold RcFoot0; simp)]; exact R.yld
  · rw [tw 3464#u64 (scA c) rfl (by simp) (by simp) (by unfold RcFoot0; simp)]; exact R.scw
  · rw [tw 3592#u64 (inqA c) rfl (by simp) (by simp) (by unfold RcFoot0; simp)]; exact R.inq
  · rw [cp 0#u64 (by simp) n0 n1]; exact R.cnode



/-- **`RcFoot0` is part of `RcFoot`, and `RcFoot` adds exactly the IPC buffer's three words.** -/
theorem RcFoot0.toFoot {c : U64} {s : S} {b : U64} (h : RcFoot0 st c s b) : RcFoot st c s b := by
  unfold RcFoot0 at h; unfold RcFoot
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem RcFoot.split {c : U64} {s : S} {b : U64} (h : RcFoot st c s b) :
    RcFoot0 st c s b ∨ b = slotIdx c 2#u64 ∨ b = wa (slotIdx c 2#u64) 8#u64 ∨ b = wa c 3512#u64 := by
  unfold RcFoot at h; unfold RcFoot0
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **`RunCtx` survives a write that avoids its footprint** (module docstring): `RunCtx0.of_writes` and the buffer's two fields. -/
theorem RunCtx.of_writes {T : Set U64} {c sc cn ib : U64} {s s' : S} {A : U64 → Prop} (R : RunCtx st T c sc cn ib s)
    (w : WritesIn st s s' A) (hA : ∀ b, A b → ¬ RcFoot st c s b ∨ L.mem s' b = L.mem s b) : RunCtx st T c sc cn ib s' := by
  have R0 := R.toRunCtx0.of_writes w (fun b hb => (hA b hb).imp_left (fun h h0 => h h0.toFoot))
  have c4 := R.taddr.align
  have c5 := R.taddr.fits
  have kp : ∀ b, RcFoot st c s b → Aligned b → L.mem s' b = L.mem s b := fun b hF hb => by
    by_cases hAb : A b
    · exact (hA b hAb).resolve_left (fun h => h hF)
    · exact w.2.2 b hb hAb
  have v1 : (slotIdx c 2#u64).val = c.val + 64 := by
    have := slotIdx_val (t := c) (i := 2#u64) c5 (by simp)
    simpa using this
  have v2 : (wa (slotIdx c 2#u64) 8#u64).val = c.val + 72 := by
    rw [core.num.U64.wrapping_add_val_eq]
    simp [U64.size_def, U64.numBits, v1]
    omega
  refine { toRunCtx0 := R0, ibv := ?_, ibcap := ?_ }
  · obtain ⟨iv, h1, h2⟩ := R.ibv
    have h3512 : L.mem s' (wa c 3512#u64) = L.mem s (wa c 3512#u64) :=
      kp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (by unfold Aligned; rw [tw_val c5 (by simp)]; simp; omega)
    exact ⟨iv, h3512.trans h1, h2⟩
  · unfold capA
    rw [kp _ (Or.inr (Or.inr (Or.inl rfl))) (by unfold Aligned; omega),
      kp _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by unfold Aligned; omega)]
    exact R.ibcap

/-- **A word of the `RunCtx0` footprint is a TCB word of `c` at a small or high offset, or lies outside every TCB of `T`.** -/
theorem rcFoot0_cases {T : Set U64} {c sc cn : U64} {s : S} {b : U64} (R : RunCtx0 st T c sc cn s) (h : RcFoot0 st c s b) :
    (∃ K : Nat, b.val = c.val + K ∧ (K < 256 ∨ (3328 ≤ K ∧ K < 4096))) ∨ (∀ t ∈ T, b.val < t.val ∨ t.val + 4096 ≤ b.val) := by
  have c5 := R.taddr.fits
  have s0 : (slotIdx c 0#u64).val = c.val := by
    have := slotIdx_val (t := c) (i := 0#u64) c5 (by simp)
    simpa using this
  have s2 : (slotIdx c 2#u64).val = c.val + 64 := by
    have := slotIdx_val (t := c) (i := 2#u64) c5 (by simp)
    simpa using this
  have w : ∀ x : U64, x.val + 8 < 2 ^ 64 → (wa x 8#u64).val = x.val + 8 := by
    intro x hx
    rw [core.num.U64.wrapping_add_val_eq]
    simp [U64.size_def, U64.numBits]
    omega
  have tk : ∀ K : U64, K.val < 4096 → (wa c K).val = c.val + K.val := fun K hK => tw_val c5 hK
  have hn : ∀ o : U64, o.val < 4288 → ∀ t ∈ T, (L.nodeAt s (L.cpu s) o).val < t.val ∨ t.val + 4096 ≤ (L.nodeAt s (L.cpu s) o).val :=
    fun o ho t ht => nodeAt_out R.placed ho ht
  unfold RcFoot0 at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, by omega, Or.inl (by norm_num)⟩
  · exact Or.inl ⟨8, by rw [w _ (by omega)]; omega, Or.inl (by norm_num)⟩
  · exact Or.inl ⟨3328, by rw [stA_eq, tk _ (by simp)]; simp, Or.inr (by norm_num)⟩
  · exact Or.inl ⟨3456, by rw [tk _ (by simp)]; simp, Or.inr (by norm_num)⟩
  · exact Or.inl ⟨3464, by unfold scA; rw [tk _ (by simp)]; simp, Or.inr (by norm_num)⟩
  · exact Or.inl ⟨3472, by unfold yieldA; rw [tk _ (by simp)]; simp, Or.inr (by norm_num)⟩
  · exact Or.inl ⟨3592, by unfold inqA; rw [tk _ (by simp)]; simp, Or.inr (by norm_num)⟩
  · exact Or.inr (hn _ (by simp [layout.node.CUR_THREAD]))
  · exact Or.inr (hn _ (by simp [layout.node.IDLE_THREAD]))
  · exact Or.inr (hn _ (by simp [layout.node.SCHED_ACTION]))
  · exact Or.inr (hn _ (by simp [layout.node.CUR_SC]))
  · exact Or.inr (hn _ (by simp [layout.node.REPROGRAM]))
  · exact Or.inr (hn _ (by simp [layout.node.TIMER_MIN]))
  · exact Or.inr (hn _ (by simp [layout.node.RELEASE_HEAD]))


/-- **A word of the `RunCtx0` footprint is a word of `c`'s TCB, or one of the seven node words.** -/
theorem rcFoot0_nodeCases {T : Set U64} {c sc cn : U64} {s : S} {b : U64} (R : RunCtx0 st T c sc cn s) (h : RcFoot0 st c s b) :
    (∃ K : Nat, b.val = c.val + K ∧ K < 4096) ∨ (∃ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16 ∨ o.val = 24 ∨ o.val = 56 ∨ o.val = 64 ∨ o.val = 112) ∧ b = L.nodeAt s (L.cpu s) o) := by
  have c5 := R.taddr.fits
  have s0 : (slotIdx c 0#u64).val = c.val := by
    have := slotIdx_val (t := c) (i := 0#u64) c5 (by simp)
    simpa using this
  have s2 : (slotIdx c 2#u64).val = c.val + 64 := by
    have := slotIdx_val (t := c) (i := 2#u64) c5 (by simp)
    simpa using this
  have w : ∀ x : U64, x.val + 8 < 2 ^ 64 → (wa x 8#u64).val = x.val + 8 := by
    intro x hx
    rw [core.num.U64.wrapping_add_val_eq]
    simp [U64.size_def, U64.numBits]
    omega
  have tk : ∀ K : U64, K.val < 4096 → (wa c K).val = c.val + K.val := fun K hK => tw_val c5 hK
  have hn : ∀ o : U64, o.val < 4288 → ∀ t ∈ T, (L.nodeAt s (L.cpu s) o).val < t.val ∨ t.val + 4096 ≤ (L.nodeAt s (L.cpu s) o).val :=
    fun o ho t ht => nodeAt_out R.placed ho ht
  unfold RcFoot0 at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, by omega, by norm_num⟩
  · exact Or.inl ⟨8, by rw [w _ (by omega)]; omega, by norm_num⟩
  · exact Or.inl ⟨3328, by rw [stA_eq, tk _ (by simp)]; simp, by norm_num⟩
  · exact Or.inl ⟨3456, by rw [tk _ (by simp)]; simp, by norm_num⟩
  · exact Or.inl ⟨3464, by unfold scA; rw [tk _ (by simp)]; simp, by norm_num⟩
  · exact Or.inl ⟨3472, by unfold yieldA; rw [tk _ (by simp)]; simp, by norm_num⟩
  · exact Or.inl ⟨3592, by unfold inqA; rw [tk _ (by simp)]; simp, by norm_num⟩
  · exact Or.inr ⟨layout.node.CUR_THREAD, by simp [layout.node.CUR_THREAD], rfl⟩
  · exact Or.inr ⟨layout.node.IDLE_THREAD, by simp [layout.node.IDLE_THREAD], rfl⟩
  · exact Or.inr ⟨layout.node.SCHED_ACTION, by simp [layout.node.SCHED_ACTION], rfl⟩
  · exact Or.inr ⟨layout.node.CUR_SC, by simp [layout.node.CUR_SC], rfl⟩
  · exact Or.inr ⟨layout.node.REPROGRAM, by simp [layout.node.REPROGRAM], rfl⟩
  · exact Or.inr ⟨layout.node.TIMER_MIN, by simp [layout.node.TIMER_MIN], rfl⟩
  · exact Or.inr ⟨layout.node.RELEASE_HEAD, by simp [layout.node.RELEASE_HEAD], rfl⟩



/-- **A word of the footprint is a TCB word of `c` at a small or high offset, or lies outside every TCB of `T`.** -/
theorem rcFoot_cases {T : Set U64} {c sc cn ib : U64} {s : S} {b : U64} (R : RunCtx st T c sc cn ib s) (h : RcFoot st c s b) :
    (∃ K : Nat, b.val = c.val + K ∧ (K < 256 ∨ (3328 ≤ K ∧ K < 4096))) ∨ (∀ t ∈ T, b.val < t.val ∨ t.val + 4096 ≤ b.val) := by
  have c5 := R.taddr.fits
  have tk : ∀ K : U64, K.val < 4096 → (wa c K).val = c.val + K.val := fun K hK => tw_val c5 hK
  have s2 : (slotIdx c 2#u64).val = c.val + 64 := by
    have := slotIdx_val (t := c) (i := 2#u64) c5 (by simp)
    simpa using this
  rcases RcFoot.split h with h0 | rfl | rfl | rfl
  · exact rcFoot0_cases R.toRunCtx0 h0
  · exact Or.inl ⟨64, by omega, Or.inl (by norm_num)⟩
  · refine Or.inl ⟨72, ?_, Or.inl (by norm_num)⟩
    rw [core.num.U64.wrapping_add_val_eq]
    simp [U64.size_def, U64.numBits, s2]
    omega
  · exact Or.inl ⟨3512, by rw [tk _ (by simp)]; simp, Or.inr (by norm_num)⟩

/-- **A word of the footprint is a word of `c`'s TCB, or one of the seven node words.** -/
theorem rcFoot_nodeCases {T : Set U64} {c sc cn ib : U64} {s : S} {b : U64} (R : RunCtx st T c sc cn ib s) (h : RcFoot st c s b) :
    (∃ K : Nat, b.val = c.val + K ∧ K < 4096) ∨ (∃ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16 ∨ o.val = 24 ∨ o.val = 56 ∨ o.val = 64 ∨ o.val = 112) ∧ b = L.nodeAt s (L.cpu s) o) := by
  have c5 := R.taddr.fits
  have tk : ∀ K : U64, K.val < 4096 → (wa c K).val = c.val + K.val := fun K hK => tw_val c5 hK
  have s2 : (slotIdx c 2#u64).val = c.val + 64 := by
    have := slotIdx_val (t := c) (i := 2#u64) c5 (by simp)
    simpa using this
  rcases RcFoot.split h with h0 | rfl | rfl | rfl
  · exact rcFoot0_nodeCases R.toRunCtx0 h0
  · exact Or.inl ⟨64, by omega, by norm_num⟩
  · refine Or.inl ⟨72, ?_, by norm_num⟩
    rw [core.num.U64.wrapping_add_val_eq]
    simp [U64.size_def, U64.numBits, s2]
    omega
  · exact Or.inl ⟨3512, by rw [tk _ (by simp)]; simp, by norm_num⟩

/-- **A saved register word (`r < 37`) of a TCB of `T` is no `RunCtx0` footprint word.** -/
theorem RcFoot0.not_reg {T : Set U64} {c sc cn : U64} {s : S} (R : RunCtx0 st T c sc cn s)
    {t r : U64} (ht : t ∈ T) (hta : TcbAddr t) (hr : r.val < 37) : ¬ RcFoot0 st c s (Endp.regA t r) := by
  intro hF
  have va := Endp.regA_val hta hr
  have ac := R.taddr.align
  have at' := hta.align
  rcases rcFoot0_cases R hF with ⟨K, h1, h2⟩ | hn
  · by_cases hte : t = c
    · subst hte
      omega
    · have hne : t.val ≠ c.val := fun e => hte (UScalar.eq_of_val_eq e)
      omega
  · have := hn t ht
    omega

/-- **`RunCtx0` survives a user step**: any thread's saved registers `r < 37` may change. -/
theorem RunCtx0.userRegs {T : Set U64} {c sc cn : U64} {s s' : S} (R : RunCtx0 st T c sc cn s) (hTP : TcbPlaced T)
    (w : WritesIn st s s' (fun b => ∃ t ∈ T, ∃ r : U64, r.val < 37 ∧ b = Endp.regA t r)) :
    RunCtx0 st T c sc cn s' :=
  R.of_writes w (fun b ⟨t, ht, r, hr, e⟩ => Or.inl (e ▸ RcFoot0.not_reg R ht (hTP t ht) hr))

/-- **`RunCtx0` survives the entry prefix's `FAULT_IP` write of the current thread.** -/
theorem RunCtx0.wrFip {T : Set U64} {c sc cn : U64} {s : S} (R : RunCtx0 st T c sc cn s) (v : U64) :
    RunCtx0 st T c sc cn (L.wr s (Endp.regA c layout.reg.FAULT_IP) v) := by
  have va := Endp.regA_val R.taddr (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
  have hal : Aligned (Endp.regA c layout.reg.FAULT_IP) := by
    unfold Aligned
    have := R.taddr.align
    omega
  exact R.of_writes (writesIn_wr hal) (fun b hb => Or.inl (by
    rw [hb]; exact RcFoot0.not_reg R R.inT R.taddr (by simp [layout.reg.FAULT_IP])))

/-- **A saved register word (`r < 37`) of a TCB of `T` is no footprint word.** -/
theorem RcFoot.not_reg {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s)
    {t r : U64} (ht : t ∈ T) (hta : TcbAddr t) (hr : r.val < 37) : ¬ RcFoot st c s (Endp.regA t r) := by
  intro hF
  have va := Endp.regA_val hta hr
  have ac := R.taddr.align
  have at' := hta.align
  rcases rcFoot_cases R hF with ⟨K, h1, h2⟩ | hn
  · by_cases hte : t = c
    · subst hte
      omega
    · have hne : t.val ≠ c.val := fun e => hte (UScalar.eq_of_val_eq e)
      omega
  · have := hn t ht
    omega

/-- **`RunCtx` survives a user step**: any thread's saved registers `r < 37` may change. -/
theorem RunCtx.userRegs {T : Set U64} {c sc cn ib : U64} {s s' : S} (R : RunCtx st T c sc cn ib s) (hTP : TcbPlaced T)
    (w : WritesIn st s s' (fun b => ∃ t ∈ T, ∃ r : U64, r.val < 37 ∧ b = Endp.regA t r)) :
    RunCtx st T c sc cn ib s' :=
  R.of_writes w (fun b ⟨t, ht, r, hr, e⟩ => Or.inl (e ▸ RcFoot.not_reg R ht (hTP t ht) hr))

/-- **`RunCtx` survives the entry prefix's `FAULT_IP` write of the current thread.** -/
theorem RunCtx.wrFip {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s) (v : U64) :
    RunCtx st T c sc cn ib (L.wr s (Endp.regA c layout.reg.FAULT_IP) v) := by
  have va := Endp.regA_val R.taddr (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
  have hal : Aligned (Endp.regA c layout.reg.FAULT_IP) := by
    unfold Aligned
    have := R.taddr.align
    omega
  exact R.of_writes (writesIn_wr hal) (fun b hb => Or.inl (by
    rw [hb]; exact RcFoot.not_reg R R.inT R.taddr (by simp [layout.reg.FAULT_IP])))


/-- **A node word that is none of the seven `RunCtx` reads is no footprint word.** -/
theorem RcFoot.not_node {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s) {o : U64} (ho : o.val < 4288)
    (h0 : o.val ≠ 0) (h8 : o.val ≠ 8) (h16 : o.val ≠ 16) (h24 : o.val ≠ 24) (h56 : o.val ≠ 56) (h64 : o.val ≠ 64)
    (h112 : o.val ≠ 112) : ¬ RcFoot st c s (L.nodeAt s (L.cpu s) o) := by
  intro h
  rcases rcFoot_nodeCases R h with ⟨K, h1, h2⟩ | ⟨o', ho', e⟩
  · have := nodeAt_out R.placed ho R.inT
    omega
  · have e' := congrArg UScalar.val e
    have hlt : o'.val < 4288 := by omega
    rw [nodeAt_val R.placed ho, nodeAt_val R.placed hlt] at e'
    omega

end

end Fl4ProofsA64.P3
