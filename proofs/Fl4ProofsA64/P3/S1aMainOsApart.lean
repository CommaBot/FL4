import Fl4ProofsA64.P3.S1aMainSeg45

/-!
P3 (aarch64, Wave 36 slot 5 for the Architect): **object words are apart from every `OS` slot** (general leaves; no step is named) and the step-4 instance (`sspWOS_of_exit`).

An `OS` slot lies in one heap object (`SlotPlaced`: a TCB below offset `224`, or an `other` object), the heap's objects are pairwise disjoint (`HeapOK`), and no heap object meets the node region `[kb + 223488, kb + 772352)` (`HeapKsOff`). Three classes:
* **(T) `os_apart_tcb`**: a word of a heap TCB at an offset in `[224, 4096)` is in no `OS` slot (the registers' offsets `< 37·8` are all `< 224`: no; the thread state, MCP, priority, SC, `IN_QUEUES`, `DOM` words are `≥ 224`);
* **(S) `os_apart_sc`**: a word of a heap SC object is in no `OS` slot;
* **(N) `os_apart_node`**: a node-region word (the node words `nodeAt s c o` of a core `c < 128`) is in no `OS` slot (`hc : (L.cpu s).val < 128`, the shape of `nodeAt_valSc`).
`sspW_os`: the whole write set `SspW` of the step-4 system call is off the `OS` slots, from the three leaves; `sspWOS_of_exit`: `SspWOS` from `S1aExitState`, `RunCtx` and `MainInv`.
Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section leaves
variable {H : Heap} {OS : Set U64}

/-- **(T) A word of a heap TCB at offset `≥ 224` is in no `OS` slot.** -/
theorem os_apart_tcb (hok : HeapOK H) (hsp : SlotPlaced H OS) {t w : U64} (ht : H t = some .tcb)
    (h1 : t.val + 224 ≤ w.val) (h2 : w.val < t.val + 4096) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, h224, hk⟩ := hsp z hz
  by_cases e : q = t
  · subst e
    rw [ht] at hq
    cases hq
    have := h224 rfl
    omega
  · have d := hok.disj q k t .tcb hq ht e
    have e12 : (HKind.tcb).bits = 12 := rfl
    rw [e12] at d
    omega

/-- **(S) A word of a heap SC object is in no `OS` slot.** -/
theorem os_apart_sc (hok : HeapOK H) (hsp : SlotPlaced H OS) {sc w : U64} {zz : Nat} (hs : H sc = some (.sc zz))
    (h1 : sc.val ≤ w.val) (h2 : w.val < sc.val + 2 ^ zz) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, h224, hk⟩ := hsp z hz
  by_cases e : q = sc
  · subst e
    rw [hs] at hq
    cases hq
    rcases hk with hk | ⟨z', hk⟩ <;> cases hk
  · have d := hok.disj q k sc _ hq hs e
    have ez : (HKind.sc zz).bits = zz := rfl
    rw [ez] at d
    omega

/-- **(N) A word of the node region is in no `OS` slot** (no heap object meets the node region). -/
theorem os_apart_node {kb : U64} (hks : HeapKsOff H kb) (hsp : SlotPlaced H OS) {w : U64}
    (h1 : kb.val + 223488 ≤ w.val) (h2 : w.val < kb.val + 772352) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, h224, hk⟩ := hsp z hz
  rcases hk with hk | ⟨z', hk⟩
  · subst hk
    have d := hks.1 q .tcb hq (fun z' h => by cases h)
    simp only [HKind.bits] at d hhi
    omega
  · subst hk
    have d := hks.2 q z' hq
    simp only [HKind.bits] at hhi
    omega

end leaves

theorem scA_val' {t : U64} (h : TcbAddr t) : (scA t).val = t.val + 3464 := by
  have := h.fits
  simp [scA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

section sspw
variable {H : Heap} {OS : Set U64}

/-- **`SspW` is off every `OS` slot** (the step-4 system call's write set; module docstring). -/
theorem sspW_os {kb : U64} (hok : HeapOK H) (hsp : SlotPlaced H OS) (hks : HeapKsOff H kb) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    {x : BS} (hkx : bL.ksb x = kb) (hcx : (bL.cpu x).val < 128) {r t sc mcp : U64} {zz : Nat}
    (hr : H r = some .tcb) (hrA : TcbAddr r) (ht : H t = some .tcb) (htA : TcbAddr t) (hsc : H sc = some (.sc zz)) :
    ∀ b, SspW x r t sc mcp b → ∀ z ∈ OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
  intro b hb
  have hfr := hrA.fits
  have hft := htA.fits
  have hz7 := hok.scmin sc zz hsc
  have hfit := hok.fits sc _ hsc
  simp only [HKind.bits] at hfit
  have p7 : 2 ^ 7 ≤ 2 ^ zz := Nat.pow_le_pow_right (by norm_num) hz7
  rcases hb with (e | e | e | e | e) | e
  · have v : b.val = r.val + 3328 := by rw [e, vStA hrA]
    exact os_apart_tcb hok hsp hr (by omega) (by omega)
  · have v : b.val = t.val + 3440 := by rw [e, waV (by simp; omega)]; simp
    exact os_apart_tcb hok hsp ht (by omega) (by omega)
  · have v : b.val = t.val + 3448 := by rw [e, prioA_val htA]
    exact os_apart_tcb hok hsp ht (by omega) (by omega)
  · have v : b.val = t.val + 3464 := by rw [e, scA_val' htA]
    exact os_apart_tcb hok hsp ht (by omega) (by omega)
  · have v : b.val = sc.val + 24 := by
      rw [e]; unfold scTcbA
      rw [waV (by simp [layout.sc.TCB]; omega)]; simp [layout.sc.TCB]
    exact os_apart_sc hok hsp hsc (by omega) (by omega)
  · have hk6 : bL.ksb (sspX x r t sc mcp) = kb := by
      unfold sspX; simp only [LawfulStore.ksb_wr]; exact hkx
    have hc6 : (bL.cpu (sspX x r t sc mcp)).val < 128 := by
      unfold sspX; simp only [LawfulStore.cpu_wr]; exact hcx
    have hf : (bL.ksb (sspX x r t sc mcp)).val + ksSizeA ≤ 2 ^ 64 := by
      rw [hk6]; unfold ksSizeA; omega
    have nv : ∀ o : U64, o.val < 4288 → b = bL.nodeA (sspX x r t sc mcp) o →
        kb.val + 223488 ≤ b.val ∧ b.val < kb.val + 772352 := fun o ho eb => by
      have h := Fl4ProofsA64.P3.Sched.nodeAt_valSc hf hc6 ho
      rw [hk6] at h
      have hv : b.val = kb.val + 223488 + (bL.cpu (sspX x r t sc mcp)).val * 4288 + o.val := by
        rw [eb]; exact h
      omega
    unfold SchedResW at e
    rcases e with e | e | e | e | e <;>
      exact os_apart_node hks hsp (nv _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
        layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) e).1 (nv _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED,
        layout.node.REPROGRAM, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) e).2

theorem usrBuf_kc (bl : List (U64 × U64)) (s : BS) :
    bL.ksb (usrBuf bst s bl) = bL.ksb s ∧ bL.cpu (usrBuf bst s bl) = bL.cpu s := by
  induction bl generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p l ih =>
    obtain ⟨b, v⟩ := p
    have := ih (bL.wr s b v)
    simpa [usrBuf] using this

theorem usrReg_kc (c : U64) (rl : List (U64 × U64)) (s : BS) :
    bL.ksb (usrReg bst c s rl) = bL.ksb s ∧ bL.cpu (usrReg bst c s rl) = bL.cpu s := by
  induction rl generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p l ih =>
    obtain ⟨b, v⟩ := p
    have := ih (bL.wr s (Endp.regA c b) v)
    simpa [usrReg] using this

theorem usrS4_kc (c : U64) (y : BS) (bl rl : List (U64 × U64)) :
    bL.ksb (rcPre (usrS4 c y bl rl) c) = bL.ksb y ∧ bL.cpu (rcPre (usrS4 c y bl rl) c) = bL.cpu y := by
  have h1 := usrBuf_kc bl y
  have h2 := usrReg_kc c rl (usrBuf bst y bl)
  unfold rcPre usrS4
  simp only [LawfulStore.ksb_wr, LawfulStore.cpu_wr]
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end sspw

/-- **`SspWOS` from the exit state, the run context and `MainInv`** (module docstring). `hcpu`: the current core's index is below `128` (the shape of `nodeAt_valSc`; on the main line `bL.cpu y = 0`). -/
theorem sspWOS_of_exit {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {g1 : S1aG BS} {p : MainP} {y : BS} {ib mcp : U64}
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (R : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y) (inv : MainInv g1.H p y) (hcpu : (bL.cpu y).val < 128) :
    SspWOS g1 p y ib mcp := by
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := exit
  obtain ⟨zz, hzz⟩ := inv.scIn
  have kc := usrS4_kc p.r y (bl4 ib) (rl4 mcp)
  refine ⟨fun b hb z hz => ?_⟩
  exact sspW_os (kb := bL.ksb y) D.ch.del.heap D.ch.col.«case».slot D.ch.hks D.ch.sys.ly.ksw kc.1
    (by rw [kc.2]; exact hcpu) R.inT R.taddr inv.tIn inv.dRsc.tt hzz b hb z hz

end

end Fl4ProofsA64.P3
