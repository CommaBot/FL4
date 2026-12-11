import Fl4ProofsA64.P3.S1aMainKeep
import Fl4ProofsA64.P3.S1aWaitStep
import Fl4ProofsA64.P3.S1aMainUsrApart
import Fl4ProofsA64.P3.S1aMainChain

/-!
P3 (aarch64, W36 slot 1): **a write set as data, and the one frame argument per word class** (`Foot`).

A step's write set is given as TCB words by offset, node words of the current core by offset, and other address windows. "This word is not written"
is then proved once per word class (`Foot.not_tcb`, `not_node`, `not_region` / `not_out`), `KeepW.of_foot` carries a record along the step, and
`Foot.Sep.of_exit` gives the placement every one of them needs from the exit state of the previous step, so no step proves it by hand.
Adapters: `WaitIpcW.sub`, `ChooseSwitchW.sub`, `WaitW.sub`.

No premise beyond those in the statements. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

local notation "wa" => core.num.U64.wrapping_add

/-- A write footprint as data: TCB words (thread, byte offsets), node words of the current core (a predicate on the offset: the scheduler's set has an
unbounded range, so it is not a list), other address windows `(lo, len)`. -/
structure Foot where
  tcb : List (U64 × List Nat)
  node : Nat → Prop
  win : List (Nat × Nat)

def Foot.append (F G : Foot) : Foot :=
  { tcb := F.tcb ++ G.tcb, node := fun o => F.node o ∨ G.node o, win := F.win ++ G.win }

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {T : Set U64}

/-- The words a footprint covers at `x`. -/
def Foot.W (F : Foot) (x : S) (b : U64) : Prop :=
  (∃ p ∈ F.tcb, ∃ K : U64, K.val < 4096 ∧ K.val ∈ p.2 ∧ b = wa p.1 K) ∨
  (∃ o : U64, o.val < 4288 ∧ F.node o.val ∧ b = L.nodeAt x (L.cpu x) o) ∨
  (∃ w ∈ F.win, w.1 ≤ b.val ∧ b.val < w.1 + w.2)

/-- The placement a footprint needs: its threads are TCBs, its windows miss every TCB window and the core node. -/
structure Foot.Sep (F : Foot) (T : Set U64) (x : S) : Prop where
  tcbs : TcbPlaced T
  node : NodePlaced st T x (L.cpu x)
  mem : ∀ p ∈ F.tcb, p.1 ∈ T
  winT : ∀ w ∈ F.win, ∀ u ∈ T, w.1 + w.2 ≤ u.val ∨ u.val + 4096 ≤ w.1
  winN : ∀ w ∈ F.win, w.1 + w.2 ≤ L.nodeBase x (L.cpu x) ∨ L.nodeBase x (L.cpu x) + 4288 ≤ w.1

variable {st}

/-- **A TCB word** whose offset the footprint does not list for that thread. -/
theorem Foot.not_tcb {F : Foot} {x : S} (h : Foot.Sep st F T x) {u K : U64} (hu : u ∈ T) (hK : K.val < 4096)
    (n : ∀ p ∈ F.tcb, p.1 = u → K.val ∉ p.2) : ¬ Foot.W st F x (wa u K) := by
  have hua := h.tcbs u hu
  rintro (⟨p, hp, K', hK', m, e⟩ | ⟨o, ho, -, e⟩ | ⟨w, hw, l1, l2⟩)
  · have hpa := h.tcbs _ (h.mem p hp)
    have v := congrArg UScalar.val e
    rw [field_val hua hK, field_val hpa hK'] at v
    have := hua.align
    have := hpa.align
    have eu : p.1 = u := UScalar.eq_of_val_eq (by omega)
    have eK : K'.val = K.val := by omega
    exact n p hp eu (eK ▸ m)
  · exact node_ne_field h.node ho hu hua hK e.symm
  · have := h.winT w hw u hu
    rw [field_val hua hK] at l1 l2
    omega

/-- **A node word** of the current core whose offset is not in the footprint. -/
theorem Foot.not_node {F : Foot} {x : S} (h : Foot.Sep st F T x) {o : U64} (ho : o.val < 4288) (n : ¬ F.node o.val) :
    ¬ Foot.W st F x (L.nodeAt x (L.cpu x) o) := by
  rintro (⟨p, hp, K, hK, -, e⟩ | ⟨o', ho', m, e⟩ | ⟨w, hw, l1, l2⟩)
  · exact node_ne_field h.node ho (h.mem p hp) (h.tcbs _ (h.mem p hp)) hK e
  · by_cases eo : o.val = o'.val
    · exact n (eo ▸ m)
    · exact nodeAt_ne h.node ho ho' eo e
  · rw [nodeAt_val h.node ho] at l1 l2
    have := h.winN w hw
    omega

/-- **A word off the footprint's threads, the core node and the windows**, by address. -/
theorem Foot.not_region {F : Foot} {x : S} (h : Foot.Sep st F T x) {b : U64}
    (t : ∀ p ∈ F.tcb, b.val < p.1.val ∨ p.1.val + 4096 ≤ b.val)
    (nd : b.val < L.nodeBase x (L.cpu x) ∨ L.nodeBase x (L.cpu x) + 4288 ≤ b.val)
    (n : ∀ w ∈ F.win, b.val < w.1 ∨ w.1 + w.2 ≤ b.val) : ¬ Foot.W st F x b := by
  rintro (⟨p, hp, K, hK, -, e⟩ | ⟨o, ho, -, e⟩ | ⟨w, hw, l1, l2⟩)
  · have v := congrArg UScalar.val e
    rw [field_val (h.tcbs _ (h.mem p hp)) hK] at v
    have := t p hp
    omega
  · have v := congrArg UScalar.val e
    rw [nodeAt_val h.node ho] at v
    omega
  · have := n w hw
    omega

/-- **`Ω`, kernel-state, SC, CNode-slot and object words**: outside every TCB window and node, and outside the footprint's windows. -/
theorem Foot.not_out {F : Foot} {x : S} {Cs : Set U64} (h : Foot.Sep st F T x) (hc : L.cpu x ∈ Cs) {b : U64}
    (o : OutsideObjs st T Cs x b) (n : ∀ w ∈ F.win, b.val < w.1 ∨ w.1 + w.2 ≤ b.val) : ¬ Foot.W st F x b := by
  rintro (⟨p, hp, K, hK, -, e⟩ | ⟨k, hk, -, e⟩ | ⟨w, hw, l1, l2⟩)
  · exact out_ne_field o (h.mem p hp) (h.tcbs _ (h.mem p hp)) hK (congrArg UScalar.val e).symm
  · exact out_ne_node o hc h.node hk (congrArg UScalar.val e).symm
  · have := n w hw
    omega

/-- **Write sets compose.** The second footprint's node words are read at `y`; they are the node words at `x` only because `WritesIn` keeps
`ksb` and `cpu`: a step that moves either cannot be appended this way. -/
theorem Foot.writes_trans {F G : Foot} {x y z : S} (a : WritesIn st x y (Foot.W st F x)) (b : WritesIn st y z (Foot.W st G y)) :
    WritesIn st x z (Foot.W st (F.append G) x) := by
  have e : ∀ o, L.nodeAt y (L.cpu y) o = L.nodeAt x (L.cpu x) o := fun o => by rw [a.2.1, nodeAt_of_ksb a.1]
  refine (a.trans b).mono fun w h => ?_
  rcases h with (⟨p, hp, r⟩ | ⟨o, ho, m, r⟩ | ⟨v, hv, r⟩) | (⟨p, hp, r⟩ | ⟨o, ho, m, r⟩ | ⟨v, hv, r⟩)
  · exact Or.inl ⟨p, List.mem_append_left _ hp, r⟩
  · exact Or.inr (Or.inl ⟨o, ho, Or.inl m, r⟩)
  · exact Or.inr (Or.inr ⟨v, List.mem_append_left _ hv, r⟩)
  · exact Or.inl ⟨p, List.mem_append_right _ hp, r⟩
  · exact Or.inr (Or.inl ⟨o, ho, Or.inr m, r.trans (e o)⟩)
  · exact Or.inr (Or.inr ⟨v, List.mem_append_right _ hv, r⟩)

/-- **The transport**: a record whose facts read only the words `Pin` is carried along any step whose footprint misses `Pin`. -/
theorem KeepW.of_foot {F : Foot} {x y : S} {Pin : U64 → Prop} (w : WritesIn st x y (Foot.W st F x))
    (d : ∀ b, Aligned b → Pin b → ¬ Foot.W st F x b) : KeepW st x y Pin :=
  fun b ab h => w.2.2 b ab (d b ab h)

/-- The words `receive_ipc` writes when the thread `r` blocks on the idle endpoint `e`. -/
def footWait (e r : U64) : Foot :=
  { tcb := [(r, [3328, 3336, 3360, 3496, 3504])], node := fun o => o = 16, win := [(e.val, 16)] }

/-- The words `schedule` writes when it switches from `r` to `t`. -/
def footChoose (r t : U64) : Foot :=
  { tcb := [(t, [3480, 3488, 3592]), (r, [3480, 3488])], node := ChooseSwitchOff, win := [] }

theorem WaitIpcW.sub {x : S} {e r b : U64} (he : e.val + 16 ≤ 2 ^ 64) (h : WaitIpcW st x e r b) :
    Foot.W st (footWait e r) x b := by
  have tw : ∀ K : U64, K.val < 4096 → K.val ∈ [3328, 3336, 3360, 3496, 3504] → b = wa r K → Foot.W st (footWait e r) x b :=
    fun K hK m eb => Or.inl ⟨_, List.mem_singleton_self _, K, hK, m, eb⟩
  have win : e.val ≤ b.val → b.val < e.val + 16 → Foot.W st (footWait e r) x b :=
    fun l u => Or.inr (Or.inr ⟨_, List.mem_singleton_self _, l, u⟩)
  rcases h with h | h | h | h | h | h | h | h
  · exact tw 3328#u64 (by simp) (by simp) (by rw [h, stA_eq])
  · exact tw 3336#u64 (by simp) (by simp) h
  · exact tw 3360#u64 (by simp) (by simp) h
  · have a : (layout.node.SCHED_ACTION : U64).val = 16 := by simp [layout.node.SCHED_ACTION]
    exact Or.inr (Or.inl ⟨_, by omega, a, h⟩)
  · exact tw 3496#u64 (by simp) (by simp) h
  · exact tw 3504#u64 (by simp) (by simp) h
  · have v : b.val = e.val := by rw [h, epHeadA_val]
    exact win (by omega) (by omega)
  · have c : (layout.ep.TAIL_STATE : U64).val = 8 := by simp [layout.ep.TAIL_STATE]
    have v : b.val = e.val + 8 := by
      rw [h]; unfold epTSA
      rw [core.num.U64.wrapping_add_val_eq, c]; simp [U64.size_def, U64.numBits]; omega
    exact win (by omega) (by omega)

theorem ChooseSwitchW.sub {x : S} {r t b : U64} (h : ChooseSwitchW st x r t b) : Foot.W st (footChoose r t) x b := by
  have tw : ∀ K : U64, K.val < 4096 → K.val ∈ [3480, 3488, 3592] → b = wa t K → Foot.W st (footChoose r t) x b :=
    fun K hK m eb => Or.inl ⟨_, List.mem_cons_self, K, hK, m, eb⟩
  have rw_ : ∀ K : U64, K.val < 4096 → K.val ∈ [3480, 3488] → b = wa r K → Foot.W st (footChoose r t) x b :=
    fun K hK m eb => Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), K, hK, m, eb⟩
  rcases h with ⟨w, hw, h⟩ | h | ⟨o, ho, hlt, -, h⟩
  · have hw' : w = t ∨ w = r := by simpa using hw
    rcases hw' with rfl | rfl <;> rcases h with h | h
    · exact tw 3480#u64 (by simp) (by simp) h
    · exact tw 3488#u64 (by simp) (by simp) h
    · exact rw_ 3480#u64 (by simp) (by simp) h
    · exact rw_ 3488#u64 (by simp) (by simp) h
  · exact tw 3592#u64 (by simp) (by simp) (by rw [h, inqA_eq])
  · exact Or.inr (Or.inl ⟨o, hlt, ho, h⟩)

end

namespace Wit
open Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **`Foot.Sep` on the main line, from the exit state `s` of the previous step**, read at any `x` with the same kernel base and core (the state after
the user step). The caller gives only which threads are TCBs and which non-TCB object each window lies in. -/
theorem _root_.Fl4ProofsA64.P3.Foot.Sep.of_exit {F : Foot} {g : S1aG BS} {s x : BS} {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64}
    {ia ie : Nat} {K : capability.Cap → Prop}
    (exit : S1aExitState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty s)
    (ks : bL.ksb s = KB) (cs : bL.cpu s = 0#u64) (kx : bL.ksb x = KB) (cx : bL.cpu x = 0#u64)
    (mem : ∀ p ∈ F.tcb, p.1 ∈ g.H.tcbs)
    (win : ∀ w ∈ F.win, ∃ q k, g.H q = some k ∧ k ≠ .tcb ∧ (∀ z, k ≠ .other z) ∧ q.val ≤ w.1 ∧ w.1 + w.2 ≤ q.val + 2 ^ k.bits) :
    Foot.Sep bst F g.H.tcbs x := by
  obtain ⟨Q, R, sq⟩ := sqi_of_exit exit
  have hok := (heap_slots_of_exit exit).1
  have hks : HeapKsOff g.H KB := by
    obtain ⟨⟨_, _, D⟩, -⟩ := exit
    rw [← ks]; exact D.ch.hks
  have nb : bL.nodeBase x (bL.cpu x) = KBn + 223488 := by
    unfold LawfulStore.nodeBase
    rw [kx, cx]
    simp
  have eb : bL.nodeBase x (bL.cpu x) = bL.nodeBase s (bL.cpu s) := by
    unfold LawfulStore.nodeBase
    rw [kx, ks, cx, cs]
  have N := sq.nodes _ sq.cur
  refine
    { tcbs := sq.tcbs
      node := { align := by rw [eb]; exact N.align, fits := by rw [eb]; exact N.fits, disj := by rw [eb]; exact N.disj }
      mem := mem, winT := fun w hw u hu => ?_, winN := fun w hw => ?_ }
  · obtain ⟨q, k, hq, hk, -, l, r⟩ := win w hw
    have hu' : g.H u = some .tcb := hu
    have d := hok.disj q k u .tcb hq hu' (fun e => hk (Option.some.inj (hq.symm.trans (e ▸ hu'))))
    have e12 : 2 ^ (HKind.tcb).bits = 4096 := rfl
    omega
  · obtain ⟨q, k, hq, -, ho, l, r⟩ := win w hw
    have d := hks.1 q k hq ho
    rw [kbv] at d
    omega

end Wit

end Fl4ProofsA64.P3
