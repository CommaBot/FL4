import Fl4ProofsA64.P3.S1aMain8Keep
import Fl4ProofsA64.P3.S1aMainSeg7

/-!
P3 (aarch64, W36 slot 5): **steps 6 and 7 keep the words `Main8` reads** (`keep8_step6`, `keep8_step7`).

`pin8_cases` sorts a word of `Pin8` into: a word of the root thread or of `t` at an offset neither step writes; one of the node words `CONSUMED`, `CUR_TIME`,
`IDLE_SC`, `IDLE_THREAD`; or a word outside both TCBs and the node block. The two write sets are then read off against it. `t`'s `FAULT_TYPE`, which step 6 writes,
is not a word of `Pin8` (its value is exported by `MainRun6Post`). Step 7 rewrites the root SC's two refill amounts and `CONSUMED` with the
values they had; the root SC's `consumed` word (`rsc + 8`) is excluded.
Premises: hypotheses only. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The root thread's offsets in `Pin8`. -/
def ROff8 (k : Nat) : Prop := k = 3440 ∨ k = 3448 ∨ k = 3520 ∨ k = 3432 ∨ k = 3368

/-- The node words `Pin8` reads. -/
def NPin8 (o : U64) : Prop :=
  o = layout.node.CONSUMED ∨ o = layout.node.CUR_TIME ∨ o = layout.node.IDLE_SC ∨ o = layout.node.IDLE_THREAD

/-- A word outside the two TCBs `r`, `t` and the node block of `y`. -/
def Far8 (r t : U64) (y : BS) (b : U64) : Prop :=
  (b.val < r.val ∨ r.val + 4096 ≤ b.val) ∧ (b.val < t.val ∨ t.val + 4096 ≤ b.val) ∧
    ∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt y (bL.cpu y) o

/-- The facts `pin8_cases` needs at `y`. -/
structure Geo8 (p : MainP) (y : BS) : Prop where
  dRsc : MainDisj bst y p.r p.t p.rsc p.cn
  dSc : MainDisj bst y p.r p.t p.sc p.cn
  dI : IdlDisj bst y p.idl p.r p.t p.rsc p.cn
  ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn
  ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn
  placed : NodePlaced bst ∅ y (bL.cpu y)

/-- **The three kinds of pinned words** (module docstring). -/
theorem pin8_cases {p : MainP} {y : BS} (G : Geo8 p y) {b : U64} (h : Pin8 p y b) :
    (∃ k : Nat, ROff8 k ∧ b.val = p.r.val + k) ∨ (∃ k : Nat, TOff8 k ∧ b.val = p.t.val + k) ∨
      (∃ o : U64, NPin8 o ∧ b = bL.nodeAt y (bL.cpu y) o) ∨ Far8 p.r p.t y b := by
  have M := G.dRsc
  have N := G.dSc
  have rf := M.tr.fits
  have tf := M.tt.fits
  have cf := M.cnFit
  -- a root-CNode word is far
  have cnFar : ∀ d : Nat, d < 2 ^ 18 → b.val = p.cn.val + d → Far8 p.r p.t y b := fun d hd e => by
    have c1 := M.cnR
    have c2 := M.cnT
    refine ⟨by omega, by omega, fun o ho e' => ?_⟩
    have := M.nCn o ho
    rw [← e'] at this
    omega
  have scFar : ∀ sc : U64, MainDisj bst y p.r p.t sc p.cn → sc.val ≤ b.val → b.val < sc.val + 128 → Far8 p.r p.t y b := by
    intro sc D lo hi
    have s1 := D.scR
    have s2 := D.scT
    refine ⟨by omega, by omega, fun o ho e' => ?_⟩
    have := D.nSc o ho
    rw [← e'] at this
    omega
  -- a kernel-state word is far
  have ksFar : ∀ k : U64, k.val ≤ 16 → b = wa (bL.ksb y) k → KsDisj (wa (bL.ksb y) k) p.idl p.r p.t p.cn → Far8 p.r p.t y b := by
    intro k hk e d
    refine ⟨e ▸ d.kr, e ▸ d.kt, fun o ho e' => ?_⟩
    have nb : bL.nodeBase y (bL.cpu y) = (bL.ksb y).val + 223488 + (bL.cpu y).val * 4288 := rfl
    have nv := nodeAt_val G.placed ho
    have fit := G.placed.fits
    have kv : (wa (bL.ksb y) k).val = (bL.ksb y).val + k.val := by
      rw [core.num.U64.wrapping_add_val_eq]
      rw [show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size_def, U64.numBits]]
      exact Nat.mod_eq_of_lt (by omega)
    have := congrArg UScalar.val (e.symm.trans e')
    rw [kv, nv, nb] at this
    omega
  rcases h with (hs | hn) | ht | hr | hc
  · exact Or.inr (Or.inr (Or.inr (scFar p.sc N hs.1 hs.2.1)))
  · rcases hn with ⟨lo, hi, -⟩ | e | e | e | e | ⟨k, hk, e⟩ | e | e | e | e | e | e | e | e
    · exact Or.inr (Or.inr (Or.inr (scFar p.rsc M lo hi)))
    · exact Or.inl ⟨3440, by simp [ROff8], e⟩
    · exact Or.inl ⟨3448, by simp [ROff8], e⟩
    · exact Or.inl ⟨3520, by simp [ROff8], e⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      have i1 := G.dI.ir
      have i2 := G.dI.it
      refine ⟨by omega, by omega, fun o ho e' => ?_⟩
      have := G.dI.nI o ho
      rw [← e'] at this
      omega
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hk' : k < 8192 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
      rcases e with e | e
      · exact cnFar (32 * k) (by omega) e
      · exact cnFar (32 * k + 8) (by omega) (by omega)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl rfl, e⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr (Or.inl rfl), e⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr (Or.inr (Or.inl rfl)), e⟩))
    · exact Or.inr (Or.inr (Or.inr (ksFar _ (by simp [layout.ks.DOMAIN_TIME]) e G.ksDT)))
    · exact Or.inr (Or.inr (Or.inr (ksFar _ (by simp [layout.ks.CUR_DOMAIN]) e G.ksCD)))
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr (Or.inr (Or.inr rfl)), e⟩))
    · exact Or.inl ⟨3432, by simp [ROff8], e⟩
    · exact Or.inl ⟨3368, by simp [ROff8], e⟩
  · exact Or.inr (Or.inl ht)
  · rcases hr with e | e
    · exact Or.inl ⟨3432, by simp [ROff8], e⟩
    · exact Or.inl ⟨3368, by simp [ROff8], e⟩
  · rcases hc with ⟨o, hc, e⟩ | e | e | e
    · refine Or.inr (Or.inr (Or.inr (cnFar o ?_ e)))
      unfold COff8 at hc
      omega
    · exact Or.inr (Or.inr (Or.inr (cnFar 88 (by omega) e)))
    · exact Or.inr (Or.inr (Or.inr (cnFar 120 (by omega) e)))
    · exact Or.inr (Or.inr (Or.inr (scFar p.sc N (by omega) (by omega))))

/-- Two 4096-aligned TCBs share a word only at the same thread and offset. -/
theorem tcbWord_eq {u v : U64} (hu : u.val % 4096 = 0) (hv : v.val % 4096 = 0) {k j : Nat} (hk : k < 4096) (hj : j < 4096)
    (e : u.val + k = v.val + j) : k = j := by omega

/-- **Step 6 keeps the pinned words.** -/
theorem keep8_step6 {p : MainP} {y5 z : BS} {rl : List (U64 × U64)} (G : Geo8 p y5) (hrl : ∀ q ∈ rl, q.1.val < 37)
    (w : WritesIn bst y5 z (fun b => UsrAW [] rl p.r b ∨ WrResW bst (rcPre (usrS4 p.r y5 [] rl) p.r) p.r p.t b)) :
    KeepW bst y5 z (Pin8 p y5) := by
  refine KeepW.of_writes w (fun b _ hp hW => ?_)
  have M := G.dRsc
  have hr := M.tr
  have ht := M.tt
  have ra : p.r.val % 4096 = 0 := by simpa using hr.align
  have ta : p.t.val % 4096 = 0 := by simpa using ht.align
  have wU := usr_writes (c := p.r) hr (bl := []) (rl := rl) (by simp) hrl y5
  have kk : bL.ksb (rcPre (usrS4 p.r y5 [] rl) p.r) = bL.ksb y5 := wU.1
  have cc : bL.cpu (rcPre (usrS4 p.r y5 [] rl) p.r) = bL.cpu y5 := wU.2.1
  -- the written word: a TCB word at a `W6Off` offset, or a node word at a `W6NOff` offset
  have shape : (∃ u, (u = p.r ∨ u = p.t) ∧ ∃ j : Nat, W6Off j ∧ b.val = u.val + j) ∨
      ∃ o : U64, W6NOff o.val ∧ o.val < 4288 ∧ b = bL.nodeAt y5 (bL.cpu y5) o := by
    rcases hW with h | h
    · obtain ⟨j, hj, e⟩ := UsrAW.shape hr hrl h
      exact Or.inl ⟨p.r, Or.inl rfl, j, hj, e⟩
    · rcases WrResW.shape hr ht h with h' | ⟨o, h1, h2, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨o, h1, h2, by rw [e, cc, nodeAt_of_ksb kk]⟩
  have jlt : ∀ j, W6Off j → j < 4096 := fun j h => by unfold W6Off at h; omega
  have ua : ∀ u, (u = p.r ∨ u = p.t) → u.val % 4096 = 0 := fun u h => by rcases h with rfl | rfl <;> assumption
  have un : ∀ u, (u = p.r ∨ u = p.t) → ∀ o : U64, o.val < 4288 → ∀ j < 4096, u.val + j ≠ (bL.nodeAt y5 (bL.cpu y5) o).val := by
    intro u hu o ho j hj e
    rcases hu with rfl | rfl
    · have := M.nR o ho; omega
    · have := M.nT o ho; omega
  have ne : p.t.val ≠ p.r.val := M.trne
  rcases pin8_cases G hp with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | ⟨o, ho, e⟩ | far
  · have kl : k < 4096 := by unfold ROff8 at hk; omega
    rcases shape with ⟨u, hu, j, hj, e'⟩ | ⟨o, -, ho, e'⟩
    · have := tcbWord_eq ra (ua u hu) kl (jlt j hj) (e.symm.trans e')
      subst this
      unfold ROff8 W6Off at *; omega
    · exact un p.r (Or.inl rfl) o ho k kl (by rw [← e, e'])
  · have kl : k < 4096 := by unfold TOff8 at hk; omega
    rcases shape with ⟨u, hu, j, hj, e'⟩ | ⟨o, -, ho, e'⟩
    · have := tcbWord_eq ta (ua u hu) kl (jlt j hj) (e.symm.trans e')
      subst this
      unfold TOff8 W6Off at *; omega
    · exact un p.t (Or.inr rfl) o ho k kl (by rw [← e, e'])
  · have ol : o.val < 4288 := by
      rcases ho with rfl | rfl | rfl | rfl <;> simp [layout.node.CONSUMED, layout.node.CUR_TIME, layout.node.IDLE_SC, layout.node.IDLE_THREAD]
    rcases shape with ⟨u, hu, j, hj, e'⟩ | ⟨o', ho', hl, e'⟩
    · exact un u hu o ol j (jlt j hj) (by rw [← e', e])
    · refine nodeAt_ne G.placed ol hl (fun h => ?_) (e.symm.trans e')
      rw [← h] at ho'
      unfold W6NOff at ho'
      rcases ho with rfl | rfl | rfl | rfl <;>
        simp [layout.node.CONSUMED, layout.node.CUR_TIME, layout.node.IDLE_SC, layout.node.IDLE_THREAD] at ho'
  · rcases shape with ⟨u, hu, j, hj, e'⟩ | ⟨o', -, hl, e'⟩
    · have := jlt j hj
      rcases hu with rfl | rfl
      · have := far.1; omega
      · have := far.2.1; omega
    · exact far.2.2 o' hl e'

/-- The TCB offsets step 7 may write. -/
def W7Off (k : Nat) : Prop := k = 528 ∨ k = 512 ∨ k = 3328 ∨ k = 3480 ∨ k = 3488 ∨ k = 3592

/-- The node offsets step 7 may write. -/
def W7NOff (o : Nat) : Prop := o = 0 ∨ o = 16 ∨ o = 24 ∨ o = 40 ∨ o = 56 ∨ o = 80 ∨ o = 120 ∨ o = 128 ∨ 136 ≤ o

/-- **`Step7W` is TCB words at `W7Off`, node words at `W7NOff`, or three words of the root SC.** -/
theorem step7W_shape {r t rsc hi ti b : U64} {z : BS} (hr : TcbAddr r) (ht : TcbAddr t) (hcur : bL.curW z = r)
    (haff : bL.mem z (affA r) = bL.cpu z) (hF : bL.curW (bL.wr z (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem z (regWA r layout.reg.NEXT_IP)) 4#u64)) = r)
    (hA : bL.mem (bL.wr z (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem z (regWA r layout.reg.NEXT_IP)) 4#u64)) (affA r) = bL.cpu z)
    (w : Step7W r t rsc hi ti z b) :
    (∃ u, (u = r ∨ u = t) ∧ ∃ j : Nat, W7Off j ∧ b.val = u.val + j) ∨
      (∃ o : U64, W7NOff o.val ∧ o.val < 4288 ∧ b = bL.nodeAt z (bL.cpu z) o) ∨
      b = core.num.U64.wrapping_add rsc layout.sc.CONSUMED ∨ b = raA rsc hi ∨ b = raA rsc ti := by
  have fv : ∀ u : U64, TcbAddr u → ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := fun u hu K hK => field_val hu hK
  have e528 : ∃ j : Nat, W7Off j ∧ (Endp.regA r layout.reg.FAULT_IP).val = r.val + j := by
    have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
    have := Endp.regA_val hr (i := layout.reg.FAULT_IP) (by omega)
    exact ⟨528, by simp [W7Off], by rw [this, h34]⟩
  have link : ∀ W : List U64, (∀ v ∈ W, v = r ∨ v = t) → LinkOf .Sched W b →
      ∃ u, (u = r ∨ u = t) ∧ ∃ j : Nat, W7Off j ∧ b.val = u.val + j := by
    rintro W hW ⟨v, hv, e | e⟩
    · rcases hW v hv with rfl | rfl
      · exact ⟨v, Or.inl rfl, 3480, by simp [W7Off], by rw [e, nextA_val hr]; simp [nextOff]⟩
      · exact ⟨v, Or.inr rfl, 3480, by simp [W7Off], by rw [e, nextA_val ht]; simp [nextOff]⟩
    · rcases hW v hv with rfl | rfl
      · exact ⟨v, Or.inl rfl, 3488, by simp [W7Off], by rw [e, prevA_val hr]; simp [prevOff]⟩
      · exact ⟨v, Or.inr rfl, 3488, by simp [W7Off], by rw [e, prevA_val ht]; simp [prevOff]⟩
  set x := bL.wr z (Endp.regA r layout.reg.FAULT_IP)
    (core.num.U64.wrapping_sub (bL.mem z (regWA r layout.reg.NEXT_IP)) 4#u64) with hx
  have kx : bL.ksb x = bL.ksb z := LawfulStore.ksb_wr _ _ _
  have cx : bL.cpu x = bL.cpu z := LawfulStore.cpu_wr _ _ _
  have nx : ∀ o, bL.nodeAt x (bL.cpu x) o = bL.nodeAt z (bL.cpu z) o := fun o => by rw [cx, nodeAt_of_ksb kx]
  have node : ∀ P : Nat → Prop, (∀ n, P n → W7NOff n) → bL.NodeOf x (bL.cpu x) P b →
      ∃ o : U64, W7NOff o.val ∧ o.val < 4288 ∧ b = bL.nodeAt z (bL.cpu z) o := by
    rintro P hP ⟨o, h1, h2, -, e⟩
    exact ⟨o, hP _ h1, h2, by rw [e, nx]⟩
  have nodeA : ∀ o : U64, W7NOff o.val → o.val < 4288 → b = bL.nodeA x o →
      ∃ o' : U64, W7NOff o'.val ∧ o'.val < 4288 ∧ b = bL.nodeAt z (bL.cpu z) o' := fun o h1 h2 e =>
    ⟨o, h1, h2, by rw [e]; exact nx o⟩
  rcases w with e | w
  · obtain ⟨j, hj, v⟩ := e528
    exact Or.inl ⟨r, Or.inl rfl, j, hj, by rw [e]; exact v⟩
  rcases w with (w | w) | w | w
  · rcases w with w | w | w | w
    · rw [hF, hA] at w
      rcases w with w | w | w | w
      · refine Or.inl (link _ (fun v hv => ?_) w)
        simpa using hv
      · refine Or.inr (Or.inl (node _ (fun n hn => ?_) w))
        unfold W7NOff; omega
      · exact Or.inl ⟨r, Or.inl rfl, 3592, by simp [W7Off], by rw [w, inqA_val hr]⟩
      · refine Or.inr (Or.inl (node _ (fun n hn => ?_) w))
        unfold W7NOff; omega
    · exact Or.inr (Or.inl (nodeA _ (by simp [W7NOff, layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) w))
    · exact Or.inr (Or.inl (nodeA _ (by simp [W7NOff, layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) w))
    · rcases w with w | w | w | w
      · exact Or.inr (Or.inl (nodeA _ (by simp [W7NOff, layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) w))
      · exact Or.inr (Or.inr (Or.inl w))
      · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr w)))
  · rw [hF] at w
    rcases w with w | w | w
    · refine Or.inl (link _ (fun v hv => ?_) w)
      simp at hv
      exact hv.symm
    · exact Or.inl ⟨t, Or.inr rfl, 3592, by simp [W7Off], by rw [w, inqA_val ht]⟩
    · refine Or.inr (Or.inl (node _ (fun n hn => ?_) w))
      unfold ChooseSwitchOff at hn
      unfold W7NOff; omega
  · exact Or.inl ⟨t, Or.inr rfl, 512, by simp [W7Off], by rw [w, fv t ht _ (by simp)]; simp⟩
  · exact Or.inl ⟨t, Or.inr rfl, 3328, by simp [W7Off], by rw [w, stA_eq, fv t ht _ (by simp)]; simp⟩

/-- **No pinned word is a word step 7 writes in a TCB or the node block**, `CONSUMED` aside. -/
theorem pin8_not_w7 {p : MainP} {z : BS} {b : U64} (G : Geo8 p z) (hp : Pin8 p z b)
    (h3 : b ≠ bL.nodeAt z (bL.cpu z) layout.node.CONSUMED)
    (hs : (∃ u, (u = p.r ∨ u = p.t) ∧ ∃ j : Nat, W7Off j ∧ b.val = u.val + j) ∨
      ∃ o : U64, W7NOff o.val ∧ o.val < 4288 ∧ b = bL.nodeAt z (bL.cpu z) o) : False := by
  have M := G.dRsc
  have hr := M.tr
  have ht := M.tt
  have ra : p.r.val % 4096 = 0 := by simpa using hr.align
  have ta : p.t.val % 4096 = 0 := by simpa using ht.align
  have ua : ∀ u, (u = p.r ∨ u = p.t) → u.val % 4096 = 0 := fun u h => by rcases h with rfl | rfl <;> assumption
  have jlt : ∀ j, W7Off j → j < 4096 := fun j h => by unfold W7Off at h; omega
  have un : ∀ u, (u = p.r ∨ u = p.t) → ∀ o : U64, o.val < 4288 → ∀ j < 4096, u.val + j ≠ (bL.nodeAt z (bL.cpu z) o).val := by
    intro u hu o ho j hj e
    rcases hu with rfl | rfl
    · have := M.nR o ho; omega
    · have := M.nT o ho; omega
  rcases hs with ⟨u, hu, j, hj, e'⟩ | ⟨o', ho', hl, e'⟩
  all_goals rcases pin8_cases G hp with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | ⟨o, ho, e⟩ | far
  · have kl : k < 4096 := by unfold ROff8 at hk; omega
    have := tcbWord_eq ra (ua u hu) kl (jlt j hj) (e.symm.trans e')
    subst this
    unfold ROff8 W7Off at *; omega
  · have kl : k < 4096 := by unfold TOff8 at hk; omega
    have := tcbWord_eq ta (ua u hu) kl (jlt j hj) (e.symm.trans e')
    subst this
    unfold TOff8 W7Off at *; omega
  · have ol : o.val < 4288 := by
      rcases ho with rfl | rfl | rfl | rfl <;> simp [layout.node.CONSUMED, layout.node.CUR_TIME, layout.node.IDLE_SC, layout.node.IDLE_THREAD]
    exact un u hu o ol j (jlt j hj) (by rw [← e', e])
  · have := jlt j hj
    rcases hu with rfl | rfl
    · have := far.1; omega
    · have := far.2.1; omega
  · have kl : k < 4096 := by unfold ROff8 at hk; omega
    exact un p.r (Or.inl rfl) o' hl k kl (by rw [← e, e'])
  · have kl : k < 4096 := by unfold TOff8 at hk; omega
    exact un p.t (Or.inr rfl) o' hl k kl (by rw [← e, e'])
  · have ol : o.val < 4288 := by
      rcases ho with rfl | rfl | rfl | rfl <;> simp [layout.node.CONSUMED, layout.node.CUR_TIME, layout.node.IDLE_SC, layout.node.IDLE_THREAD]
    by_cases hoo : o = o'
    · rcases ho with h | h | h | h
      · exact h3 (by rw [e, h])
      all_goals
        rw [← hoo, h] at ho'
        simp [W7NOff, layout.node.CUR_TIME, layout.node.IDLE_SC, layout.node.IDLE_THREAD] at ho'
    · exact nodeAt_ne G.placed ol hl (fun h => hoo (UScalar.eq_of_val_eq h)) (e.symm.trans e')
  · exact far.2.2 o' hl e'

/-- **Step 7 keeps the pinned words but the root SC's `consumed` word** (the rewritten words keep their values). -/
theorem keep8_step7 {p : MainP} {z y : BS} (G : Geo8 p z) (hcur : bL.curW z = p.r) (haff : bL.mem z (affA p.r) = bL.cpu z)
    (hF : bL.curW (bL.wr z (Endp.regA p.r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem z (regWA p.r layout.reg.NEXT_IP)) 4#u64)) = p.r)
    (hA : bL.mem (bL.wr z (Endp.regA p.r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem z (regWA p.r layout.reg.NEXT_IP)) 4#u64)) (affA p.r) = bL.cpu z)
    (V : Step7Vals p.sc p.rsc p.hi p.ti z y) (w : WritesIn bst z y (Step7W p.r p.t p.rsc p.hi p.ti z))
    (hta : bL.mem z (raA p.rsc p.ti) = 0#u64) (hc0 : bL.mem z (bL.nodeA z layout.node.CONSUMED) = 0#u64) :
    KeepW bst z y (fun b => Pin8 p z b ∧ b.val ≠ p.rsc.val + 8) := by
  intro b ab ⟨hp, hne8⟩
  obtain ⟨vhi, vti, -, vc, -⟩ := V
  have M := G.dRsc
  have hr := M.tr
  have ht := M.tt
  have ra : p.r.val % 4096 = 0 := by simpa using hr.align
  have ta : p.t.val % 4096 = 0 := by simpa using ht.align
  have kk : bL.ksb y = bL.ksb z := w.1
  have cc : bL.cpu y = bL.cpu z := w.2.1
  by_cases h1 : b = raA p.rsc p.hi
  · rw [h1, vhi, hta]
    exact UScalar.eq_of_val_eq (by
      rw [core.num.U64.wrapping_add_val_eq]
      have : (bL.mem z (raA p.rsc p.hi)).val < UScalar.size UScalarTy.U64 := by
        have := (bL.mem z (raA p.rsc p.hi)).hSize
        omega
      simpa using Nat.mod_eq_of_lt this)
  by_cases h2 : b = raA p.rsc p.ti
  · rw [h2, vti, hta]
  by_cases h3 : b = bL.nodeAt z (bL.cpu z) layout.node.CONSUMED
  · have e : bL.nodeA y layout.node.CONSUMED = b := by
      unfold LawfulStore.nodeA
      rw [cc, nodeAt_of_ksb kk, h3]
    rw [← e, vc, e, h3]
    exact hc0.symm
  refine w.mem_eq ab (fun hW => ?_)
  have sc8 : (core.num.U64.wrapping_add p.rsc layout.sc.CONSUMED).val = p.rsc.val + 8 := by
    have e8 : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    rw [core.num.U64.wrapping_add_val_eq, e8,
      show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size_def, U64.numBits]]
    exact Nat.mod_eq_of_lt (by have := M.scFit; omega)
  rcases step7W_shape hr ht hcur haff hF hA hW with s | s | e' | e' | e'
  · exact pin8_not_w7 G hp h3 (Or.inl s)
  · exact pin8_not_w7 G hp h3 (Or.inr s)
  · exact hne8 (by rw [e', sc8])
  · exact h1 e'
  · exact h2 e'

end

end Fl4ProofsA64.P3.Wit
