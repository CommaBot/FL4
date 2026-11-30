/-
# P2 (AArch64 top, stage-2 prep): **the rule-7 read cut `rs7`, `VcOut`, and `AvoidW7`**

`AvoidW` (`P2/AvoidWA.lean`) cuts rule 8's lock words (`GRegA`) out of a path's read set and rule-7 / rule-8
words (`NcW`) out of its write set. A lift to P2-A64V's `ownV` (P2-A64E gen 3's integration note, x86_64's
`E2EVCutP.LocalPath.cutV` / `rsV`) also needs the **rule-7 lock words** cut out of the read set: every VCPU word
other than its binding word `TCB` (offset 0, the gate's), `V7A` (= `OwnMapV.InVcpu` ∧ `¬ VcpuGate`). Here:

* `V7A`, **`rs7`** (x86_64 `rsV`): the read set without rule-7 lock words; a lift uses `rs7 Vc (rsW K vcpuOf RS)`
  reads (`rs7_rsW`: no rule-7 and no rule-8 lock word) and `wsW K Vc vcpuOf WS` writes;
* **`VcOut`** [J] (the Architect's ruling of 21:47Z): no VCPU word is a kernel-state word or an ASID-pool word.
  Every region-`.none` word a local path reads is one of these: the kernel globals below 256, the IRQ state words
  (`ks + 224 + 8 irq`), the kernel root (`ks + 48`), the ASID table (`ks + 772352 ..< ks + 773376`), and the pool
  words of a nonzero table entry; all other read words lie in a region (node / tcb / slot / ntfn / obj / sc) and
  are no VCPU word by `VcNone`. Stated at a state (its `ksb` and memory), as an entry fact of each run (as
  `VcEnt`). Why it holds: P1's typed heap, a VCPU an object of it, disjoint from the kernel-state block and from
  every other object (an ASID pool). **Finding**: the form "no VCPU word is an `Ω` word" (gen-3 note) is false at
  P3's instantiation `Ω = H.omega`: `Heap.omega` holds the words of every `.other` object (`P1/QueueHeap.lean`),
  VCPUs among them; `VcOut` names the two classes of `Ω` words a path reads instead;
* **`AvoidW7`**: `AvoidW` with the read cut `rs7 ∘ rsW`, its `acc` taking `VcOut` at the entry too;
* **`set_timer_avoidW7`**, **`irq_avoidW7`**: `set_timer_avoidW` / `irq_avoidW` re-run at the cut (`st_rd_n7`,
  `irq_rd_n7`, `tmw_n7`: each read word placed in a region, or a kernel-state / ASID word by `VcOut`); the timer
  IRQ's fire case relies on **`FW7` [W]**, `irq_avoidW`'s `FW` [W] at the cut sets. The VM-fault path:
  `P2/AvoidW7AVm.lean`. (P2-A64X gen 3: `FW7` is proved for `irq_localPathG4`'s fire case, `irq_fw7` /
  `irq_avoidW7G4` in `P2/AvoidW7Fire.lean`; the stage-2 top uses that.)

(P2-A64X gen 21) For the joint cut (`P2/CutTmP.lean`): the region case splits `st_rd_reg` / `irq_rd_reg` /
`tmw_reg` / `tw_regT` / `StLay.ne_tcb` (of which `st_rd_n7` / `irq_rd_n7` / `tmw_n7` / `StLay.n7_tcb` are now
consequences), `state_off_valT`, and the accepted runs at one entry state, **`set_timer_acc7`** / **`irq_acc7`** (the
bodies of `set_timer_avoidW7.acc` / `irq_avoidW7.acc`, their statements unchanged).

Premises: `VcOut` [J] (an entry fact), with `AvoidWA`'s `VcNone` [J] / `VcEnt` (`vof` [J], `ctub` [P]); irq `FW7` [W];
the paths' own.
-/
import Fl4ProofsA64.P2.AvoidWA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## Rule 7's lock words and the read cut -/

/-- A rule-7 lock word: a word of a VCPU object other than its binding word `TCB` (offset 0), owned by
`lock v` under `ownV` (P2-A64V's `InVcpu K v b ∧ ¬ VcpuGate (b.val - v.val)`). -/
def V7A (Vc : Set U64) (b : U64) : Prop := ∃ v ∈ Vc, InW v 4096 b ∧ b.val - v.val ≠ 0

/-- **The rule-7 read cut** (x86_64 `E2EVTop.rsV`): `R` without rule-7 lock words. -/
def rs7 (Vc : Set U64) (R : U64 → Prop) (x : U64) : Prop := R x ∧ ¬ V7A Vc x

/-- A word of the cut read set `rs7 Vc (rsW K vcpuOf R)` is `R`'s, no rule-8 lock word and no rule-7 lock word. -/
theorem rs7_rsW {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {R : U64 → Prop} {x : U64} :
    rs7 Vc (rsW K vcpuOf R) x ↔ R x ∧ ¬ GRegA K vcpuOf x ∧ ¬ V7A Vc x :=
  ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **`VcOut`** [J] (module docstring; the Architect's ruling of 21:47Z): at a state with kernel-state base `ksb`
and memory `m`, no VCPU word is a word of the kernel-state block below the ASID table's end (`ks + 773376`), nor a
pool word of a nonzero ASID-table entry. -/
structure VcOut (Vc : Set U64) (ksb : U64) (m : U64 → U64) : Prop where
  /-- [J] the kernel-state block's words (globals, IRQ state, kernel root, ASID table). -/
  ks : ∀ o : U64, o.val < 773376 → ¬ InVcA Vc (core.num.U64.wrapping_add ksb o)
  /-- [J] the pool words `set_vm_root` may read. -/
  pool : ∀ hi : U64, hi.val < 128 → m (atAF ksb hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
    ¬ InVcA Vc (peAF (m (atAF ksb hi)) lo)

section path
variable {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- `VcOut` at an entry state of the path `P`. -/
def VcOutQ (Vc : Set U64) {own : (U64 → U64) → U64 → Owner U64 U64} (P : E2E.LocalPath own cls ko User)
    (s : P.S) : Prop :=
  VcOut Vc (P.L.ksb s) (P.L.mem s)

/-- **`AvoidW7`**: `AvoidW` with the rule-7 read cut. From an entry state satisfying `Pre`, `VcEnt` and `VcOut`, an
accepted run of the path is the same run on the store guarded to `rs7 Vc (rsW K vcpuOf RS)` /
`wsW K Vc vcpuOf WS` (it reads no rule-7 / rule-8 lock word and writes no rule-7 / rule-8 word), and a declined
run's `DecSet` holds no rule-7 / rule-8 word. -/
structure AvoidW7 (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (P : E2E.LocalPath (own K) cls ko User) :
    Prop where
  acc : ∀ s a r, P.Pre s → VcQ K vcpuOf P s → VcOutQ Vc P s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
    P.F P.ar (guard P.st (rs7 Vc (rsW K vcpuOf (P.RS s))) (wsW K Vc vcpuOf (P.WS s))) s a = ok r
  ds : ∀ s x, P.Pre s → VcQ K vcpuOf P s → P.DS s x → NcW K Vc vcpuOf x

end path

/-! ## Words that are no rule-7 lock word -/

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

theorem n7_of_nvc {b : U64} (h : ¬ InVcA Vc b) : ¬ V7A Vc b := fun ⟨v, hv, hb, _⟩ => h ⟨v, hv, hb⟩

theorem nvc_of_ne (hVn : VcNone K Vc) {b : U64} (h : region K b ≠ .none) : ¬ InVcA Vc b :=
  fun ⟨v, hv, hb⟩ => h (hVn v hv b hb)

/-- A word of a region other than `.none` is no rule-7 lock word (`VcNone`). -/
theorem n7_of_ne (hVn : VcNone K Vc) {b : U64} (h : region K b ≠ .none) : ¬ V7A Vc b :=
  n7_of_nvc (nvc_of_ne hVn h)

theorem n7_of_ncW {b : U64} (h : NcW K Vc vcpuOf b) : ¬ V7A Vc b := n7_of_nvc h.2

theorem atAF_off {hi : U64} (h : hi.val < 128) :
    (core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val < 773376 := by
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-- A kernel-state word is no rule-7 lock word. -/
theorem VcOut.n7 {ksb : U64} {m : U64 → U64} (h : VcOut Vc ksb m) {o : U64} (ho : o.val < 773376) :
    ¬ V7A Vc (core.num.U64.wrapping_add ksb o) :=
  n7_of_nvc (h.ks o ho)

/-- An ASID-table word is no rule-7 lock word. -/
theorem VcOut.n7at {ksb : U64} {m : U64 → U64} (h : VcOut Vc ksb m) {hi : U64} (hhi : hi.val < 128) :
    ¬ V7A Vc (atAF ksb hi) :=
  h.n7 (atAF_off hhi)

/-- An ASID-pool word is no rule-7 lock word. -/
theorem VcOut.n7pool {ksb : U64} {m : U64 → U64} (h : VcOut Vc ksb m) {hi : U64} (hhi : hi.val < 128)
    (hne : m (atAF ksb hi) ≠ 0#u64) {lo : U64} (hlo : lo.val < 512) :
    ¬ V7A Vc (peAF (m (atAF ksb hi)) lo) :=
  n7_of_nvc (h.pool hi hhi hne lo hlo)

/-- The IRQ state word's offset (P2-A64X gen 21: `state_off_lt`'s computation). -/
theorem state_off_valT {irq i : U64} (hb : irq.val < 5376) (h : interrupt.state_off irq = ok i) :
    i.val = 224 + 8 * irq.val := by
  obtain ⟨i', hi', hiv⟩ : ∃ i, interrupt.state_off irq = ok i ∧ i.val = 224 + 8 * irq.val := by
    unfold interrupt.state_off
    simp only [lift, bind_ok]
    rw [eq_of_spec_fd layout.ks.IRQ_STATE.spec]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
      UScalar.size]
    try omega
  obtain rfl := ok_inj_ff (h.symm.trans hi')
  omega

/-- The IRQ state word of an interrupt below `irqn::MAX + 1` is a kernel-state word below `ks + 773376`. -/
theorem state_off_lt {irq i : U64} (hb : irq.val < 5376) (h : interrupt.state_off irq = ok i) :
    i.val < 773376 := by
  have := state_off_valT hb h
  omega

end words

/-! ## The paths' words, rule 7 -/

section lay
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {s : S}

/-- A TCB word at offset 256 and above lies in a region (P2-A64X gen 21). -/
theorem _root_.Fl4ProofsA64.P2.StLay.ne_tcb (hL : StLay K st T Scs Z s) {y k : U64} (hy : y ∈ T)
    (h1 : 256 ≤ k.val) (h2 : k.val < 4096) : region K (core.num.U64.wrapping_add y k) ≠ .none :=
  show region K (fld y k) ≠ .none by rw [hL.tcb y hy k h1 h2]; intro e; cases e

theorem _root_.Fl4ProofsA64.P2.StLay.n7_tcb (hVn : VcNone K Vc) (hL : StLay K st T Scs Z s) {y k : U64} (hy : y ∈ T)
    (h1 : 256 ≤ k.val) (h2 : k.val < 4096) : ¬ V7A Vc (core.num.U64.wrapping_add y k) :=
  n7_of_ne hVn (hL.ne_tcb hy h1 h2)

/-- A tree word (`TW` of `StKeys`) lies in a region (P2-A64X gen 21). -/
theorem tw_regT (hL : StLay K st T Scs Z s) {target w : U64} (h : TW st s (L.cpu s) (StKeys st T s target) w) :
    region K w ≠ .none := by
  rcases h with ⟨z, hz, k, h1, h2, -, rfl⟩ | ⟨o, ho, -, rfl⟩
  · exact hL.ne_tcb hz.1 (by omega) (by omega)
  · rw [hL.nd o ho]; intro e; cases e

end lay

/-! ## `TCB_SetTimer` at the rule-7 read cut -/

section st
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {target : U64} {m : U64 → U64} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) (n : I64)

/-- **Every `StRd` word lies in a region or is a kernel-state global at the entry's base** (P2-A64X gen 21: the
case split of `st_rd_n7`, for the joint cut, `P2/CutTmP.lean`). -/
theorem st_rd_reg {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s) {w : U64}
    (htg : target ∈ T) (hcs : L.cscW s ∈ Scs) (h : StRd st T Z s target w) :
    region K w ≠ .none ∨ ∃ o : U64, o.val < 223488 ∧ w = core.num.U64.wrapping_add (L.ksb s) o := by
  have h0 := hI.1.choose_spec.choose_spec
  rcases h with h | ⟨k, h1, h2, -, -, rfl⟩ | (rfl | rfl) | rfl | rfl | h | ⟨hne, rfl | h⟩
  · exact Or.inl (tw_regT hL h)
  · exact Or.inl (hL.ne_tcb h0.curT h1 h2)
  · exact Or.inl (hL.ne_tcb htg (by simp) (by simp))
  · exact Or.inl (hL.ne_tcb htg (by simp) (by simp))
  · exact Or.inr ⟨_, by simp, rfl⟩
  · exact Or.inr ⟨_, by simp, rfl⟩
  · exact Or.inl (by rw [hL.sc _ hcs _ h]; intro e; cases e)
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts hI hne
    exact Or.inl (hL.ne_tcb r1 (by simp) (by simp))
  · obtain ⟨-, -, -, r4, -⟩ := rel_facts hI hne
    exact Or.inl (by rw [hL.sc _ r4 _ h]; intro e; cases e)

/-- **No word of `StRd` is a rule-7 lock word** (`st_rd_reg`; the domain words by `VcOut`; P2-A64X
gen 15: `hcs` in place of `StOk`). -/
theorem st_rd_n7 (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hO : VcOut Vc (L.ksb s) (L.mem s)) {w : U64} (htg : target ∈ T)
    (hcs : L.cscW s ∈ Scs) (h : StRd st T Z s target w) : ¬ V7A Vc w := by
  rcases st_rd_reg hI hL htg hcs h with hr | ⟨o, ho, rfl⟩
  · exact n7_of_ne hVn hr
  · exact hO.n7 (by omega)

/-- **An accepted `TCB_SetTimer` run at the rule-7 read cut**, at one entry state (P2-A64X gen 21: the body of
`set_timer_avoidW7.acc`, stated pointwise so that it can be taken at another layout, `P2/CutTmP.lean`). -/
theorem set_timer_acc7 (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) {s s' : S} {a a' : A}
    (hE' : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) (hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hO' : VcOut Vc (L.ksb s) (L.mem s))
    (h : localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a')) :
    localtimer.handle_set_timer_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a n target =
        ok (true, s', a') := by
  have hc := hQ'.ctub
  have hI := hE'.ent.inv
  have hL := hE'.ent.lay
  have htg := hE'.ent.tg
  have hAff := hE'.ent.aff
  exact set_timer_acc ar hA hI htg
    (fun ho _ ha hw => ⟨⟨⟨st_rd_own hI hL hAff htg ho hw, ha, st_rd_nu hI hL htg ho hw⟩,
      st_rd_ngR hVn hI hL htg ho.csc hc hw⟩, st_rd_n7 hVn hI hL hO' htg ho.csc hw⟩)
    (fun ho _ ha hw => ⟨⟨st_wr_own hI hL ho hw, ha⟩, st_wr_ncW hVn hI hL ho hc hw⟩)
    (fun ho => ⟨⟨⟨st_rd_own hI hL hAff htg ho (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hL.domA, hL.domU⟩,
      ngR_none hL.dom⟩, hO'.n7 (by simp [layout.ks.CUR_DOMAIN])⟩)
    (fun ho => ⟨⟨⟨st_rd_own hI hL hAff htg ho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hL.dtmA,
      hL.dtmU⟩, ngR_none hL.dtm⟩, hO'.n7 (by simp [layout.ks.DOMAIN_TIME])⟩) h

/-- **`AvoidW7` for `TCB_SetTimer`**: `set_timer_avoidW` at the rule-7 read cut. Premises: `VcNone` [J] and the
path's own; at each entry `VcEnt` (`ctub` [P]) and `VcOut` [J]. -/
theorem set_timer_avoidW7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hNU : ∀ s, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ K.user)
    (hVn : VcNone K Vc) :
    AvoidW7 K Vc vcpuOf (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
      ar n hA hK hUO hm hEU hlk hNU) where
  acc := by
    intro s a r hE hQ hO h hr
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a') at h
    change localtimer.handle_set_timer_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a n target =
        ok (true, s', a')
    exact set_timer_acc7 ar n hA hVn (hE : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) hQ hO h
  ds := (set_timer_avoidW (Vc := Vc) (vcpuOf := vcpuOf) ar n hA hK hUO hm hEU hlk hNU hVn).ds

end st

/-! ## The timer interrupt at the rule-7 read cut -/

section irq
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {irq : U64} {m : U64 → U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **Every word of `TmWords` lies in a region** (P2-A64X gen 21: `tmw_n7`'s case split). -/
theorem tmw_reg {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s)
    (hY : IrqLay K st Nt irq s) {w : U64} (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hw : TmWords st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) w) : region K w ≠ .none := by
  have h0 := hI.1.choose_spec.choose_spec
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
  rcases hw with ⟨k, hk, rfl⟩ | ⟨-, ⟨k, hk, rfl⟩ | ⟨hb, rfl | rfl⟩⟩
  · exact hL.ne_tcb q1 (by omega) (by omega)
  · exact hL.ne_tcb q1 (by omega) (by omega)
  all_goals
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
  · rw [hY.ntw _ hNt layout.ntfn.TAIL_STATE (by simp [layout.ntfn.TAIL_STATE])]; intro e; cases e
  · rw [hY.ntw _ hNt layout.ntfn.BOUND_TCB (by simp [layout.ntfn.BOUND_TCB])]; intro e; cases e

/-- **No word of `TmWords` is a rule-7 lock word** (`tmw_reg`). -/
theorem tmw_n7 (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s)
    (hY : IrqLay K st Nt irq s) {w : U64} (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hw : TmWords st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) w) : ¬ V7A Vc w :=
  n7_of_ne hVn (tmw_reg hI hL hY hne hw)

/-- **Every word of `IrqRd` lies in a region** (P2-A64X gen 21: `irq_rd_n7`'s case split). -/
theorem irq_rd_reg {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) {w : U64} (h : IrqRd st Z s w) : region K w ≠ .none := by
  have h0 := hI.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, -, -, -, rfl⟩ | h | ⟨hne, rfl | h⟩ | ⟨hne, hw⟩ |
      ⟨k, hk, hk32, -, rfl⟩
  · rw [hL.nd o ho]; intro e; cases e
  · exact hL.ne_tcb hcT h1 h2
  · rw [hL.sc _ hcs _ h]; intro e; cases e
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts hI hne
    exact hL.ne_tcb r1 (by simp) (by simp)
  · obtain ⟨-, -, -, r4, -⟩ := rel_facts hI hne
    rw [hL.sc _ r4 _ h]; intro e; cases e
  · exact tmw_reg hI hL hY hne hw
  · obtain ⟨p, hr, -, -⟩ := hY.cs k hk hk32
    rw [hr]; intro e; cases e

/-- **No word of `IrqRd` is a rule-7 lock word** (`irq_rd_reg`). -/
theorem irq_rd_n7 (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) {w : U64} (h : IrqRd st Z s w) : ¬ V7A Vc w :=
  n7_of_ne hVn (irq_rd_reg hI hL hY h)

/-- **An accepted timer-interrupt run at the rule-7 read cut**, at one entry state, its fire case given (P2-A64X
gen 21: the body of `irq_avoidW7.acc`, stated pointwise so that it can be taken at another layout,
`P2/CutTmP.lean`). -/
theorem irq_acc7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) {s s' : S} {a a' : A}
    (hE' : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s) (hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hO' : VcOut Vc (L.ksb s) (L.mem s))
    (hF : IrqFire st ar s a → localtimer.handle_timer_irq_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
        ok (true, s', a'))
    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a')) :
    localtimer.handle_timer_irq_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
        ok (true, s', a') := by
  have hc := hQ'.ctub
  have hI := hE'.ent.inv
  have hL := hE'.ent.lay
  have hY := hE'.ent.ly
  have hAff := hE'.ent.aff
  have hb := irq_lt_of_acc ar h
  have h0 := hI.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have aS : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; exact field_aligned (h0.tcbs _ hcT) (by simp) (by simp)
  have wS : IrqWr st Z s (stA (L.curW s)) := Or.inr (Or.inl ⟨3328#u64, by simp, by simp, by simp, stA_eq _⟩)
  have hv := irq_hv_rd (lk := lk) hI hL hY
  have e8 : core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64 = core.num.U64.wrapping_add (L.curW s) 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd (h0.tcbs _ hcT) (by simp) (by simp) (by simp)
  have hvn : ∀ k : U64, 192 ≤ k.val → k.val < 208 →
      ¬ GRegA K vcpuOf (core.num.U64.wrapping_add (L.curW s) k) ∧
        ¬ V7A Vc (core.num.U64.wrapping_add (L.curW s) k) :=
    fun k h1 h2 => by
      obtain ⟨p, hr, -, -⟩ := hY.hv k h1 h2
      exact ⟨ngR_of_ne (fun t => by rw [hr]; intro e; cases e), n7_of_ne hVn (by rw [hr]; intro e; cases e)⟩
  exact irq_accG (gS := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
    (R := rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (W := wsW K Vc vcpuOf (MaxW K st lk s))
    ar hA hI
    (fun hok w ha hw => ⟨⟨⟨irq_rd_own hK hI hL hY hAff hok hw, ha, irq_rd_nu hI hL hY hw⟩,
      irq_rd_ngR hVn hI hL hY hc hw⟩, irq_rd_n7 hVn hI hL hY hw⟩)
    (fun hok w ha hw _ => ⟨⟨irq_wr_own hI hL hok hw, ha⟩, irq_wr_ncW hVn hI hL hc hw⟩)
    (fun _ i hi => ⟨⟨⟨rperm_none (hY.iq hb i hi).2 _, (hY.iq hb i hi).1, hY.iqU hb i hi⟩,
      ngR_none (hY.iq hb i hi).2⟩, hO'.n7 (state_off_lt hb hi)⟩)
    (fun _ => ⟨⟨⟨rperm_none hL.dom _, hL.domA, hL.domU⟩, ngR_none hL.dom⟩,
      hO'.n7 (by simp [layout.ks.CUR_DOMAIN])⟩)
    (fun _ => ⟨⟨⟨rperm_none hL.dtm _, hL.dtmA, hL.dtmU⟩, ngR_none hL.dtm⟩,
      hO'.n7 (by simp [layout.ks.DOMAIN_TIME])⟩)
    (fun hok X _ _ => PathObl.GWr.write
      (g := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
      ⟨⟨irq_wr_own hI hL hok wS, aS⟩, irq_wr_ncW hVn hI hL hc wS⟩ X _)
    (fun _ => ⟨⟨⟨rperm_none hY.kr.2 _, hY.kr.1, hY.krU⟩, ngR_none hY.kr.2⟩,
      hO'.n7 (o := layout.ks.KERNEL_ROOT) (by simp)⟩)
    (fun _ hi hhi => ⟨⟨⟨⟨rperm_none (hY.tab hi hhi).1.2 _, (hY.tab hi hhi).1.1, (hY.tabU hi hhi).1⟩,
        ngR_none (hY.tab hi hhi).1.2⟩, hO'.n7at hhi⟩,
      fun lo hlo hne => ⟨⟨⟨rperm_none ((hY.tab hi hhi).2 lo hlo hne).2 _, ((hY.tab hi hhi).2 lo hlo hne).1,
        (hY.tabU hi hhi).2 lo hlo hne⟩, ngR_none ((hY.tab hi hhi).2 lo hlo hne).2⟩, hO'.n7pool hhi hne hlo⟩⟩)
    hE'.ent.asid
    (fun _ => ⟨⟨⟨hv.1, by rw [hvA_eq]; exact (hvn 192#u64 (by simp) (by simp)).1⟩,
        by rw [hvA_eq]; exact (hvn 192#u64 (by simp) (by simp)).2⟩,
      ⟨⟨hv.2, by rw [e8]; exact (hvn 200#u64 (by simp) (by simp)).1⟩,
        by rw [e8]; exact (hvn 200#u64 (by simp) (by simp)).2⟩⟩)
    hY.rv hF h

/-- **`AvoidW7` for the timer interrupt**: `irq_avoidW` at the rule-7 read cut (quiet and round-robin cases
proved; the fire case is `FW7`). Premises: `VcNone` [J], **`FW7` [W]** (`irq_avoidW`'s `FW` [W] at the cut sets
`rs7 ∘ rsW` / `wsW`, with `VcOut` at the entry), and the path's own; at each entry `VcEnt` (`ctub` [P]) and
`VcOut` [J]. -/
theorem irq_avoidW7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hF : ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a →
      localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local (guard st (MaxR K st lk s) (MaxW K st lk s)) ar s a irq pl = ok (true, s1, a1))
    (hFm : ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a →
      localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local (PathObl.mguard st
        (fun x y => PathObl.StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) (L.cpu s) (lk s) (L.mem x)
          (L.mem y))) ar s a irq pl = ok (true, s1, a1))
    (hVn : VcNone K Vc)
    (FW7 : ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → VcEnt K vcpuOf (L.mem s) (L.curW s) →
      VcOut Vc (L.ksb s) (L.mem s) → IrqFire st ar s a →
      localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local
        (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
          ok (true, s1, a1)) :
    AvoidW7 K Vc vcpuOf (irq_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
      ar hA hK hUO hm hEU hlk hF hFm) where
  acc := by
    intro s a r hE hQ hO h hr
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a') at h
    change localtimer.handle_timer_irq_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
        ok (true, s', a')
    exact irq_acc7 ar hA hK hVn (hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s) hQ hO
      (fun hf => FW7 s a s' a' hE hQ hO hf h) h
  ds := fun s x hE hQ hx => by
    have hE' : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s := hE
    obtain ⟨c, hr⟩ := (hE'.ent.dec hx).2.2
    exact ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)

end irq

end
end Fl4ProofsA64.P2.AvoidWA
