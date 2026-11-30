/-
# P2 (AArch64 integration, P2-A64X gen 15): **`AvDecA` for `TCB_SetTimer` and the timer interrupt**

`AvDecA` (`P2/AvDecA.lean`) of the two timer paths, from #133's narrowed decline walks (x86_64 line x86-decg's
recipe, `handoff/x86decg.md`), so the stage-2 records lose their `dec` hypotheses:

* `region_tcb_inW`: a word of region `.tcb t` lies in the heap TCB `t`'s 4 KiB; **`tcb_ngR_unbound`**: no word of an
  unbound thread's TCB is a rule-8 lock word, when the layout's TCBs are P1's (`hTT`, aligned TCBs: the region's TCB
  is the thread itself); `tcb_n7`: no word of a heap TCB is a rule-7 lock word (its region is not `.none`);
* `st_rd_nvd`: no `StRd` word is a cut word (`st_rd_ngR`, `st_rd_n7`);
* **`set_timer_avDecA`**: a declining entry's alternative declines too, its run the same on the store guarded to the
  words outside `VDataA`: the "target far / disarmed / armed here" declines by `set_timer_dec_guardS` (the generated
  AArch64 `P2/StDecG.lean`, `MaxR ∩ StRd`) carried to the alternative (`interp_agree`); the "armed in another core's
  tree" decline by `set_timer_farS` at the alternative (`set_timer_alt`'s argument), its node words by region, the
  TCB words at offsets 3328 and above outside rule 8's offsets, the caller's by `ctub` (`tcb_ngR_unbound`);
* `irq_drd_nvd`: no `IrqDRd` word is a cut word (`irq_rd_ngR` / `irq_rd_n7`, the declined `fire_ok`'s `FireDRd`
  words by region, the globals by `VcOut`), for an IRQ number at most `irqn::MAX`;
* **`irq_avDecA`**: the declines by `irq_dec_guardS` (`MaxR ∩ IrqDRd`) carried to the alternative; an IRQ number
  above `irqn::MAX` declines at once, reading no memory word.

(P2-A64X gen 21) The declines stated once over a read cut `Rc` (`RdCutA` and the globals at the entry's base):
**`set_timer_decR`**, **`irq_decR`** (with `st_rd_R`, `irq_drd_R`, `irq_drd_reg`, `scCore_in`, `tcb_reg_ne`);
`set_timer_avDecA` / `irq_avDecA` are their instances at the words outside `VDataA` (statements unchanged).

Premises: `VcNone` [J]; for `TCB_SetTimer` `hTT` [J] (the layout's TCBs are P1's, `VcPremA.tt`); the paths' own; at
each entry `VcEnt` (`ctub` [P]) and `VcOut` [J], as `AvDecA` states. No [W].
-/
import Fl4ProofsA64.P2.AvDecA
import Fl4ProofsA64.P2.StDecG
import Fl4ProofsA64.P2.StOnce
import Fl4ProofsA64.P2.TmFireLP4
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## TCB words -/

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- A word of region `.tcb t` lies in the heap TCB `t`'s 4 KiB. -/
theorem region_tcb_inW {b t : U64} (h : region K b = .tcb t) : K.heap t = some .tcb ∧ InW t (2 ^ 12) b := by
  unfold region at h
  by_cases h1 : ∃ c, InNode K c b
  · rw [dif_pos h1] at h; cases h
  rw [dif_neg h1] at h
  by_cases h2 : ∃ p ∈ K.slots, InW p 32 b
  · rw [dif_pos h2] at h; cases h
  rw [dif_neg h2] at h
  by_cases h3 : ∃ t, K.heap t = some .tcb ∧ InW t (2 ^ 12) b
  · rw [dif_pos h3] at h
    obtain rfl := Region.tcb.inj h
    exact Classical.choose_spec h3
  rw [dif_neg h3] at h
  split_ifs at h <;> cases h

/-- **No word of an unbound thread's TCB is a rule-8 lock word** (module docstring). -/
theorem tcb_ngR_unbound {T : Set U64} (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) (hT : TcbPlaced T) {x k : U64}
    (hx : TcbAddr x) (hk : k.val < 4096) (hc : vcpuOf x = 0#u64) :
    ¬ GRegA K vcpuOf (core.num.U64.wrapping_add x k) := by
  rintro ⟨t, hr, hv, -⟩
  obtain ⟨ht, h1, h2⟩ := region_tcb_inW hr
  have htA := hT t (hTT t ht)
  have e := field_val hx hk
  have a1 := htA.align
  have a2 := hx.align
  have p12 : (2 : Nat) ^ 12 = 4096 := by norm_num
  rw [e] at h1 h2
  rw [p12] at a1 a2 h2
  have et : t = x := UScalar.eq_of_val_eq (by omega)
  subst et
  exact hv hc

/-- A word of a heap TCB lies in a region (P2-A64X gen 21: `tcb_n7`'s argument). -/
theorem tcb_reg_ne {x k : U64} (ht : K.heap x = some .tcb) (hx : TcbAddr x) (hk : k.val < 4096) :
    region K (core.num.U64.wrapping_add x k) ≠ .none := by
  intro e
  have hin : InW x (2 ^ 12) (core.num.U64.wrapping_add x k) := by
    have p12 : (2 : Nat) ^ 12 = 4096 := by norm_num
    unfold InW; rw [field_val hx hk, p12]; omega
  unfold region at e
  by_cases h1 : ∃ c, InNode K c (core.num.U64.wrapping_add x k)
  · rw [dif_pos h1] at e; cases e
  rw [dif_neg h1] at e
  by_cases h2 : ∃ p ∈ K.slots, InW p 32 (core.num.U64.wrapping_add x k)
  · rw [dif_pos h2] at e; cases e
  rw [dif_neg h2, dif_pos ⟨x, ht, hin⟩] at e
  cases e

/-- No word of a heap TCB is a rule-7 lock word (its region is not `.none`, `VcNone`). -/
theorem tcb_n7 (hVn : VcNone K Vc) {x k : U64} (ht : K.heap x = some .tcb) (hx : TcbAddr x) (hk : k.val < 4096) :
    ¬ V7A Vc (core.num.U64.wrapping_add x k) :=
  n7_of_ne hVn (tcb_reg_ne ht hx hk)

end words

/-! ## `TCB_SetTimer` -/

section st
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {target : U64} {m : U64 → U64} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) (n : I64)

/-- No `StRd` word is a cut word (the caller unbound). -/
theorem st_rd_nvd (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hO : VcOut Vc (L.ksb s) (L.mem s)) (htg : target ∈ T)
    (hc : vcpuOf (L.curW s) = 0#u64) {w : U64} (h : StRd st T Z s target w) : ¬ VDataA K Vc vcpuOf w :=
  nvd_of (st_rd_ngR hVn hI hL htg hI.2.2.1.2.2.cur hc h) (st_rd_n7 hVn hI hL hO htg hI.2.2.1.2.2.cur h)

/-- **`StRd` words in a read cut** `Rc` (P2-A64X gen 21): `Rc` holds of the words outside `VDataA` that lie in a region
(`RdCutA.reg`) and of the kernel-state globals at the entry's base outside `VDataA` (`hRk`). -/
theorem st_rd_R {Rc : U64 → Prop} (hR : RdCutA K Vc vcpuOf Rc) {s : S}
    (hRk : ∀ o : U64, o.val < 223488 → ¬ VDataA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) →
      Rc (core.num.U64.wrapping_add (L.ksb s) o))
    (hVn : VcNone K Vc) (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hO : VcOut Vc (L.ksb s) (L.mem s)) (htg : target ∈ T)
    (hc : vcpuOf (L.curW s) = 0#u64) {w : U64} (h : StRd st T Z s target w) : Rc w := by
  have hn := st_rd_nvd hVn hI hL hO htg hc h
  rcases st_rd_reg hI hL htg hI.2.2.1.2.2.cur h with hr | ⟨o, ho, rfl⟩
  · exact hR.reg _ hn hr
  · exact hRk o ho hn

set_option maxHeartbeats 4000000 in
/-- **A declining `TCB_SetTimer` entry's alternative, on the store guarded to a read cut** `Rc` (P2-A64X gen 21:
`set_timer_avDecA`'s argument at one entry, over `RdCutA` and the globals at the entry's base, `hRk`). -/
theorem set_timer_decR {Rc : U64 → Prop} (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K)
    (hm : E2E.MasksWr st) (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T)
    (hR : RdCutA K Vc vcpuOf Rc) {s s' : S} {a : A} {r r' : Bool × S × A}
    (hE' : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) (hc : vcpuOf (L.curW s) = 0#u64)
    (hO' : VcOut Vc (L.ksb s) (L.mem s))
    (hRk : ∀ o : U64, o.val < 223488 → ¬ VDataA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) →
      Rc (core.num.U64.wrapping_add (L.ksb s) o))
    (hAl : PathObl.Alt st (MaxR K st lk s) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) s s')
    (h : localtimer.handle_set_timer_local st ar s a n target = ok r) (hr : r.1 ≠ true)
    (h' : localtimer.handle_set_timer_local st ar s' a n target = ok r') :
    localtimer.handle_set_timer_local (guard st Rc (fun _ => True)) ar s' a n target = ok r' := by
  have hp := st_isProg S n target
  have hz := st_noZero n target
  have eP : ∀ (mm : machine.Store S) (x : S), localtimer.handle_set_timer_local mm ar x a n target =
      interp mm ar (R.localtimer.handle_set_timer_local n target) x a :=
    fun mm x => congrFun (congrFun (hp A ar mm) x) a
  have hE := hE'.ent
  have hI := hE.inv
  have hL := hE.lay
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  obtain ⟨b, s1, a1⟩ := r
  cases b
  swap
  · exact absurd rfl hr
  by_cases hfar : L.mem s (affA target) ≠ L.cpu s ∨ L.mem s (tdA target) = 0#u64 ∨
      (L.mem s (thA target)).val >>> 8 = (L.cpu s).val
  · have g := set_timer_dec_guardS ar hA (lk := lk) hI hE.tg hL hE.pre hE.aff hfar h
    replace g := (eP _ s).symm.trans g
    obtain ⟨s1', g'⟩ := interp_agree hm (fun w hw => hw.1.2.1) (fun w hw => (hE.dec hw).1) _ hz s s' a false
      s1 a1 hAl.ksb hAl.cpu hAl.masks (fun w hw => hAl.read w hw.1) g
    have hst := (interp_guard _ s' a _ g').1
    have e : r' = (false, s1', a1) := Result.ok_injective (((eP st s').symm.trans h').symm.trans hst)
    subst e
    refine (eP _ s').trans ?_
    exact interp_mono (fun w hw => st_rd_R hR hRk hVn hI hL hO' hE.tg hc hw.2) (fun _ _ => trivial) _ hz s' a _ g'
  -- armed in another core's tree: `set_timer_alt`'s argument, `set_timer_farS` at the cut
  rw [not_or, not_or, not_not] at hfar
  obtain ⟨hat, hd, hh⟩ := hfar
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ h0.cur
  obtain ⟨W0, ct⟩ := (TInv.rb (BXI.blk hI)).tree _ h0.cur
  have eN : ∀ o, L.nodeAt s' (L.cpu s) o = L.nodeAt s (L.cpu s) o := fun o => nodeAt_of_ksb hAl.ksb _ o
  have keyR : ∀ y ∈ W0.keys, ∀ k : U64, 3528 ≤ k.val → k.val < 3576 → k.val % 8 = 0 →
      L.mem s' (core.num.U64.wrapping_add y k) = L.mem s (core.num.U64.wrapping_add y k) := by
    intro y hy k h1 h2 h3
    refine hAl.read _ ⟨Or.inl (held_core ?_), field_aligned (hT y (ct.inT y hy)) (by omega) h3,
      hL.nu_tcb (ct.inT y hy) (by omega) (by omega)⟩
    have e := hL.own_tcb hT (L.mem s) (ct.inT y hy) (k := k) (by omega) (by omega)
    unfold fld at e
    rw [e, tcbOwner, if_neg (show ¬ GateField k.val by unfold GateField; omega),
      if_pos (show TimerField k.val by unfold TimerField; omega), tOwner,
      if_pos (show (L.mem s (fld y oTIMER_DEADLINE)).val ≠ 0 from
        fun h => ct.armed y hy (UScalar.eq_of_val_eq h))]
    have e2 := ct.core y hy
    rw [Nat.shiftRight_eq_div_pow] at e2
    exact congrArg Owner.core (MoveTimer.treeCore_of (c := L.cpu s) e2)
  have ct' : CoreTree st T s' (L.cpu s) W0 := CoreTree.agree ct eN
    (hAl.read _ (nodeR hE (by simp [layout.node.TIMER_ROOT]) (by simp [layout.node.TIMER_ROOT])))
    (hAl.read _ (nodeR hE (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])))
    (fun y hy => ⟨keyR y hy _ (by simp) (by simp) (by simp), keyR y hy _ (by simp) (by simp) (by simp),
      keyR y hy _ (by simp) (by simp) (by simp), keyR y hy _ (by simp) (by simp) (by simp),
      keyR y hy _ (by simp) (by simp) (by simp)⟩)
  have hd' : L.mem s' (tdA target) ≠ 0#u64 := by
    by_cases hin : MaxR K st lk s (tdA target)
    · rw [hAl.read _ hin]; exact hd
    · have e := hAl.clsEq _ hin (set_timer_user hK hUO hE) (Or.inr (set_timer_ko hK hUO hE' hat))
      exact fun h => hd ((set_timer_cls hE _ _ e).1 h)
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW
    rw [hAl.cpu, eN]
    exact hAl.read _ (nodeR hE (by rw [curth_val]; omega) (by rw [curth_val]))
  have hk : target ∉ W0.keys := fun h => hh (ct.core target h)
  rw [← hAl.cpu] at ct'
  obtain ⟨-, g⟩ := set_timer_farS (R := Rc) ar hT
    (by rw [hAl.cpu]; exact hN.ksb hAl.ksb) (by rw [hcur]; exact h0.curT) hE.tg ct' hk hd'
    (fun o h1 _ => by
      rw [hAl.cpu, eN]
      have nc := hL.ncW_node (vcpuOf := vcpuOf) hVn h1
      exact hR.reg _ (nvd_of (ngR_of_ncW nc) (n7_of_ncW nc)) (by rw [hL.nd o h1]; intro e; cases e))
    (fun {x k} hx h1 _ h3 => by
      have ht : K.heap x = some .tcb := hK.tcbOf x _ (hL.tcb x hx 3328#u64 (by simp) (by simp))
      refine hR.reg _ (nvd_of ?_ (tcb_n7 hVn ht (hT x hx) h1)) (tcb_reg_ne ht (hT x hx) h1)
      rcases h3 with h3 | rfl
      · exact hL.ngR_tcb hT hx (by omega) h1 (Or.inr (by unfold RegOffA FpOffA; omega))
      · rw [hcur]
        exact tcb_ngR_unbound hTT hT (hT _ h0.curT) h1 hc) h'
  refine (eP _ s').trans ?_
  exact interp_mono (fun _ h => h) (fun _ h => h.elim) _ hz s' a r' ((eP _ s').symm.trans g)


set_option maxHeartbeats 4000000 in
/-- **`AvDecA` for `TCB_SetTimer`** (module docstring; `set_timer_decR` at the words outside `VDataA`). Premises:
`VcNone` [J], `hTT` [J] and the path's own. -/
theorem set_timer_avDecA (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hNU : ∀ s, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ K.user)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) :
    AvDecA K Vc vcpuOf (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
      ar n hA hK hUO hm hEU hlk hNU) := by
  intro s a r hE0 hQ hO h hr s' r' hAlt h'
  change localtimer.handle_set_timer_local st ar s a n target = ok r at h
  change localtimer.handle_set_timer_local st ar s' a n target = ok r' at h'
  change localtimer.handle_set_timer_local (guard st (fun b => ¬ VDataA K Vc vcpuOf b) (fun _ => True)) ar s' a
    n target = ok r'
  exact set_timer_decR ar n hA hK hUO hm hVn hTT rdCutA_nv (hE0 : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s)
    (show VcEnt K vcpuOf (L.mem s) (L.curW s) from hQ).ctub hO (fun _ _ h => h) hAlt h hr h'

end st

/-! ## The timer interrupt -/

section irq
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {irq : U64} {m : U64 → U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- A P1 SC's `CORE` word lies in the SC (P2-A64X gen 21: `irq_drd_nvd`'s argument). -/
theorem scCore_in {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) {q : U64} (hq : q ∈ Scs) :
    InSC q (Z q) (scCoreA q) := by
  obtain ⟨hPl, hz⟩ := hI.2.2.1.1.sc _ hq
  obtain ⟨-, h128, -⟩ := sc_lo hPl hz
  have hv := sc_word_val hPl hz (o := layout.sc.CORE) (by simp [layout.sc.CORE])
  have hcv : layout.sc.CORE.val = 16 := by simp [layout.sc.CORE]
  exact ⟨by unfold scCoreA; rw [hv]; omega, by unfold scCoreA; rw [hv, hcv]; omega⟩

/-- **Every `IrqDRd` word lies in a region or is a kernel-state global at the entry's base**, for an IRQ number at
most `irqn::MAX` (P2-A64X gen 21: `irq_drd_nvd`'s case split). -/
theorem irq_drd_reg {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) (hb : irq.val < 5376) {w : U64}
    (h : IrqDRd st T Nt Scs Z irq s w) :
    region K w ≠ .none ∨ ∃ o : U64, o.val < 223488 ∧ w = core.num.U64.wrapping_add (L.ksb s) o := by
  unfold IrqDRd FireDRd at h
  rcases h with h | (⟨o, ho, -, rfl⟩ | rfl | ⟨x, hx, k, h1, h2, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨n, hn, k, hk, rfl⟩) | rfl |
      ⟨i, hi, rfl⟩
  · exact Or.inl (irq_rd_reg hI hL hY h)
  · exact Or.inl (by rw [hL.nd o ho]; intro e; cases e)
  · exact Or.inr ⟨_, by simp, rfl⟩
  · exact Or.inl (hL.ne_tcb hx (by omega) h2)
  · exact Or.inl (by rw [hL.sc q hq _ (scCore_in hI hq)]; intro e; cases e)
  · exact Or.inl (by rw [hY.ntw n hn k hk]; intro e; cases e)
  · exact Or.inr ⟨_, by simp, rfl⟩
  · exact Or.inr ⟨i, by have := state_off_valT hb hi; omega, rfl⟩

/-- No `IrqDRd` word is a cut word, for an IRQ number at most `irqn::MAX` (the caller unbound). -/
theorem irq_drd_nvd (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hc : vcpuOf (L.curW s) = 0#u64) (hb : irq.val < 5376) {w : U64} (h : IrqDRd st T Nt Scs Z irq s w) :
    ¬ VDataA K Vc vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  unfold IrqDRd FireDRd at h
  rcases h with h | (⟨o, ho, -, rfl⟩ | rfl | ⟨x, hx, k, h1, h2, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨n, hn, k, hk, rfl⟩) | rfl |
      ⟨i, hi, rfl⟩
  · exact nvd_of (irq_rd_ngR hVn hI hL hY hc h) (irq_rd_n7 hVn hI hL hY h)
  · have nc := hL.ncW_node (vcpuOf := vcpuOf) hVn ho
    exact nvd_of (ngR_of_ncW nc) (n7_of_ncW nc)
  · exact nvd_of (ngR_none hL.dom) (hO.n7 (by simp [layout.ks.CUR_DOMAIN]))
  · exact nvd_of (hL.ngR_tcb hT hx (by omega) h2 (Or.inr (by unfold RegOffA FpOffA; omega)))
      (hL.n7_tcb hVn hx (by omega) h2)
  · have nc := hL.ncW_sc (vcpuOf := vcpuOf) hVn hq (scCore_in hI hq)
    exact nvd_of (ngR_of_ncW nc) (n7_of_ncW nc)
  · have e := hY.ntw n hn k hk
    exact nvd_of (ngR_of_ne fun t => by rw [e]; intro e'; cases e')
      (n7_of_ne hVn (by rw [e]; intro e'; cases e'))
  · exact nvd_of (ngR_none hL.dtm) (hO.n7 (by simp [layout.ks.DOMAIN_TIME]))
  · exact nvd_of (ngR_none (hY.iq hb i hi).2) (hO.n7 (state_off_lt hb hi))

/-- **`IrqDRd` words in a read cut** `Rc` (P2-A64X gen 21; as `st_rd_R`). -/
theorem irq_drd_R {Rc : U64 → Prop} (hR : RdCutA K Vc vcpuOf Rc) {s : S}
    (hRk : ∀ o : U64, o.val < 223488 → ¬ VDataA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) →
      Rc (core.num.U64.wrapping_add (L.ksb s) o))
    (hVn : VcNone K Vc) (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hc : vcpuOf (L.curW s) = 0#u64) (hb : irq.val < 5376) {w : U64} (h : IrqDRd st T Nt Scs Z irq s w) : Rc w := by
  have hn := irq_drd_nvd hVn hI hL hY hO hc hb h
  rcases irq_drd_reg hI hL hY hb h with hr | ⟨o, ho, rfl⟩
  · exact hR.reg _ hn hr
  · exact hRk o ho hn

set_option maxHeartbeats 4000000 in
/-- **A declining timer-interrupt entry's alternative, on the store guarded to a read cut** `Rc` (P2-A64X gen 21:
`irq_avDecA`'s argument at one entry, over `RdCutA` and the globals at the entry's base, `hRk`). -/
theorem irq_decR {Rc : U64 → Prop} (hA : P0.ArchTotal ar) (hK : RegionOK K) (hm : E2E.MasksWr st)
    (hVn : VcNone K Vc) (hR : RdCutA K Vc vcpuOf Rc) {s s' : S} {a : A} {r r' : Bool × S × A}
    (hE' : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s) (hc : vcpuOf (L.curW s) = 0#u64)
    (hO' : VcOut Vc (L.ksb s) (L.mem s))
    (hRk : ∀ o : U64, o.val < 223488 → ¬ VDataA K Vc vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) →
      Rc (core.num.U64.wrapping_add (L.ksb s) o))
    (hAl : PathObl.Alt st (MaxR K st lk s) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) s s')
    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok r) (hr : r.1 ≠ true)
    (h' : localtimer.handle_timer_irq_local st ar s' a irq pl = ok r') :
    localtimer.handle_timer_irq_local (guard st Rc (fun _ => True)) ar s' a irq pl = ok r' := by
  have hp := irq_isProg S irq pl
  have hz := irq_noZero irq pl
  have eP : ∀ (mm : machine.Store S) (x : S), localtimer.handle_timer_irq_local mm ar x a irq pl =
      interp mm ar (R.localtimer.handle_timer_irq_local irq pl) x a :=
    fun mm x => congrFun (congrFun (hp A ar mm) x) a
  have hE := hE'.ent
  obtain ⟨b, s1, a1⟩ := r
  cases b
  swap
  · exact absurd rfl hr
  by_cases hb : irq.val < 5376
  · have g := irq_dec_guardS ar hA hK (lk := lk) hE.inv hE.lay hE.ly hE.aff hE.nth h
    replace g := (eP _ s).symm.trans g
    obtain ⟨s1', g'⟩ := interp_agree hm (fun w hw => hw.1.2.1) (fun w hw => (hE.dec hw).1) _ hz s s' a false
      s1 a1 hAl.ksb hAl.cpu hAl.masks (fun w hw => hAl.read w hw.1) g
    have hst := (interp_guard _ s' a _ g').1
    have e : r' = (false, s1', a1) := Result.ok_injective (((eP st s').symm.trans h').symm.trans hst)
    subst e
    refine (eP _ s').trans ?_
    exact interp_mono (fun w hw => irq_drd_R hR hRk hVn hE.inv hE.lay hE.ly hO' hc hb hw.2) (fun _ _ => trivial) _
      hz s' a _ g'
  -- above `irqn::MAX`: the run declines before reading memory
  revert h'
  unfold localtimer.handle_timer_irq_local
  rw [PathObl.guard_cur_cpu]
  refine tr_bind_same (fun cpu _ => ?_)
  try simp only [lift]
  rw [num_domains_ne_one_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine tr_bind_same (fun mx emx => ?_)
  refine tr_ite (fun _ h => h) (fun hle => ?_)
  exfalso
  rw [eq_of_spec_fd layout.irq.MAX.spec] at emx
  have e := ok_inj_ff emx
  subst e
  exact hb (by scalar_tac)


set_option maxHeartbeats 4000000 in
/-- **`AvDecA` for the timer interrupt** (module docstring; `irq_decR` at the words outside `VDataA`). Premises:
`VcNone` [J] and the path's own. -/
theorem irq_avDecA (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay K H Rp)
    (hUB : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)
    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s)
    (hVn : VcNone K Vc) :
    AvDecA K Vc vcpuOf (irq_localPathG4 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
      ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe) := by
  intro s a r hE0 hQ hO h hr s' r' hAlt h'
  change localtimer.handle_timer_irq_local st ar s a irq pl = ok r at h
  change localtimer.handle_timer_irq_local st ar s' a irq pl = ok r' at h'
  change localtimer.handle_timer_irq_local (guard st (fun b => ¬ VDataA K Vc vcpuOf b) (fun _ => True)) ar s' a
    irq pl = ok r'
  exact irq_decR ar hA hK hm hVn rdCutA_nv (hE0 : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s)
    (show VcEnt K vcpuOf (L.mem s) (L.curW s) from hQ).ctub hO (fun _ _ h => h) hAlt h hr h'

end irq

end
end Fl4ProofsA64.P2.AvoidWA
