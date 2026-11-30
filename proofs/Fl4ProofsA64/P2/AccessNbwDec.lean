-- GENERATED from Fl4Proofs/P2/AccessNbwDec.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.dec_alt` of the NBWait local path (line P2-NBW)

A run of `syscall.handle_nbwait_local` that declines at the entry `s` declines at every alternative `s'` (`Alt` on
`IoRS K Locks s`), writing only `IoDS s` (the prefix's `FAULT_IP`, `CUR_TIME`, `CONSUMED`), as the I/O port path's
`io_dec_alt` (`AccessIoDecA`):

* `IoPre.slot_alt`: at an alternative, a capability slot whose first word is not Null / Frame there has both cap
  words in `IoRS s` (its class is kept: `Alt.clsEq`; `slot_back`'s argument for any such cap);
* `rab_body_cls`, `rab_loop_cls`: the CSpace walk at two states whose radix-masked slots agree on CNode caps ends
  alike (any non-CNode cap ends a step the same way); `IoPre.keep_alt`, **`IoPre.lookup_alt`**: from an
  alternative's post-prefix state to the entry's, `lookup_slot` gives the same result, whatever slot it ends on
  (`AccessIoAlt`'s `lookup_back` only for a found I/O port cap);
* `nbw_alt_not_acc`: a run that declines at `s` is accepted at no alternative: the two runs are followed in
  lockstep (the prefix by `Ag.wr` / `vm_ag_upd`, the checks by `NbwMid`'s read facts, `suff_congr`, `here_congr`),
  the capability lookup backwards (`IoPre.lookup_alt`);
* `nbw_dec_m`: a declined run on any store reading as `st` and writing the prefix words as `st` (`RdEq`, `PreOK`);
* **`nbw_dec_alt`**: `PathObl.dec_alt`.

Premises: those of `NbwPre` (`AccessNbwOwn`), `RegionOK` / `IoLayA` [J], Arch totality.

AArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the prefix writes `NEXT_IP - 4`; other deltas are
marked `-- a64:`.
-/
import Fl4ProofsA64.P2.AccessNbwAcc
import Fl4ProofsA64.P2.AccessIoDecA
import Fl4ProofsA64.P2.VmRDecBase  -- a64: x86_64 P2.AccessVmDec
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK NullOrFrame TcbSlot GateField TimerField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **One step of the walk at two states whose radix-masked slots agree on CNode caps**: a CNode cap at either
state is the cap at the other (other caps may differ: every non-CNode cap ends the step alike). -/
theorem rab_body_cls {x y : S} {cptr n fuel p r gs g m : U64}
    {w : ControlFlow (capability.Cap × U64 × U64) (core.result.Result cspace.Resolved error.LookupFault)}
    (hm : cspace.mask r = ok m)
    (hR : ∀ z c, obj.Slot.cap st (cnSlot p (z &&& m)) y = ok c → ∃ c0,
      obj.Slot.cap st (cnSlot p (z &&& m)) x = ok c0 ∧ ((∃ p' r' gs' g', c = .CNode p' r' gs' g') → c0 = c) ∧
        ((∃ p' r' gs' g', c0 = .CNode p' r' gs' g') → c0 = c))
    (h : cspace.resolve_address_bits_loop.body st y cptr (.CNode p r gs g) n fuel = ok w) :
    cspace.resolve_address_bits_loop.body st x cptr (.CNode p r gs g) n fuel = ok w := by
  unfold cspace.resolve_address_bits_loop.body at h ⊢
  simp only [obj.Slot.index, lift, bind_ok, hm] at h ⊢
  revert h
  repeat' (first
    | (exact fun h => h)
    | (with_reducible refine tr_ite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible_and_instances refine tr_bind_same (fun _ _ => ?_)))
  all_goals
    intro h
    obtain ⟨c, hc, hk⟩ := bind_eq_ok h
    obtain ⟨c0, hc0, e1, e2⟩ := hR _ c hc
    rw [hc0]
    simp only [bind_ok]
    by_cases hn : ∃ p' r' gs' g', c = .CNode p' r' gs' g'
    · rw [e1 hn]; exact hk
    have hn0 : ¬ ∃ p' r' gs' g', c0 = .CNode p' r' gs' g' := fun h0 => hn (e2 h0 ▸ h0)
    cases c <;> (try exact absurd ⟨_, _, _, _, rfl⟩ hn) <;> cases c0 <;>
      (try exact absurd ⟨_, _, _, _, rfl⟩ hn0) <;> exact hk

/-- **The walk at two states whose radix-masked slots of `C` agree on CNode caps** (`rab_body_cls`), `C` closed
at the first: it ends alike. -/
theorem rab_loop_cls {x y : S} {cptr : U64} {C : U64 → U64 → Prop}
    (hR : ∀ p r m z c, C p r → cspace.mask r = ok m → obj.Slot.cap st (cnSlot p (z &&& m)) y = ok c → ∃ c0,
      obj.Slot.cap st (cnSlot p (z &&& m)) x = ok c0 ∧ ((∃ p' r' gs' g', c = .CNode p' r' gs' g') → c0 = c) ∧
        ((∃ p' r' gs' g', c0 = .CNode p' r' gs' g') → c0 = c))
    (hcl : WalkCl (st := st) x C) (N : Nat) :
    ∀ (cap : capability.Cap) (n fuel : U64) (res : core.result.Result cspace.Resolved error.LookupFault),
      fuel.val < N → (∀ p r gs g, cap = .CNode p r gs g → C p r) →
      cspace.resolve_address_bits_loop st cap y cptr n fuel = ok res →
      cspace.resolve_address_bits_loop st cap x cptr n fuel = ok res := by
  induction N with
  | zero => intro _ _ _ _ hf; omega
  | succ N ih =>
    intro cap n fuel res hf hc h
    rw [rabLoop_unfold] at h ⊢
    obtain ⟨w, hw, hk⟩ := bind_eq_ok h
    have hw' : cspace.resolve_address_bits_loop.body st x cptr cap n fuel = ok w := by
      by_cases hcn : ∃ p r gs g, cap = .CNode p r gs g
      · obtain ⟨p, r, gs, g, rfl⟩ := hcn
        obtain ⟨m, hm, -⟩ := spec_ex_fd (P0.cspace.mask.p0 r)
        exact rab_body_cls hm (fun z c hz => hR p r m z c (hc _ _ _ _ rfl) hm hz) hw
      · rw [← hw]
        cases cap <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ hcn
    rw [hw']; simp only [bind_ok]
    cases w with
    | done z => exact hk
    | cont v =>
      obtain ⟨p, r, gs, g, rfl⟩ : ∃ p r gs g, cap = .CNode p r gs g := by
        by_contra hcn
        (cases cap <;> (try simp [cspace.resolve_address_bits_loop.body] at hw')) <;> exact hcn ⟨_, _, _, _, rfl⟩
      obtain ⟨m, z, hm, hoff, hlt⟩ := rab_body_cont2 st hw'
      exact ih v.1 v.2.1 v.2.2 res (by omega)
        (fun p' r' gs' g' e => hcl p r m z p' r' gs' g' (hc _ _ _ _ rfl) hm (e ▸ hoff)) hk

/-- `lookup_cap` finding a cap: the slot `lookup_slot` found holds it. -/
theorem lookup_cap_ok {x : S} {t cptr : U64} {c : capability.Cap}
    (h : cspace.lookup_cap st x t cptr = ok (.Ok c)) :
    ∃ xr, cspace.lookup_slot st x t cptr = ok (.Ok xr) ∧ obj.Slot.cap st xr.slot x = ok c := by
  unfold cspace.lookup_cap at h
  obtain ⟨rs, ers, h⟩ := bind_eq_ok h
  cases rs with
  | Ok xr =>
    obtain ⟨c', ec, h⟩ := bind_eq_ok h
    have e := ok_inj_ff h
    injection e with e
    exact ⟨xr, ers, e ▸ ec⟩
  | Err lf => exact absurd (ok_inj_ff h) (by simp)

theorem lookup_cap_of {x : S} {t cptr : U64} {c : capability.Cap} {xr : cspace.Resolved}
    (h1 : cspace.lookup_slot st x t cptr = ok (.Ok xr)) (h2 : obj.Slot.cap st xr.slot x = ok c) :
    cspace.lookup_cap st x t cptr = ok (.Ok c) := by
  unfold cspace.lookup_cap
  rw [h1]; simp only [bind_ok]
  rw [h2]; simp only [bind_ok]

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64}

/-- **At an alternative, a capability slot whose first word is not Null / Frame there** has both cap words in
`IoRS s`. -/
theorem IoPre.slot_alt (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {sl : U64} (hsl : sl ∈ K.slots) (hn' : ¬ NullOrFrame (L.mem s' sl)) :
    IoRS (st := st) K Locks s sl ∧ IoRS (st := st) K Locks s (core.num.U64.wrapping_add sl 8#u64) := by
  refine P.slot (Locks := Locks) hsl ((em (TcbSlot K sl)).imp_right fun hT hn => hn' ?_)
  have hf := P.lay.slotf sl hsl  -- a64: `VmLayA` splits x86_64 `slot8`
  have hreg : region K sl = .slot sl := P.lay.slotw sl hsl sl ⟨le_refl _, by omega⟩
  by_cases hR : IoRS (st := st) K Locks s sl
  · rw [Al.read sl hR]; exact hn
  have hko : OwnMap.ko K m0 sl = .gate := by
    unfold OwnMap.ko; simp only [hreg]; rw [if_pos ⟨rfl, hT⟩]
  have e := Al.clsEq sl hR (P.region_kernel (Or.inl (by rw [hreg]; simp))) (Or.inl hko)
  unfold OwnMap.cls at e
  simp only [hreg] at e
  by_contra hc
  rw [if_neg (fun h => hc h.2.2), if_pos ⟨rfl, hT, hn⟩] at e
  exact hc (by rw [e]; left; rfl)

/-- **The prefix at the entry and at an alternative** (the same `FAULT_IP` value): the same Arch value, and the
post-prefix states agree on `IoRS s` (`Ag.wr`, `vm_ag_upd`). -/
theorem IoPre.ag_prefix {A : Type} {ar : machine.Arch A} (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (G : Ag st (IoRS (st := st) K Locks s) s s') {v : U64} {a a1 a1' : A} {s2 s2' : S}
    (eu : sched.update_timestamp st ar (L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v) a = ok (s2, a1))
    (eu' : sched.update_timestamp st ar (L.wr s' (regA (L.curW s) layout.reg.FAULT_IP) v) a = ok (s2', a1')) :
    a1' = a1 ∧ Ag st (IoRS (st := st) K Locks s) s2 s2' := by
  have hRa : ∀ b, IoRS (st := st) K Locks s b → Aligned b := fun _ h => h.1
  have G1 := G.wr hRa (a := regA (L.curW s) layout.reg.FAULT_IP) (v := v)
    (P.reg (Locks := Locks) (by simp [layout.reg.FAULT_IP])).1.1
  refine vm_ag_upd hRa G1 ?_ ?_ eu eu'
  · show IoRS _ _ _ (L.nodeAt _ _ _); rw [nd_wr]
    exact (P.nd (Locks := Locks) _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
  · show IoRS _ _ _ (L.nodeAt _ _ _); rw [nd_wr]
    exact (P.nd (Locks := Locks) _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1

/-- **The alternative's prefix keeps its capability slots' first words.** -/
theorem IoPre.keep_alt (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {R : U64 → Prop} (G : Ag st R s s')
    (hcur : L.curW s' = L.curW s) {s2' : S} (w' : WritesIn st s' s2' (PreW (L := L) s' (L.curW s'))) :
    ∀ q ∈ K.slots, L.mem s2' q = L.mem s' q := fun q hq => by
  have h8 := P.lay.slot8 q hq
  have hf := P.lay.slotf q hq  -- a64: `VmLayA` splits x86_64 `slot8`
  refine w'.2.2 q h8 fun hp => P.slot_notPreW hq (b := q) ⟨le_refl _, by omega⟩ ?_
  unfold PreW at hp ⊢
  rwa [hcur, show ctA (L := L) s' = ctA (L := L) s from G.node _,
    show cnA (L := L) s' = cnA (L := L) s from G.node _] at hp

/-- **`lookup_slot` from an alternative's post-prefix state `s2'` to the entry's `s2`**: a radix-masked slot of
the entry's CNode set holding a CNode cap at either state is gate-owned (`IoPre.slot`, `IoPre.slot_alt`) and holds
the same cap at both, so the walk ends alike (`rab_loop_cls`), whatever it ends on. -/
theorem IoPre.lookup_alt (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {s2 s2' : S} (G2 : Ag st (IoRS (st := st) K Locks s) s2 s2') (w : WritesIn st s s2 (PreW (L := L) s (L.curW s)))
    (keep' : ∀ q ∈ K.slots, L.mem s2' q = L.mem s' q) {cptr : U64}
    {res : core.result.Result cspace.Resolved error.LookupFault}
    (h : cspace.lookup_slot st s2' (L.curW s) cptr = ok res) : cspace.lookup_slot st s2 (L.curW s) cptr = ok res := by
  obtain ⟨C, hroot, hcl, hC⟩ := P.walk
  have hL : Slot8 K := fun q hq' => ⟨P.lay.slot8 q hq', P.lay.slotf q hq'⟩  -- a64: `VmLayA` splits x86_64 `slot8`
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq', hbq⟩ := hs; exact P.slot_keep w hq' hbq hb
  have eC : ∀ p r m y, C p r → cspace.mask r = ok m →
      obj.Slot.cap st (cnSlot p (y &&& m)) s2 = obj.Slot.cap st (cnSlot p (y &&& m)) s :=
    fun p r m y hp hm => cap_agree hL (hC p r m y hp hm).1 ag
  have hts := P.lay.tslot _ (P.hT _ P.cT) _ _ (tcb_slot_ctable _) (by simp [layout.tcb.SLOT_CTABLE])
  have esl : obj.Slot.cap st (L.curW s) s2 = obj.Slot.cap st (L.curW s) s := cap_agree hL hts.1 ag
  have cls : ∀ q ∈ K.slots, ∀ c, obj.Slot.cap st q s2' = ok c → ∃ c0, obj.Slot.cap st q s2 = ok c0 ∧
      ((∃ p' r' gs' g', c = .CNode p' r' gs' g') → c0 = c) ∧ ((∃ p' r' gs' g', c0 = .CNode p' r' gs' g') → c0 = c) := by
    intro q hq c hc
    have h8 := P.lay.slot8 q hq
    have hf := P.lay.slotf q hq  -- a64: `VmLayA` splits x86_64 `slot8`
    obtain ⟨c0, hc0, -⟩ := spec_ex_fd (P0.obj.Slot.cap.p0 st q s2 L.total)
    have fin : IoRS (st := st) K Locks s q ∧ IoRS (st := st) K Locks s (core.num.U64.wrapping_add q 8#u64) →
        c0 = c := fun hr => by
      rw [cap_congr_ag G2 hr.1 hr.2, hc0] at hc; exact ok_inj_ff hc
    refine ⟨c0, hc0, fun hk => fin ?_, fun hk => fin ?_⟩
    · have hn := cap_not_nof hc (Or.inl hk)
      rw [keep' q hq] at hn
      exact P.slot_alt Al hq hn
    · have hn := cap_not_nof hc0 (Or.inl hk)
      rw [ag q ⟨q, hq, le_refl _, by omega⟩ h8] at hn
      exact P.slot (Locks := Locks) hq (Or.inr hn)
  have e0 : obj.Slot.cap st (L.curW s) s2' = obj.Slot.cap st (L.curW s) s2 := by
    obtain ⟨r0, r8⟩ := P.slot (Locks := Locks) hts.1
      (Or.inl ⟨L.curW s, P.hT _ P.cT, le_refl _, by have := hts.1; omega⟩)
    exact cap_congr_ag G2 r0 r8
  unfold cspace.lookup_slot at h ⊢
  rw [tcb_slot_ctable] at h ⊢
  simp only [bind_ok] at h ⊢
  rw [e0] at h
  obtain ⟨root, er, h⟩ := bind_eq_ok h
  rw [er]
  simp only [bind_ok]
  exact rab_loop_cls (fun p r m z c hp hm hz => cls _ (hC p r m z hp hm).1 c hz)
    (fun p r m y p' r' gs' g' hp hm hc => hcl p r m y p' r' gs' g' hp hm (by rw [← eC p r m y hp hm]; exact hc))
    66 root _ 65#u64 _ (by simp) (fun p r gs g e => hroot p r gs g (by rw [← esl, ← e]; exact er)) h

/-- **The slot the post-prefix lookup of the caller's `CAP` register finds** is a capability slot fl4-sync locked
(`NbwPre.slk`: the prefix keeps the slots and `CAP`, `lookup_slot_back`), so its cap words are readable. -/
theorem NbwPre.found_lk (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {s2 : S}
    (w : WritesIn st s s2 (PreW (L := L) s (L.curW s))) {y : cspace.Resolved}
    (el : cspace.lookup_slot st s2 (L.curW s) (L.mem s2 (regA (L.curW s) layout.reg.CAP)) = ok (.Ok y)) :
    IoRS (st := st) K Locks s y.slot ∧ IoRS (st := st) K Locks s (core.num.U64.wrapping_add y.slot 8#u64) := by
  obtain ⟨C, hroot, hcl, hC⟩ := P.io.walk
  have hL : Slot8 K := fun q hq' => ⟨P.io.lay.slot8 q hq', P.io.lay.slotf q hq'⟩  -- a64: `VmLayA` splits x86_64 `slot8`
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq', hbq⟩ := hs; exact P.io.slot_keep w hq' hbq hb
  have hts := P.io.lay.tslot _ (P.io.hT _ P.io.cT) _ _ (tcb_slot_ctable _) (by simp [layout.tcb.SLOT_CTABLE])
  obtain ⟨KC, hKC, eKC⟩ := regA_eq P.io.tA (r := layout.reg.CAP) (by simp [layout.reg.CAP])
  have ecap : L.mem s2 (regA (L.curW s) layout.reg.CAP) = L.mem s (regA (L.curW s) layout.reg.CAP) := by
    rw [eKC]
    exact w.2.2 _ (field_aligned P.io.tA (by rw [hKC]; simp [layout.reg.CAP]) (by rw [hKC]; simp [layout.reg.CAP]))
      (preW_tcb P.io.tA P.io.np P.io.cT (by rw [hKC]; simp [layout.reg.CAP]) (by rw [hKC]; simp [layout.reg.CAP]))
  rw [ecap] at el
  have hl := lookup_slot_back (tcb_slot_ctable _) (cap_agree hL hts.1 ag)
    (fun p r m y hp hm => cap_agree hL (hC p r m y hp hm).1 ag) hcl hroot el
  exact P.io.slot_lk (P.io.fin y hl).1 (P.slk y hl)

set_option maxHeartbeats 4000000 in
/-- **A run that declines at `s` is accepted at no alternative state** (module docstring). -/
theorem nbw_alt_not_acc {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {r : Bool × S × A} {z : S} {b : A} (h : syscall.handle_nbwait_local st ar s a number n = ok r)
    (hr : r.1 ≠ true) (h' : syscall.handle_nbwait_local st ar s' a number n = ok (true, z, b)) : False := by
  have hRa : ∀ b, IoRS (st := st) K Locks s b → Aligned b := fun _ h => h.1
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have ndR : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → IoRS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) :=
    fun o h1 h2 => (P.io.nd (Locks := Locks) o h1 h2).1
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]
    exact G.m _ (ndR _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))
  -- the accepted run's `schedulable_here`, for the current SC
  obtain ⟨nx0, s10, s20, a10, enx0, es10, eu0, eh0⟩ := nbw_inv h'
  unfold syscall.handle_nbwait_local at h h'
  rw [cur_thread_ok] at h h'
  simp only [lift, bind_ok] at h h'
  rw [num_domains_ne_one_false] at h h'
  simp only [Bool.false_eq_true, ↓reduceIte] at h h'
  rw [hcur] at h' enx0 es10 eh0
  by_cases d1 : (number != fl4_abi.syscall.SysNBWait) = true
  · rw [if_pos d1] at h'; simp at h'
  rw [if_neg d1] at h h'
  rw [flags_ok] at h h'
  simp only [lift, bind_ok] at h h'
  have eflg : L.mem s' (core.num.U64.wrapping_add (L.curW s) 3456#u64) =
      L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) :=
    G.m _ (P.io.home (Locks := Locks) (off := 3456#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField])).1
  rw [eflg] at h'
  by_cases d2 : (L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) &&&
      fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos d2] at h'; simp at h'
  rw [if_neg d2] at h h'
  rw [reg_ok] at h h'
  simp only [lift, bind_ok] at h h'
  rw [G.m _ (P.io.reg (Locks := Locks) (by simp [layout.reg.NEXT_IP])).1] at h'
  rw [set_reg_ok'] at h h'
  simp only [bind_ok] at h h'
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2', a1'⟩, eu', h'⟩ := bind_eq_ok h'
  try simp only [uncurry_apply_pair] at h h'
  try dsimp only at h h'
  -- the two prefixes
  obtain ⟨ea, G2⟩ := P.io.ag_prefix G eu eu'
  subst a1'
  have es1 := set_reg_ok' (L := L) s (L.curW s) layout.reg.FAULT_IP
    (core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 4#u64)  -- a64: 2#u64->4#u64
  have w := prefix_writes ar hA P.io.tp P.io.np P.io.cT es1 eu
  have nd2 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s (L.cpu s) o := fun o => by
    rw [w.2.1, nodeAt_of_ksb w.1]
  -- the current SC at the entry
  have e20 : s20 = s2' := by
    rw [reg_ok, G.m _ (P.io.reg (Locks := Locks) (by simp [layout.reg.NEXT_IP])).1] at enx0
    rw [← ok_inj_ff enx0, set_reg_ok'] at es10
    rw [← ok_inj_ff es10, eu'] at eu0
    exact (Prod.mk.inj (ok_inj_ff eu0)).1.symm
  rw [e20] at eh0
  have rsc : IoRS (st := st) K Locks s (scA (L.curW s)) :=
    P.io.gate (off := 3464#u64) P.io.cT (by simp) (by simp) (by simp) (by simp [GateField])
  have e3 : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    w.2.2 _ (hRa _ rsc) (preW_tcb P.io.tA P.io.np P.io.cT (K := 3464#u64) (by simp) (by simp))
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := by rw [← e3, ← G2.m _ rsc]; exact (here_facts eh0).sc
  have hsc0 : L.mem s (scA (L.curW s)) = L.cscW s := (P.io.hcsc hsc).symm
  obtain ⟨C', sl, M⟩ := nbw_hmid ar hA P hsc0 hsc _ _ s2 a1 (reg_ok _ _ _) es1 eu
  -- `cur_sc`, `bound_tcb`, the `CAP` register
  rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s2), eq_of_spec_fd (obj.Ntfn.bound_tcb.val (L := L) s2 n),
    reg_ok] at h
  rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s2'), eq_of_spec_fd (obj.Ntfn.bound_tcb.val (L := L) s2' n),
    reg_ok] at h'
  simp only [bind_ok] at h h'
  rw [show L.mem s2 (L.nodeA s2 layout.node.CUR_SC) = L.cscW s2 from rfl] at h
  rw [show L.mem s2' (L.nodeA s2' layout.node.CUR_SC) = L.cscW s2' from rfl] at h'
  have ecs : L.cscW s2' = L.cscW s2 := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [G2.node]; exact G2.m _ (by rw [nd2]; exact ndR _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))
  have ebt : L.mem s2' (ntfnBtA n) = L.mem s2 (ntfnBtA n) := G2.m _ P.nbt
  have ecp : L.mem s2' (regA (L.curW s) layout.reg.CAP) = L.mem s2 (regA (L.curW s) layout.reg.CAP) :=
    G2.m _ (P.io.reg (Locks := Locks) (by simp [layout.reg.CAP])).1
  rw [ecs, ebt, ecp] at h'
  -- the lookup: the alternative's notification cap was found at the entry's state
  obtain ⟨r0, er0, hB⟩ := bind_eq_ok h
  clear h
  obtain ⟨r0', er0', hA⟩ := bind_eq_ok h'
  clear h'
  obtain ⟨⟨t1, mr⟩, ep', h'⟩ := bind_eq_ok hA
  clear hA
  try simp only [uncurry_apply_pair] at h'
  try dsimp only at h'
  cases mr
  · simp at h'
  obtain ⟨rfl, x0, g0, rfl, hbd⟩ := nbw_match_true ep'
  obtain ⟨xr, el', ec'⟩ := lookup_cap_ok er0'
  -- the alternative's prefix keeps its capability slots
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [Al.cpu]; exact P.io.np.ksb Al.ksb
  have hcT' : L.curW s' ∈ T := by rw [hcur]; exact P.io.cT
  have es1' : obj.Tcb.set_reg st (L.curW s') s' layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 4#u64) =  -- a64: 2#u64->4#u64
      ok (L.wr s' (regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) := by  -- a64: 2#u64->4#u64
    rw [hcur]; exact set_reg_ok' _ _ _ _
  have keep' := P.io.keep_alt G hcur (prefix_writes ar hA P.io.tp hN' hcT' es1' eu')
  have el := P.io.lookup_alt Al G2 w keep' el'
  obtain ⟨hy0, hy8⟩ := P.found_lk w el
  have ec : obj.Slot.cap st xr.slot s2 = ok (.Notification n x0 g0 true) := by
    rw [← cap_congr_ag G2 hy0 hy8]; exact ec'
  rw [lookup_cap_of el ec] at er0
  obtain rfl := ok_inj_ff er0
  obtain ⟨p0, ep, h⟩ := bind_eq_ok hB
  clear hB
  obtain rfl := ok_inj_ff (ep'.symm.trans ep)
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  try simp only [↓reduceIte] at h
  try simp only [↓reduceIte] at h'
  -- the checks, in step
  obtain ⟨nsc, -, -, -⟩ := M.nw hbd
  rw [eq_of_spec_fd (obj.Ntfn.sc.val (L := L) s2 n)] at h
  rw [eq_of_spec_fd (obj.Ntfn.sc.val (L := L) s2' n), G2.m _ nsc] at h'
  simp only [bind_ok] at h h'
  by_cases d4 : (L.mem s2 (ntfnScA n) != 0#u64) = true
  · rw [if_pos d4] at h'; simp at h'
  rw [if_neg d4] at h h'
  rw [tcb_sc_ok] at h h'
  rw [G2.m _ M.sc] at h'
  simp only [bind_ok] at h h'
  by_cases d5 : (L.mem s2 (scA (L.curW s)) != L.cscW s2) = true
  · rw [if_pos d5] at h'; simp at h'
  rw [if_neg d5] at h h'
  rw [eq_of_spec_fd (sched.action.spec (L := L) s2)] at h
  rw [eq_of_spec_fd (sched.action.spec (L := L) s2')] at h'
  have eac : L.actionW s2' = L.actionW s2 := by
    unfold LawfulStore.actionW
    rw [G2.node]
    exact G2.m _ (by rw [nd2]; exact ndR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
  rw [eac] at h'
  simp only [bind_ok] at h h'
  by_cases d6 : (L.actionW s2 != sched.ACTION_RESUME_CURRENT) = true
  · rw [if_pos d6] at h'; simp at h'
  rw [if_neg d6] at h h'
  rw [eq_ok_of_spec (obj.Tcb.yield_to.spec (L := L) s2 _)] at h
  rw [eq_ok_of_spec (obj.Tcb.yield_to.spec (L := L) s2' _), show L.mem s2' (yieldA (L.curW s)) =
    L.mem s2 (yieldA (L.curW s)) from G2.m _ M.yld] at h'
  simp only [bind_ok] at h h'
  by_cases d7 : (L.mem s2 (yieldA (L.curW s)) != 0#u64) = true
  · rw [if_pos d7] at h'; simp at h'
  rw [if_neg d7] at h h'
  rw [io_consumed_ok] at h h'
  have ecn : L.mem s2' (L.nodeAt s2' (L.cpu s2') layout.node.CONSUMED) =
      L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) := by
    rw [G2.node]
    exact G2.m _ (by rw [nd2]; exact ndR _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))
  rw [ecn] at h'
  simp only [bind_ok] at h h'
  rw [suff_congr G2 a1 M.rh] at h'
  obtain ⟨b2, eb2, h⟩ := bind_eq_ok h
  rw [eb2] at h'
  simp only [bind_ok] at h'
  cases b2
  · simp at h'
  simp only [↓reduceIte] at h h'
  rw [here_congr G2
    (by show IoRS _ _ _ (L.nodeAt _ _ _); rw [nd2]; exact ndR _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (by show IoRS _ _ _ (L.nodeAt _ _ _); rw [nd2]; exact ndR _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]))
    (by show IoRS _ _ _ (L.nodeAt _ _ _); rw [nd2]
        exact ndR _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD]))
    M.td M.rs M.dt M.cd M.af M.dom M.sc M.inq] at h'
  obtain ⟨b3, eb3, h⟩ := bind_eq_ok h
  rw [eb3] at h'
  simp only [bind_ok] at h'
  cases b3
  · simp at h'
  simp only [↓reduceIte] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact hr (by rw [← ok_inj_ff h])

end


section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {m : machine.Store S}

set_option maxHeartbeats 1000000 in
/-- **A declined NBWait run on `m`** (reading as `st`, writing the prefix words as `st`). -/
theorem nbw_dec_m (h : RdEq st m) {A : Type} {ar : machine.Arch A} {x : S} {a : A} {number : I64} {n : U64}
    {r : Bool × S × A} (hP : PreOK st m x (L.curW x))
    (hr : syscall.handle_nbwait_local st ar x a number n = ok r) (hn : r.1 ≠ true) :
    syscall.handle_nbwait_local m ar x a number n = ok r := by
  unfold syscall.handle_nbwait_local at hr ⊢
  revert hr
  rw [h.ro x (fun q => sched.cur_thread q x) (fun _ => rfl), cur_thread_ok]
  simp only [bind_ok]
  refine tr_ite (fun _ h => h) (fun _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [h.ro x (fun q => obj.Tcb.flags q (L.curW x) x) (fun _ => rfl)]
  refine tr_bind_same (fun f _ => tr_bind_same (fun f1 _ => tr_ite (fun _ h => h) (fun _ => ?_)))
  rw [h.ro x (fun q => obj.Tcb.reg q (L.curW x) x layout.reg.NEXT_IP) (fun _ => rfl)]
  refine tr_bind_same (fun nx _ => tr_bind_same (fun v _ => ?_))
  have es : obj.Tcb.set_reg m (L.curW x) x layout.reg.FAULT_IP v = obj.Tcb.set_reg st (L.curW x) x layout.reg.FAULT_IP v := by
    unfold obj.Tcb.set_reg
    simp only [lift, bind_ok]
    exact hP x _ _ (Or.inl rfl) rfl rfl
  rw [es]
  refine tr_bind_same (fun s1 es1 => ?_)
  rw [set_reg_ok'] at es1
  rw [upd_m h hP (by rw [← ok_inj_ff es1, L.ksb_wr]) (by rw [← ok_inj_ff es1, L.cpu_wr])]
  refine tr_bind_same (fun q _ => ?_)
  obtain ⟨s2, a1⟩ := q
  try simp only [uncurry_apply_pair]
  try dsimp only
  rw [h.ro s2 (fun q => sched.cur_sc q s2) (fun _ => rfl)]
  refine tr_bind_same (fun csc _ => ?_)
  rw [h.ro s2 (fun q => obj.Ntfn.bound_tcb q n s2) (fun _ => rfl)]
  refine tr_bind_same (fun bd _ => ?_)
  rw [h.ro s2 (fun q => obj.Tcb.reg q (L.curW x) s2 layout.reg.CAP) (fun _ => rfl)]
  refine tr_bind_same (fun cp _ => ?_)
  rw [h.ro s2 (fun q => cspace.lookup_cap q s2 (L.curW x) cp) (fun _ => rfl)]
  refine tr_bind_same (fun rc _ => tr_bind_same (fun pm _ => ?_))
  obtain ⟨t1, mr⟩ := pm
  try simp only [uncurry_apply_pair]
  try dsimp only
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  rw [h.ro s2 (fun q => obj.Ntfn.sc q n s2) (fun _ => rfl)]
  refine tr_bind_same (fun i4 _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [h.ro s2 (fun q => obj.Tcb.sc q t1 s2) (fun _ => rfl)]
  refine tr_bind_same (fun i5 _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [h.ro s2 (fun q => sched.action q s2) (fun _ => rfl)]
  refine tr_bind_same (fun i6 _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [h.ro s2 (fun q => obj.Tcb.yield_to q t1 s2) (fun _ => rfl)]
  refine tr_bind_same (fun i7 _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [h.ro s2 (fun q => sched.consumed q s2) (fun _ => rfl)]
  refine tr_bind_same (fun i8 _ => ?_)
  rw [h.ro s2 (fun q => sporadic.sufficient q ar s2 a1 csc i8) (fun _ => rfl)]
  refine tr_bind_same (fun b2 _ => tr_ite (fun _ => ?_) (fun _ h => h))
  rw [h.ro s2 (fun q => fastpath.schedulable_here q s2 t1) (fun _ => rfl)]
  refine tr_bind_same (fun b3 _ => tr_ite (fun _ hk => ?_) (fun _ h => h))
  exfalso
  obtain ⟨_, -, hk⟩ := bind_eq_ok hk
  obtain ⟨_, -, hk⟩ := bind_eq_ok hk
  exact hn (by rw [← ok_inj_ff hk])

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64}

/-- **`PathObl.dec_alt`** for the NBWait path (module docstring). -/
theorem nbw_dec_alt {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hK : RegionOK K) (hLA : IoLayA K)
    {number : I64} (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {a : A} {r r' : Bool × S × A}
    (h : syscall.handle_nbwait_local st ar s a number n = ok r) (hr : r.1 ≠ true)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    (h' : syscall.handle_nbwait_local st ar s' a number n = ok r') :
    r'.1 ≠ true ∧
      syscall.handle_nbwait_local (guard st (fun _ => True) (IoDS (st := st) s)) ar s' a number n = ok r' ∧
      syscall.handle_nbwait_local (mguard st (fun x y => StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m0)
        (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a number n = ok r' := by
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have ecur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]
    exact G.m _ (P.io.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])).1
  have hDS : ∀ b, (b = regA (L.curW s') layout.reg.FAULT_IP ∨
      b = L.nodeAt s' (L.cpu s') layout.node.CUR_TIME ∨ b = L.nodeAt s' (L.cpu s') layout.node.CONSUMED) →
      IoDS (st := st) s b := fun b hb => by
    rw [ecur, G.node, G.node] at hb; exact hb
  have hn : r'.1 ≠ true := fun e => by
    obtain ⟨b1, z, c⟩ := r'
    change b1 = true at e
    subst e
    exact nbw_alt_not_acc hA P Al h hr h'
  refine ⟨hn, nbw_dec_m (st := st) ⟨fun _ _ => guard_read trivial, fun _ _ => guard_read_pair trivial trivial,
    fun _ => rfl, fun _ => rfl⟩ (fun y b v hb _ _ => guard_write (hDS b hb)) h' hn, ?_⟩
  have hR : RdEq st (mguard st (fun x y => StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m0)
      (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine nbw_dec_m hR (fun y b v hb _ _ => ?_) h' hn
  obtain ⟨ha, hs⟩ := IoDS.safe P.io (hDS b hb)
  rw [L.write_eq]
  exact mguard_write (L.write_eq y b v) (stepOK_safe (m0 := m0) hK hLA ha hs)

end

end Fl4ProofsA64.P2.PathObl
