/-
# P2 (AArch64 integration, P2-A64X gen 32): **the Delete-with-PTE slot of `fl4LocPB` keeps P1's `MdbS`**

Architect 15:13Z, item 2. The Delete-with-PTE slot (`delSlotP`, `inv_localPathPA`) deletes a slot holding a mapped
small `Frame` cap. An accepted run goes through `inv_accMdbG` (`P2/MdbKeepPmA.lean`: the prefix, `after_invocation`
and `finish` keep every slot word); its decode block (**`del_blkMdb`**):

* a message shorter than two words: the decode returns `TruncatedMessage` at the post-prefix state, the reply writes
  the caller's `IoTW` words and user words (`reply_error_ku8`), no slot word; `FinOK` from `truncFinR`;
* otherwise (`DelEntP`, `delEntP_of`): `set_thread_state` (the caller's `IoTW` words), then `cdt.delete` of the target
  `dest`, which is **`unmap_page`** (`unmapLeaf` at the plan's leaf `e`, a PTE word, no slot word: `unmap_pte`,
  `unmapLeaf_st`) then **`cdt.empty_slot dest .Null`** (**`del_runSt`**). `MdbS` is kept to `unmap_page`'s state
  (`MdbS.keep`), and P1's **`cdt.empty_slot.mdbO`** carries it through `empty_slot`: the cleanup is `Null`, so
  `post_cap_deletion` writes nothing (`pcd_null`, `Pw := False`). The reply (`invRep_ok_ku8` at the layout with no
  user word, `SchedOK` from `cnDelP_keep`) writes `IoTW` words only. `FinOK` from `delFinR`.

P2-Sync gen 4 (Architect 17:41Z, proofs only, every statement above unchanged): **`DelSl`** / **`del_blkSl`** (the
block's slot words: the entry's, or those of `empty_slot dest .Null` from a state with the entry's slot words;
`del_blkMdb` now derives `MdbS` from it) and **`del_accSl`**, for the edit form (`P2/MdbWirePDA.lean`).

**`delSlotP_mdb`**: the slot of `fl4LocPB` keeps `MdbS` (`MdbKeepP`; `MdbKeepP.toE` gives `MdbKeepPE`).
**`EpochA.osok`** / **`EpochAP.osok`**: the `OSOK` both slot lemmas take holds at every epoch layout (`EntryInvA.os`),
so the wiring discharges it from the serial state's epoch data.

Lemma hypotheses (no premise of any top-level theorem): `hS : SlotLayK` and the **state-free `hO : OSOK T Ω Sg
K.slots`** (`cdt.empty_slot.mdbO`'s slot-set facts, with `∀ y ∈ OS, y ≠ 0` as `OSOK.nz`), as the ruling allows. No new
[J], [P] or [W]; `EpochAP`, `ExecPA`, `fl4LocPB` and `serializable_fl4_localVP` are unchanged.
-/
import Fl4ProofsA64.P2.MdbKeepPmA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA Fl4ProofsA64.P2.E2EP
open Fl4ProofsA64.P2.OwnMap (KLayout region fld own InW RegionOK)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP UserOKP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA)

noncomputable section
open Classical

section del
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}

/-- A word of some slot's 32 bytes is a slot-region word (`SlotLayK.sw`). -/
theorem SlotLayK.wd {Kl : KLayout} (hS : SlotLayK Kl) {b : U64} (h : SlotW Kl b) : SlotWd Kl b :=
  let ⟨q, hq, hb⟩ := h
  ⟨q, hS.sw q hq b hb⟩

/-- A slot-region word is a word of some slot's 32 bytes (`region_slot_inv`). -/
theorem SlotWd.w {Kl : KLayout} {b : U64} (h : SlotWd Kl b) : SlotW Kl b :=
  let ⟨_, hq⟩ := h
  let ⟨h1, h2⟩ := OwnMap.region_slot_inv hq
  ⟨_, h1, h2⟩

/-- **`cdt.delete` of a mapped small frame slot on `st`**: `unmap_page`, then `empty_slot` with a null cleanup. -/
theorem del_runSt {x : S} {a : A} {dest fp rt asid va : U64}
    (hc : obj.Slot.cap st dest x = ok (.Frame fp .Small rt false true false asid va)) (hA0 : asid ≠ 0#u64)
    {y : core.result.Result Unit error.Exc × S × A} (h : cdt.delete st ar x a dest true = ok y) :
    ∃ x1 a1, vspace.unmap_page st ar x a .Small asid va fp = ok (x1, a1) ∧
      cdt.empty_slot st ar x1 a1 dest .Null = ok (y.2.1, y.2.2) := by
  unfold cdt.delete at h
  simp only [↓reduceIte] at h
  obtain ⟨y0, hf, h⟩ := bind_eq_ok h
  obtain ⟨x1, a1, hu, rfl⟩ := finImm_frame_pte ar hc hA0 hf
  refine ⟨x1, a1, hu, ?_⟩
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨cf, ecf, h⟩ := bind_eq_ok h
  try simp only [core.result.Result.Insts.CoreOpsTry.branch] at ecf
  rw [← ok_inj_ff ecf] at h
  try dsimp only at h
  obtain ⟨⟨x2, a2⟩, he, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  exact he

variable (st ar) in
/-- (P2-Sync gen 4) **The slot words of a Delete-with-PTE decode block's end `z`**: those of the entry `s`, or those
of `cdt.empty_slot dest .Null` (`dest` the target the CNode cap at the plan's slot finds at `s`, a slot of `Kl`) run
from a state `x1` with `s`'s slot words. -/
def DelSl (Kl : KLayout) (p : localinv.Plan) (s z : S) : Prop :=
  (∀ b, Aligned b → SlotWd Kl b → L.mem z b = L.mem s b) ∨
    ∃ (cp cr cg cgb dest : U64) (x1 y1 : S) (a1 a2 : A), obj.Slot.cap st p.slot s = ok (.CNode cp cr cg cgb) ∧
      cspace.lookup_target_slot st s (.CNode cp cr cg cgb) (L.mem s (regA (L.curW s) layout.reg.X2))
        (L.mem s (regA (L.curW s) layout.reg.X3)) = ok (.Ok dest) ∧ dest ∈ Kl.slots ∧
      (∀ b, Aligned b → SlotWd Kl b → L.mem x1 b = L.mem s b) ∧ cdt.empty_slot st ar x1 a1 dest .Null = ok (y1, a2) ∧
      ∀ b, Aligned b → SlotWd Kl b → L.mem z b = L.mem y1 b

/-- (P2-Sync gen 4) **The Delete-with-PTE decode block's slot words** (module docstring; gen 32's `del_blkMdb` proof
with the conclusion stated on the slot words; P2-Sync gen 5: at `PrePAL`). -/
theorem del_blkSlL (hA : P0.ArchTotal ar) (hS : SlotLayK K.toKLayout) {s : S} {a : A}
    (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) (hW : IoWr st (NSl K.toKLayout) K.heap.scBits s)
    {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (emi : msg.msg_info st s (L.curW s) = ok info) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) : DelSl st ar K.toKLayout p s z.1 := by
  have hq := hE.2.1
  have PE := hq.1.1.1
  have N := io_narNS PE
  have nSt : NSl K.toKLayout (stA (L.curW s)) :=
    ⟨(PE.stw (Locks := Locks)).2.1, N.curW _ (by rw [st_val]; omega) (by rw [st_val]; omega) (by rw [st_val]; omega)⟩
  have nT : ∀ b, IoTW (L.curW s) b → ¬ SlotWd K.toKLayout b := by
    rintro b (⟨r, hr, rfl⟩ | rfl)
    · exact (N.reg PE.tA hr).2
    · exact nSt.2
  rw [(hq.1.2.2.1 (L.curW s) info (cur_thread_ok s) emi).1] at hy
  obtain ⟨Pp, Tb, Lv, m1, hV, h0T, hc, hag⟩ := hE.agT
  have E := delEntP_ofL hE
  have hsK : p.slot ∈ K.toKLayout.slots := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := del_coreP hq; exact h
  -- the post-prefix state
  obtain ⟨-, hs1, hu, hi3, -, hb2, -⟩ := id C
  have w0 := prefix_writes ar hA PE.tp PE.np PE.cT hs1 hu
  have Hf := here_facts hb2
  have Ent := PE.entR (Locks := Locks) hW
  have I := IoS2.of_ent hA Ent hs1 hu Hf.sc
  have hct : L.curW s2 = L.curW s := I.cur
  have ha2 : L.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    rw [eq_of_spec_fd (sched.action.spec (L := L) s2)] at hi3; exact ok_inj_ff hi3
  have hrun : L.mem s2 (stA (L.curW s)) = sched.TS_RESTART ∨ L.mem s2 (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [I.st]; exact Ent.run
  have hK : SchedOK (L := L) s2 (L.curW s) := by
    have h0 := SchedOK.of_sw I.F (by rw [hct]; exact Hf.sc) (by rw [hct]; exact Hf.nr)
    rwa [hct] at h0
  have hL : Slot8 K.toKLayout := fun q hq' => ⟨PE.lay.slot8 q hq', PE.lay.slotf q hq'⟩
  have ag : ∀ b, SlotW K.toKLayout b → Aligned b → L.mem s2 b = L.mem s b := fun b ⟨q, hq', hbq⟩ hb =>
    PE.slot_keep w0 hq' hbq hb
  have kP : ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem s2 b = L.mem s b := fun b hb hsl => ag b hsl.w hb
  obtain ⟨cp, cr, cg, cgb, dest, fp, rt, asid, va, e, Cw, hcs, hlk, hdc, ⟨hA0, he, -, -⟩, hC, hcl, hWk, hd, -, -,
    hpv, hnx⟩ := E
  rw [cap_agree hL hsK ag, hcs] at hcap
  cases ok_inj_ff hcap
  rw [decode_cnode_eq ar] at hy
  by_cases hlen : length < 2#u64
  · -- `TruncatedMessage`: the reply's error words
    rw [cnode_decode_trunc ar st hlen] at hy
    cases ok_inj_ff hy
    simp only at hz
    unfold invRep at hz
    obtain ⟨q0, eq0, hz⟩ := bind_eq_ok hz
    cases ok_inj_ff hz
    obtain ⟨s6, es6, e6⟩ := bind_eq_ok eq0
    cases ok_inj_ff e6
    have O : UsrOK (L := L) K.toKLayout s2 (L.curW s) := by
      refine ⟨fun o ho => ?_, fun k h1 h2 => PE.tcb_notUser (PE.hT _ PE.cT) h1 h2, ?_⟩
      · rw [I.cp, nodeAt_of_ksb I.k]; exact PE.node_notUser ho
      · rw [← hct, I.F.i]; exact PE.sc_notUser (PE.hSc _ PE.cscS) I.F.q.2.2.2.1
    have tk : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 → k.val ≠ 528 →
        L.mem s2 (core.num.U64.wrapping_add (L.curW s) k) = L.mem s (core.num.U64.wrapping_add (L.curW s) k) :=
      fun k h1 h2 h3 => w0.2.2 _ (field_aligned PE.tA h1 h2) (preW_tcb PE.tA PE.np PE.cT h1 h3)
    have hlb := lookup_buf_keep (st := st) PE.tA true tk
    have kr := reply_error_ku8 hK O (KeepU.of_keepA (KeepA.refl ha2 hrun))
      (fun b eb hne i hi => hE.2.2.2.2.2.2.2 b (by rw [← hlb]; exact eb) hne i hi) es6
    refine Or.inl fun b hb hsl => ?_
    rw [kr.mem hb (fun ht' => nT b ht' hsl) (fun hu' => IoPre.user_nsl PE hu'.2 hsl), kP b hb hsl]
  -- the target lookup at the post-prefix state
  have rk : ∀ r : U64, r.val < 384 → r.val ≠ 34 →
      L.mem s2 (regA (L.curW s) r) = L.mem s (regA (L.curW s) r) := fun r h1 h2 => by
    have e1 := reg_keepK (st := st) PE.tA (r := r) h1 h2 fun k k1 k2 k3 =>
      w0.2.2 _ (field_aligned PE.tA k1 k2) (preW_tcb PE.tA PE.np PE.cT k1 k3)
    rw [reg_ok, reg_ok] at e1; exact ok_inj_ff e1
  have hlk2 : cspace.lookup_target_slot st s2 (.CNode cp cr cg cgb) (L.mem s2 (regA (L.curW s) layout.reg.X2))
      (L.mem s2 (regA (L.curW s) layout.reg.X3)) = ok (.Ok dest) := by
    rw [rk _ (by simp [layout.reg.X2]) (by simp [layout.reg.X2]), rk _ (by simp [layout.reg.X3])
      (by simp [layout.reg.X3])]
    unfold cspace.lookup_target_slot cspace.lookup_slot_for_cnode_op at hlk ⊢
    simp only [bind_ok, ↓reduceIte] at hlk ⊢
    by_cases g1 : L.mem s (regA (L.curW s) layout.reg.X3) < 1#u64
    · rw [if_pos g1] at hlk; simp at hlk
    rw [if_neg g1] at hlk ⊢
    by_cases g2 : L.mem s (regA (L.curW s) layout.reg.X3) > cspace.WORD_BITS
    · rw [if_pos g2] at hlk; simp at hlk
    rw [if_neg g2] at hlk ⊢
    unfold cspace.resolve_address_bits at hlk ⊢
    obtain ⟨res, eres, hres⟩ := bind_eq_ok hlk
    rw [rab_loop_congr2 st Cw (fun q r hq m hm x => cap_agree hL (hWk q r m x hq hm).1 ag) hcl 66 _ _ 65#u64 res
      (by simp) (fun _ _ _ _ e' => by cases e'; exact hC) eres, bind_ok]
    exact hres
  have hdc2 : obj.Slot.cap st dest s2 = ok (.Frame fp .Small rt false true false asid va) := by
    rw [cap_agree hL hd ag]; exact hdc
  have hpv2 : L.mem s2 (core.num.U64.wrapping_add dest layout.cte.PREV) ≠ 0#u64 →
      L.mem s2 (core.num.U64.wrapping_add dest layout.cte.PREV) ∈ K.toKLayout.slots := by
    rw [ag _ (slotW_of hL hd (by simp [layout.cte.PREV])) (slot_al hL hd (by simp [layout.cte.PREV])
      (by simp [layout.cte.PREV]))]
    exact fun h0 => (hpv h0).1
  have hnx2 : ∀ nx, obj.Slot.next st dest s2 = ok nx → nx ≠ 0#u64 → nx ∈ K.toKLayout.slots := fun nx e1 h0 =>
    (hnx nx (by rw [← next_agree hL hd ag]; exact e1) h0).1
  -- the leaf
  have hVe : VsW K.toKLayout e := leafVsWT hV hag he
  have ne : ¬ SlotWd K.toKLayout e := fun h' => PE.vs_notSlot hVe h'.w
  have hu3 : ∀ x3, sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART = ok x3 → ∀ a' : A,
      vspace.unmap_page st ar x3 a' .Small asid va fp = unmapLeaf st ar x3 a' e asid va fp (unmapHi st s asid) := by
    intro x3 hs3 a'
    have K3 := (KeepA.refl ha2 hrun).sts hK (Or.inl rfl) hs3
    refine unmap_pte ar (fun b hb => ?_) ?_ (vsRdT hV hag hc asid va) he a'
    · rw [L.read_eq, L.read_eq, K3.mem hb.1 (PE.vs_notIoTW hb), w0.2.2 b hb.1 (PE.vs_notPreW hb)]
    · rw [L.ks_base_eq, L.ks_base_eq, K3.1.1, w0.1]
  have O' : SlotOKX (L := L) K.toKLayout (fun b => b = e) s2 (L.curW s) := by
    have hX : ∀ b, (fun b => b = e) b → VsW K.toKLayout b := fun b hb => by subst hb; exact hVe
    refine ⟨fun o ho => ?_, fun k h1 h2 => PE.tcb_notSlotX hX (PE.hT _ PE.cT) h1 h2, ?_⟩
    · rw [I.cp, nodeAt_of_ksb I.k]; exact PE.node_notSlotX hX ho
    · rw [← hct, I.F.i]; exact PE.sc_notSlotX hX (PE.hSc _ PE.cscS) I.F.q.2.2.2.1
  obtain ⟨hy1, kx⟩ := cnDelP_keep ar hK O' ha2 hrun hL hlen hlk2 hd hdc2 hA0 hu3 rfl
    (PE.vs_notSlot hVe) hVe.1 hpv2 hnx2 hy
  -- the decode: the restart, `unmap_page`, `empty_slot`
  unfold cnode.decode at hy
  rw [if_neg lblD1, if_neg lblD2, if_neg hlen, cur_thread_ok, hct] at hy
  simp only [bind_ok] at hy
  rw [sarg0_reg, sarg1_reg, reg_ok, reg_ok] at hy
  simp only [bind_ok] at hy
  rw [hlk2] at hy
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lblD3, lblD4, ↓reduceIte] at hy
  obtain ⟨s3, hs3, hy⟩ := bind_eq_ok hy
  have K3 := (KeepA.refl ha2 hrun).sts hK (Or.inl rfl) hs3
  have k3 : ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem s3 b = L.mem s b := fun b hb hsl =>
    (K3.mem hb fun ht' => nT b ht' hsl).trans (kP b hb hsl)
  have hc3 : obj.Slot.cap st dest s3 = ok (.Frame fp .Small rt false true false asid va) := by
    rw [cap_agree hL hd (fun b hs hb => (k3 b hb (hS.wd hs)).trans (ag b hs hb).symm)]; exact hdc2
  obtain ⟨x1, a2, hu1, hes⟩ := del_runSt hc3 hA0 hy
  rw [hu3 s3 hs3] at hu1
  have k1 : ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem x1 b = L.mem s b := fun b hb hsl => by
    rcases unmapLeaf_st ar hu1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact k3 b hb hsl
    · rw [mem_wr_ne' hVe.1 hb (fun h' => ne (h' ▸ hsl))]; exact k3 b hb hsl
  -- the reply
  have Fx := kx.sched hK O'
  obtain ⟨r, y2, a3⟩ := y
  simp only at hy1 hz kx Fx hes
  subst hy1
  obtain ⟨-, kz⟩ := invRep_ok_ku8 (K := { K.toKLayout with user := ∅ }) Fx ⟨fun _ _ hu' => hu'.2,
    fun _ _ _ hu' => hu'.2, fun hu' => hu'.2⟩ (KeepU.of_keepA (KeepA.refl kx.2.1 kx.2.2)) hz
  exact Or.inr ⟨cp, cr, cg, cgb, dest, x1, y2, a2, a3, hcs, hlk, hd, k1, hes, fun b hb hsl =>
    kz.mem hb (fun ht' => nT b ht' hsl) (fun hu' => hu'.2)⟩

/-- (P2-Sync gen 4) **The Delete-with-PTE decode block's slot words** (module docstring; gen 32's `del_blkMdb` proof
with the conclusion stated on the slot words). -/
theorem del_blkSl (hA : P0.ArchTotal ar) (hS : SlotLayK K.toKLayout) {s : S} {a : A}
    (hE : PrePA st Cs Ω Sg Ac Locks p K μ s) (hW : IoWr st (NSl K.toKLayout) K.heap.scBits s)
    {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (emi : msg.msg_info st s (L.curW s) = ok info) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) : DelSl st ar K.toKLayout p s z.1 :=
  del_blkSlL hA hS hE.toL hW emi C hcap hy hz

/-- (P2-Sync gen 5) **`FinOK` of the Delete-with-PTE decode block on the store guarded to the non-slot words** at a
`PrePAL` state (`del_blkMdb`'s first half). -/
theorem del_blkFinL (hA : P0.ArchTotal ar) {s : S} {a : A}
    (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) (hW : IoWr st (NSl K.toKLayout) K.heap.scBits s)
    {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (emi : msg.msg_info st s (L.curW s) = ok info) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) :
    z.2.2 = .Ok () ∧ FinOK (L := L) (guard st (IoRSR st K.toKLayout Locks s) (NSl K.toKLayout))
      (IoRSR st K.toKLayout Locks s) (NSl K.toKLayout) ar s z.1 z.2.1 := by
  have hq := hE.2.1
  have PE := hq.1.1.1
  have nSt : NSl K.toKLayout (stA (L.curW s)) := ⟨(PE.stw (Locks := Locks)).2.1,
    (io_narNS PE).curW _ (by rw [st_val]; omega) (by rw [st_val]; omega) (by rw [st_val]; omega)⟩
  have hy' := hy
  rw [(hq.1.2.2.1 (L.curW s) info (cur_thread_ok s) emi).1] at hy'
  obtain ⟨Pp, Tb, Lv, m1, hV, h0T, hc, hag⟩ := hE.agT
  have E := delEntP_ofL hE
  have hsK : p.slot ∈ K.toKLayout.slots := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := del_coreP hq; exact h
  by_cases hlen : length < 2#u64
  · obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcs, -⟩ := E
    exact truncFinR (gS := guard st (IoRSR st K.toKLayout Locks s) (NSl K.toKLayout)) hA PE hW (SWr.of_W nSt)
      hcs hsK hE.2.2.2.2.2.2.2 C hcap hlen hy' hz
  · exact delFinR (gS := guard st (IoRSR st K.toKLayout Locks s) (NSl K.toKLayout)) hA PE hW nSt E hsK hlen
      (fun _ _ _ asid va _ _ _ => ⟨spe_ne0T hV hag h0T asid va, vsRdT hV hag hc asid va⟩)
      (fun _ _ _ he => leafVsWT hV hag he) C hcap hy' hz

/-- **The Delete-with-PTE decode block keeps `MdbS`** (module docstring), with `FinOK` on the store guarded to the
non-slot words (P2-Sync gen 4: the slot words from `del_blkSl`, then `cdt.empty_slot.mdbO`). -/
theorem del_blkMdb (hA : P0.ArchTotal ar) {T0 Ω0 Sg0 : Set U64} (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots)
    (hS : SlotLayK K.toKLayout) {s : S} {a : A}
    (hE : PrePA st Cs Ω Sg Ac Locks p K μ s) (hW : IoWr st (NSl K.toKLayout) K.heap.scBits s)
    {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (emi : msg.msg_info st s (L.curW s) = ok info) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) :
    (z.2.2 = .Ok () ∧ FinOK (L := L) (guard st (IoRSR st K.toKLayout Locks s) (NSl K.toKLayout))
      (IoRSR st K.toKLayout Locks s) (NSl K.toKLayout) ar s z.1 z.2.1) ∧
      (W7.R.ST.MdbS st K.toKLayout.slots s → W7.R.ST.MdbS st K.toKLayout.slots z.1) := by
  refine ⟨?_, fun hM => ?_⟩
  · exact del_blkFinL hA hE.toL hW emi C hcap hy hz
  rcases del_blkSl hA hS hE hW emi C hcap hy hz with k | ⟨cp, cr, cg, cgb, dest, x1, y1, a2, a3, -, -, hd, k1, hes, k2⟩
  · exact W7.R.ST.MdbS.keep hM (osKeep_of_words hS k)
  obtain ⟨G, hM1, hRO, hKd, hN, hCl⟩ := W7.R.ST.MdbS.keep hM (osKeep_of_words hS k1)
  have hMy : W7.R.ST.MdbS st K.toKLayout.slots y1 := post_of_ok (W7.R.ST.cdt.empty_slot.mdbO
    (cl := .Null) (Pw := fun _ => False) hO hM1 hRO hKd hN hCl hd (fun _ h' => h'.elim)
    fun s7 a7 _ => by rw [W7.R.ST.pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)) hes
  exact W7.R.ST.MdbS.keep hMy (osKeep_of_words hS k2)

/-- (P2-Sync gen 4) **An accepted Delete-with-PTE run's slot words** are those of its decode block's end
(`inv_accSl` at `del_blkSlL`; P2-Sync gen 5: at `PrePAL`). -/
theorem del_accSlL (hA : P0.ArchTotal ar)
    (hS : SlotLayK K.toKLayout) {number : I64} {s s' : S} {a a' : A} (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    ∃ z1, DelSl st ar K.toKLayout p s z1 ∧ ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem s' b = L.mem z1 b :=
  inv_accSl hA hE.2.1.1.1.1 (fun o h1 h2 => (hE.2.1.1.1.1.ndR (Locks := Locks) o h1 h2).1)
    (fun hW _ _ _ _ _ _ _ _ _ _ emi C hcap hy hz => ⟨del_blkFinL hA hE hW emi C hcap hy hz,
      del_blkSlL hA hS hE hW emi C hcap hy hz⟩) h

/-- (P2-Sync gen 4) **An accepted Delete-with-PTE run's slot words** are those of its decode block's end
(`inv_accSl` at `del_blkSl`). -/
theorem del_accSl (hA : P0.ArchTotal ar) {T0 Ω0 Sg0 : Set U64} (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots)
    (hS : SlotLayK K.toKLayout) {number : I64} {s s' : S} {a a' : A} (hE : PrePA st Cs Ω Sg Ac Locks p K μ s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    ∃ z1, DelSl st ar K.toKLayout p s z1 ∧ ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem s' b = L.mem z1 b :=
  del_accSlL hA hS hE.toL h

/-- **An accepted Delete-with-PTE run keeps `MdbS`** (`inv_accMdbG` at `del_blkMdb`). -/
theorem del_accMdb (hA : P0.ArchTotal ar) {T0 Ω0 Sg0 : Set U64} (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots)
    (hS : SlotLayK K.toKLayout) {number : I64} {s s' : S} {a a' : A} (hE : PrePA st Cs Ω Sg Ac Locks p K μ s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a'))
    (hM : W7.R.ST.MdbS st K.toKLayout.slots s) : W7.R.ST.MdbS st K.toKLayout.slots s' :=
  inv_accMdbG hA hS hE.2.1.1.1.1 (fun o h1 h2 => (hE.2.1.1.1.1.ndR (Locks := Locks) o h1 h2).1)
    (fun hW _ _ _ _ _ _ _ _ _ _ emi C hcap hy hz => del_blkMdb hA hO hS hE hW emi C hcap hy hz) h hM

end del

/-! ## The slot-set facts at an epoch -/

section ep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (gen 32) **P1's slot-set facts at an epoch layout** (`EntryInvA.os` at the epoch's typing state): the state-free
`OSOK` that `pmSlotP_mdb` / `delSlotP_mdb` take. -/
theorem EpochA.osok {K : OwnMapV.KLayoutV} {e : U64 → U64} (h : EpochA st K e) :
    ∃ T Ω Sg : Set U64, W7.R.ST.OSOK T Ω Sg K.toKLayout.slots := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, E, -⟩ := h
  exact ⟨_, _, _, E.os⟩

theorem EpochAP.osok {K : KLayoutP} {e : U64 → U64} (h : EpochAP st K e) :
    ∃ T Ω Sg : Set U64, W7.R.ST.OSOK T Ω Sg K.toKLayout.slots :=
  EpochA.osok h.1

end ep

/-! ## The Delete-with-PTE slot -/

section slot
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The Delete-with-PTE slot of `fl4LocPB` keeps `MdbS`** (module docstring; `hO` is P1's state-free slot-set
fact). -/
theorem delSlotP_mdb (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout)
    {T0 Ω0 Sg0 : Set U64} (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots) :
    MdbKeepP K.toKLayout.slots
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K m hK) := by
  show MdbKeepP K.toKLayout.slots (delSlotP st ar hA hm i K m hK)
  unfold delSlotP
  by_cases h : DelPremP st i K m
  · rw [dif_pos h]
    refine LocalPath.mdbOfAcc _ K.toKLayout hS (inv_noZero i.number i.p) ?_ ?_
    · intro s x hp hx
      have hp' : PrePA st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m s := hp
      have N := io_narNS hp'.2.1.1.1.1
      rcases hx with rfl | rfl | rfl
      · exact (N.reg hp'.2.1.1.1.1.tA (by simp [layout.reg.FAULT_IP])).2
      · exact (N.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2
      · exact (N.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2
    · intro s a r hp hr hac hM
      obtain ⟨b, s', a'⟩ := r
      change b = true at hac
      subst hac
      change syscall.handle_invocation_local st ar s a i.number i.p = ok (true, s', a') at hr
      change W7.R.ST.MdbS st _ s at hM
      change W7.R.ST.MdbS st _ s'
      exact del_accMdb hA hO hS hp hr hM
  · rw [dif_neg h]
    intro s a r hp
    exact hp.elim

end slot

end

end Fl4ProofsA64.P2.E2EVA
