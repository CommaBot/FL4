import Fl4ProofsA64.P3.S1aMainSeg4
import Fl4ProofsA64.P3.S1aMainCfgStep
import Fl4ProofsA64.P3.S1aMainCfgPlace

/-!
P3 (aarch64, W36 slot 2): **steps 4 and 5 of the main line from `MainInv`** (**`main_step45`**): `main_step4`, then the
user step and the `TCBConfigure` entry. The step-5 premises are the step-3 facts of `MainInv`, carried over step 4 by
its write set.

Premises: [P] `hP`, `hclk` (`ClockStill` at the step-3 exit state); [W] `hbud` (`BudArchOK`); [g] `UsrApart` and `SspWOS` (user
words apart); the two cap encodings
`hE0`/`hE1`; step-3 exit facts not in `MainInv`: `RunCtx`, `SysPlace` (any `extra slot`), `ib ≠ 0`, `t ≠ 0`, `mcp ≤ 255`.
The conclusion ends with `SysPlace` at the step-5 exit (same `extra gslot` as `hSP`, `cfg_place_next`). The premises are not shown satisfiable together **[V?]**. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- The extra-cap words of step 5: CNode (slot 2), VSpace (slot 3), buffer (slot 0, Null). Same addresses as `bl4`. -/
def bl5 (ib : U64) : List (U64 × U64) := [(wa ib 976#u64, 2#u64), (wa ib 984#u64, 3#u64), (wa ib 992#u64, 0#u64)]

/-- The registers of step 5. -/
def rl5 : List (U64 × U64) :=
  [(layout.reg.CAP, 1001#u64), (layout.reg.X1, 20867#u64), (layout.reg.X2, 0#u64), (layout.reg.X3, 0#u64), (layout.reg.X4, 0#u64)]

theorem rl5_lt : ∀ q ∈ rl5, q.1.val < 37 := by
  intro q hq
  simp only [rl5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp [layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4]

theorem rl5_nodup : (rl5.map Prod.fst).Nodup := by
  simp [rl5, layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4]

theorem bl5_addr {ib : U64} {q : U64 × U64} (h : q ∈ bl5 ib) : ∃ q' ∈ bl4 ib, q'.1 = q.1 := by
  simp only [bl5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨(wa ib 976#u64, 1#u64), by simp [bl4], rfl⟩
  · exact ⟨(wa ib 984#u64, 1000#u64), by simp [bl4], rfl⟩
  · exact ⟨(wa ib 992#u64, 0#u64), by simp [bl4], rfl⟩

/-- A word the user step of step 5 does not write. -/
theorem notUsrAW5 {r ib a : U64} (hT : TcbAddr r) (hb : ∀ q ∈ bl4 ib, q.1 ≠ a)
    (ha : a.val < r.val + 256 ∨ r.val + 552 ≤ a.val) : ¬ UsrAW (bl5 ib) rl5 r a := by
  rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩ | e)
  · obtain ⟨q', hq', e'⟩ := bl5_addr hq
    exact hb q' hq' (e'.trans e)
  · have h37 := rl5_lt q hq
    have := Endp.regA_val hT (i := q.1) h37
    have := congrArg UScalar.val e
    omega
  · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
    have := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
    have := congrArg UScalar.val e
    omega

set_option maxHeartbeats 4000000 in
/-- **[g] The user words are apart** (module docstring): the buffer words are in a user page and off every region the
steps read, and the words of the two user steps are off every `OS` slot. -/
structure UsrApart (g1 : S1aG BS) (p : MainP) (y : BS) (ib mcp : U64) : Prop where
  page : UsrPage g1 y (bl4 ib)
  off : ∀ q ∈ bl4 ib, BufOff p y q.1
  os : ∀ b, UsrAW (bl4 ib) (rl4 mcp) p.r b ∨ UsrAW (bl5 ib) rl5 p.r b →
    ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32)

/-- **[g] The step-4 system call writes off every `OS` slot.** This is not a fact about user pages: it says the words
the step-4 `TCBSetSchedParams` writes (the SC words of `SspW`) are not in any `OS` slot. It is to be derived from the
exit chain (the SC words are not `OS` slots); it is **not derived yet**, and, like `UsrApart`, it must be discharged
before the segment enters a PR. -/
structure SspWOS (g1 : S1aG BS) (p : MainP) (y : BS) (ib mcp : U64) : Prop where
  os : ∀ b, SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b →
    ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32)

/-- **The write set of the step-5 `syscall`, stated on the exit state `y` of step 3**: the shape of `CfgTW`, with the
two CDT successors read at the main line's root slots 2 and 3 replaced by their values (`p.r`, `p.r + 32`), and the
scheduler words taken at `y` (steps 4 and 5 keep `ksb` and `cpu`). No intermediate state appears. -/
def Cfg5W (p : MainP) (y : BS) (b : U64) : Prop :=
  (b = stA p.r ∨ ((InsFoot (slotIdx p.t layout.tcb.SLOT_CTABLE) (mainSlot p.cn 2#u64) p.r b ∨
      InsFoot (slotIdx p.t layout.tcb.SLOT_VTABLE) (mainSlot p.cn 3#u64) (wa p.r 32#u64) b) ∨ b = wa p.t 3512#u64)) ∨
    SchedResW y b

/-- **Steps 4 and 5 of the main line** (module docstring). -/
theorem main_step45 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} {g g1 : S1aG BS} {s y : BS} (p : MainP) {ib mcp w0 w1 v0 v1 : U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (R : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y) (inv : MainInv g1.H p y) (e3 : p.AtExit3)
    (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa) (a : WA) (hclk : ClockStill (st := bst) AR1 a y)
    (hbud : BudArchOK a y (fun mb => mb.val ≤ p.hA.val))
    (hib : ib ≠ 0#u64) (ht0 : p.t ≠ 0#u64) (hmcp : mcp.val ≤ 255)
    (hSP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra gslot)
    (U : UsrApart g1 p y ib mcp) (V : SspWOS g1 p y ib mcp)
    (hE0 : capability.Cap.encode (.CNode p.cp p.crg p.cg p.cd) = ok (w0, w1))
    (hE1 : capability.Cap.encode (.Pml4 p.vq true p.vm) = ok (v0, v1)) :
    ∃ y' : BS,
      S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y' ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y' ∧
      RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y' ∧
      bL.mem y' (wa p.t 3440#u64) = mcp ∧ bL.mem y' (prioA p.t) = 255#u64 ∧ bL.mem y' (scA p.t) = p.sc ∧
      bL.mem y' (scTcbA p.sc) = p.t ∧ bL.mem y' (stA p.t) = sched.TS_INACTIVE ∧
      (bL.mem y' (slotIdx p.t layout.tcb.SLOT_CTABLE) = w0 ∧ bL.mem y' (wa (slotIdx p.t layout.tcb.SLOT_CTABLE) 8#u64) = w1 ∧
        bL.mem y' (wa (slotIdx p.t layout.tcb.SLOT_CTABLE) 16#u64) = mainSlot p.cn 2#u64) ∧
      (bL.mem y' (slotIdx p.t layout.tcb.SLOT_VTABLE) = v0 ∧ bL.mem y' (wa (slotIdx p.t layout.tcb.SLOT_VTABLE) 8#u64) = v1 ∧
        bL.mem y' (wa (slotIdx p.t layout.tcb.SLOT_VTABLE) 16#u64) = mainSlot p.cn 3#u64) ∧
      bL.mem y' (wa p.t 3512#u64) = 0#u64 ∧
      bL.mem y' (bL.nodeAt y (bL.cpu y) layout.node.CONSUMED) = 0#u64 ∧
      WritesIn bst y y' (fun b => (UsrAW (bl4 ib) (rl4 mcp) p.r b ∨
          SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b) ∨
        (UsrAW (bl5 ib) rl5 p.r b ∨ Cfg5W p y b)) ∧
      ∃ (y4 : BS) (a4 a5 : WA), syscall.syscall bst AR1 (usrS4 p.r y (bl4 ib) (rl4 mcp)) a fl4_abi.syscall.SysSend false = ok (false, y4, a4) ∧
        syscall.syscall bst AR1 (usrS4 p.r y4 (bl5 ib) rl5) a fl4_abi.syscall.SysSend false = ok (false, y', a5) ∧
        SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y' extra gslot := by
  have hUP := U.page
  have hbo := U.off
  have hAp : ∀ b, UsrAW (bl4 ib) (rl4 mcp) p.r b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) :=
    fun b h => U.os b (Or.inl h)
  have hAp5 : ∀ b, UsrAW (bl5 ib) rl5 p.r b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) :=
    fun b h => U.os b (Or.inr h)
  have hOS4 : ∀ b, SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b →
      ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := fun b h => V.os b h
  obtain ⟨eMcp, eSc, eScTcb, eS0a, eS0b, eS1a, eS1b, eNxCn, eNxVs, eState, eInq, eQ255⟩ := id e3
  have hclk' : ∃ a1, AR1.now a = ok (p.now, a1) := by
    obtain ⟨a1, hn⟩ := hclk
    exact ⟨a1, by rw [← inv.curTime]; exact hn⟩
  have hbud' : ∀ a1 mb, AR1.now a = ok (p.now, a1) → sporadic.min_budget AR1 a1 = ok mb → mb.val ≤ p.hA.val :=
    fun a1 mb hn hm => hbud a1 (by rw [← inv.curTime] at hn; exact hn) mb hm
  have hra : Aligned (raA p.rsc p.hi) ∧ (∀ q ∈ bl4 ib, q.1 ≠ raA p.rsc p.hi) ∧
      (∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ raA p.rsc p.hi) := by
    have h := raHead_in inv
    refine ⟨h.1, fun q hq e => ?_, fun o ho e => ?_⟩
    · have := (hbo q hq).rsc; rw [e] at this; omega
    · have := inv.dRsc.nSc o ho; rw [e] at this; omega
  have hrAB : (raA p.rsc p.hi).val < p.r.val + 256 ∨ p.r.val + 552 ≤ (raA p.rsc p.hi).val := by
    have h := raHead_in inv
    have := inv.dRsc.scR
    omega
  obtain ⟨y4, prev4, exit4, R4y, w4, q1, q2, q3, q4, q5, q6, a4, hsys4⟩ := main_step4 p prev exit R inv e3 hP a hclk hbud hib ht0 hmcp
    hSP hUP hbo hAp
  have M := inv.dRsc
  have hr := M.tr
  have ht := M.tt
  have hrf := hr.fits
  have htf := ht.fits
  have hr12 := hr.align
  have ht12 := ht.align
  have fsc := inv.dSc.scFit
  have frsc := M.scFit
  have fcn := M.cnFit
  have hrl := rl5_lt
  generalize ex4 : rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r = x4 at w4 hOS4 ⊢
  have hk4 : bL.ksb y4 = bL.ksb y := w4.1
  have hc4 : bL.cpu y4 = bL.cpu y := w4.2.1
  have hx4k : bL.ksb x4 = bL.ksb y ∧ bL.cpu x4 = bL.cpu y := by
    have w := ex4 ▸ usr_writes hr (fun q hq => by
      obtain ⟨ptr, sl, size, rights, f1, f2, f3, f4, bits, hpg, hsl, hcp, hbits, hb, hw⟩ := hUP.ex
      exact (hw q hq).2.1) (rl4_lt mcp) y
    exact ⟨w.1, w.2.1⟩
  have hnX : ∀ o : U64, bL.nodeAt (sspX x4 p.r p.t p.sc mcp) (bL.cpu (sspX x4 p.r p.t p.sc mcp)) o =
      bL.nodeAt y (bL.cpu y) o := fun o => by
    have hk : bL.ksb (sspX x4 p.r p.t p.sc mcp) = bL.ksb y := by
      unfold sspX; simp only [LawfulStore.ksb_wr]; exact hx4k.1
    have hc : bL.cpu (sspX x4 p.r p.t p.sc mcp) = bL.cpu y := by
      unfold sspX; simp only [LawfulStore.cpu_wr]; exact hx4k.2
    rw [hc, nodeAt_of_ksb hk]
  -- words step 4 does not write
  have k4 : ∀ b : U64, Aligned b → (∀ q ∈ bl4 ib, q.1 ≠ b) → (b.val < p.r.val + 256 ∨ p.r.val + 552 ≤ b.val) →
      b ≠ stA p.r → b ≠ wa p.t 3440#u64 → b ≠ prioA p.t → b ≠ scA p.t → b ≠ scTcbA p.sc →
      (∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ b) → bL.mem y4 b = bL.mem y b :=
    fun b ab h1 h2 n1 n2 n3 n4 n5 n6 => w4.2.2 b ab (by
      rintro (h | h)
      · exact notUsrAW4 hr h1 h2 h
      · rcases h with (h | h | h | h | h) | h
        · exact n1 h
        · exact n2 h
        · exact n3 h
        · exact n4 h
        · exact n5 h
        · have := h
          unfold SchedResW LawfulStore.nodeA at this
          simp only [hnX] at this
          rcases this with h | h | h | h | h <;>
            exact n6 _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
              layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) h.symm)
  have ne : ∀ u v : U64, u.val ≠ v.val → u ≠ v := fun u v h e => h (congrArg UScalar.val e)
  have eS : (stA p.r).val = p.r.val + 3328 := by rw [stA_eq]; exact waL _ _ 3328 (by simp) (by omega)
  have e1 : (wa p.t 3440#u64).val = p.t.val + 3440 := waL _ _ 3440 (by simp) (by omega)
  have e2 : (prioA p.t).val = p.t.val + 3448 := prioA_val ht
  have e3 : (scA p.t).val = p.t.val + 3464 := vScA ht
  have e4 : (scTcbA p.sc).val = p.sc.val + 24 := waL _ _ 24 (by simp [layout.sc.TCB]) (by omega)
  have tr := M.trne
  have scT := inv.dSc.scT
  have scR := inv.dSc.scR
  have al : ∀ (u : U64) (K' : U64), u.val % 8 = 0 → K'.val % 8 = 0 → u.val + K'.val < 2 ^ 64 → Aligned (wa u K') :=
    fun u K' hu hk' hf => by unfold Aligned; rw [waV hf]; omega
  -- a word of `t` below the written TCB fields, of the CNode, or of the root SC
  have kt : ∀ b : U64, Aligned b → p.t.val ≤ b.val → b.val < p.t.val + 3440 → bL.mem y4 b = bL.mem y b := fun b ab h1 h2 => by
    refine k4 b ab (fun q hq e => ?_) (by omega) (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega))
      (ne _ _ (by omega)) (ne _ _ (by omega)) (fun o ho => ne _ _ ?_)
    · have := (hbo q hq).t; rw [e] at this; omega
    · have := M.nT o ho; omega
  have kt' : ∀ b : U64, Aligned b → p.t.val + 3480 ≤ b.val → b.val < p.t.val + 4096 → bL.mem y4 b = bL.mem y b := fun b ab h1 h2 => by
    refine k4 b ab (fun q hq e => ?_) (by omega) (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega))
      (ne _ _ (by omega)) (ne _ _ (by omega)) (fun o ho => ne _ _ ?_)
    · have := (hbo q hq).t; rw [e] at this; omega
    · have := M.nT o ho; omega
  have kc : ∀ b : U64, Aligned b → p.cn.val ≤ b.val → b.val < p.cn.val + 2 ^ 18 → bL.mem y4 b = bL.mem y b := fun b ab h1 h2 => by
    have cT := M.cnT
    have cR := M.cnR
    have cS := inv.dSc.cnSc
    refine k4 b ab (fun q hq e => ?_) (by omega) (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega))
      (ne _ _ (by omega)) (ne _ _ (by omega)) (fun o ho => ne _ _ ?_)
    · have := (hbo q hq).cn; rw [e] at this; omega
    · have := M.nCn o ho; omega
  have kr : ∀ b : U64, Aligned b → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 → bL.mem y4 b = bL.mem y b := fun b ab h1 h2 => by
    have rT := M.scT
    have rR := M.scR
    have ds := inv.dScs
    refine k4 b ab (fun q hq e => ?_) (by omega) (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega))
      (ne _ _ (by omega)) (ne _ _ (by omega)) (fun o ho => ne _ _ ?_)
    · have := (hbo q hq).rsc; rw [e] at this; omega
    · have := M.nSc o ho; omega
  have kra : bL.mem y4 (raA p.rsc p.hi) = bL.mem y (raA p.rsc p.hi) := by
    have h := raHead_in inv
    have rR := M.scR
    have rT := M.scT
    have ds := inv.dScs
    exact k4 _ hra.1 hra.2.1 hrAB (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega))
      (ne _ _ (by omega)) hra.2.2
  -- the user step and the entry state of step 5
  have hW4 : ∀ b, UsrAW (bl4 ib) (rl4 mcp) p.r b ∨ SspW x4 p.r p.t p.sc mcp b →
      ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := fun b h => h.elim (hAp b) (hOS4 b)
  have hSP4 : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y4 extra gslot := sysPlace_noOS hSP w4 hW4
  have kO : OSKeep bst g1.OS y y4 := OSKeep.ofApart hSP.os w4 (fun b h z hz => hW4 b h z hz)
  obtain ⟨ptr, sl, size, rights, f1, f2, f3, f4, bits, hpg, hsl, hcp, hbits, hb, hw⟩ := hUP.ex
  have hal5 : ∀ q ∈ bl5 ib, Aligned q.1 := fun q hq => by
    obtain ⟨q', hq', e⟩ := bl5_addr hq
    exact e ▸ (hw q' hq').2.1
  have hUP5 : UsrPage g1 y4 (bl5 ib) := by
    refine ⟨⟨ptr, sl, size, rights, f1, f2, f3, f4, bits, hpg, hsl, ?_, hbits, hb, fun q hq => ?_⟩⟩
    · rw [← hcp]; unfold capA; rw [(kO sl hsl).1, (kO sl hsl).2.1]
    · obtain ⟨q', hq', e⟩ := bl5_addr hq
      exact e ▸ hw q' hq'
  have hF : ∀ q ∈ bl5 ib, ¬ RcFoot bst p.r y4 q.1 := fun q hq h => by
    obtain ⟨q', hq', e⟩ := bl5_addr hq
    have o := hbo q' hq'
    rcases RcFoot.val hr h with ⟨K', hK', e'⟩ | ⟨i, hi, e'⟩
    · have := o.r; rw [e] at this; omega
    · rw [hc4, nodeAt_of_ksb hk4] at e'
      exact o.node i hi (e'.symm.trans e.symm)
  have hTP : TcbPlaced g1.H.tcbs := by
    obtain ⟨Q, R0, h⟩ := sqi_of_exit exit4
    exact h.tcbs
  have R5 : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib (usrS4 p.r y4 (bl5 ib) rl5) := (R4y.usrBuf hal5 hF).usrReg hTP hrl
  have hx : rcPre (usrS4 p.r y4 (bl5 ib) rl5) p.r =
      bL.wr (usrS4 p.r y4 (bl5 ib) rl5) (Endp.regA p.r layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem (usrS4 p.r y4 (bl5 ib) rl5) (regWA p.r layout.reg.NEXT_IP)) 4#u64) := rfl
  generalize ex : rcPre (usrS4 p.r y4 (bl5 ib) rl5) p.r = x at hx ⊢
  have wU : WritesIn bst y4 x (UsrAW (bl5 ib) rl5 p.r) := ex ▸ usr_writes hr hal5 hrl y4
  have hk : bL.ksb x = bL.ksb y := wU.1.trans hk4
  have hc : bL.cpu x = bL.cpu y := wU.2.1.trans hc4
  have R1 : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib x := hx ▸ R5.wrFip _
  have Mx : MainDisj bst x p.r p.t p.rsc p.cn := M.node_congr hk hc
  have kx : ∀ b : U64, Aligned b → (∀ q ∈ bl4 ib, q.1 ≠ b) → (b.val < p.r.val + 256 ∨ p.r.val + 552 ≤ b.val) →
      bL.mem x b = bL.mem y4 b := fun b ab h1 h2 => wU.2.2 b ab (notUsrAW5 hr h1 h2)
  have xt : ∀ b : U64, Aligned b → p.t.val ≤ b.val → b.val < p.t.val + 4096 → bL.mem x b = bL.mem y4 b := fun b ab h1 h2 => by
    refine kx b ab (fun q hq e => ?_) (by omega)
    have := (hbo q hq).t; rw [e] at this; omega
  have xc : ∀ b : U64, Aligned b → p.cn.val ≤ b.val → b.val < p.cn.val + 2 ^ 18 → bL.mem x b = bL.mem y b := fun b ab h1 h2 => by
    have cR := M.cnR
    rw [← kc b ab h1 h2]
    refine kx b ab (fun q hq e => ?_) (by omega)
    have := (hbo q hq).cn; rw [e] at this; omega
  have xr : ∀ b : U64, Aligned b → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 → bL.mem x b = bL.mem y b := fun b ab h1 h2 => by
    have rR := M.scR
    rw [← kr b ab h1 h2]
    refine kx b ab (fun q hq e => ?_) (by omega)
    have := (hbo q hq).rsc; rw [e] at this; omega
  have en : ∀ o : U64, bL.nodeAt x (bL.cpu x) o = bL.nodeAt y (bL.cpu y) o := fun o => by rw [hc, nodeAt_of_ksb hk]
  have tw : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → bL.mem x (wa p.t K') = bL.mem y4 (wa p.t K') := fun K' h8 hlt => by
    have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
    exact xt _ (al _ _ (by omega) h8 (by omega)) (by omega) (by omega)
  have twy : ∀ K' : U64, K'.val % 8 = 0 → (K'.val < 3440 ∨ 3480 ≤ K'.val) → K'.val < 4096 →
      bL.mem x (wa p.t K') = bL.mem y (wa p.t K') := fun K' h8 h hlt => by
    have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
    have a0 : Aligned (wa p.t K') := al _ _ (by omega) h8 (by omega)
    rw [tw K' h8 hlt]
    rcases h with h | h
    · exact kt _ a0 (by omega) (by omega)
    · exact kt' _ a0 (by omega) (by omega)
  have rg : ∀ i v : U64, (i, v) ∈ rl5 → bL.mem x (regWA p.r i) = v := fun i v hm =>
    ex ▸ usr_regRd hr hrl rl5_nodup (fun q hq => by
      simp only [rl5, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        simp [layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4]) _ hm
  have hnd : ((bl5 ib).map Prod.fst).Nodup := by
    have h : ∀ i j : U64, i ≠ j → wa ib i ≠ wa ib j := fun i j nij e => by
      apply nij
      have := congrArg UScalar.val e
      simp only [core.num.U64.wrapping_add_val_eq] at this
      apply UScalar.eq_of_val_eq
      have hi := i.hBounds
      have hj := j.hBounds
      have hib' := ib.hBounds
      simp [U64.size_def, U64.numBits] at this hi hj hib'
      omega
    simp [bl5, h 976#u64 984#u64 (by decide), h 976#u64 992#u64 (by decide), h 984#u64 992#u64 (by decide)]
  have hreg : ∀ q ∈ bl5 ib, ∀ i : U64, i.val < 37 → (Endp.regA p.r i).val ≠ q.1.val := fun q hq i hi e => by
    obtain ⟨q', hq', e'⟩ := bl5_addr hq
    have := Endp.regA_val hr hi
    have := (hbo q' hq').r
    rw [e'] at this
    omega
  have bg : ∀ i v : U64, (wa ib (core.num.U64.wrapping_mul i 8#u64), v) ∈ bl5 ib → msg.buf_get bst x ib i = ok v :=
    fun i v hm => ex ▸ usr_bufGet hr hal5 hnd hrl hreg y4 hm
  -- the CNode slots
  have slotK : ∀ k : U64, k.val < 8192 → (mainSlot p.cn k).val = p.cn.val + 32 * k.val ∧
      (∀ K' : U64, K'.val % 8 = 0 → K'.val < 32 → bL.mem x (wa (mainSlot p.cn k) K') = bL.mem y (wa (mainSlot p.cn k) K')) ∧
      capA bst x (mainSlot p.cn k) = capA bst y (mainSlot p.cn k) := fun k hk8 => by
    have e1 : (core.num.U64.wrapping_mul k 32#u64).val = 32 * k.val := by
      rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
    have e2 : (mainSlot p.cn k).val = p.cn.val + 32 * k.val := by
      unfold mainSlot
      rw [waV (by rw [e1]; omega), e1]
    have c8 := inv.cnAl
    have a0 : Aligned (mainSlot p.cn k) := by unfold Aligned; omega
    have wk : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 32 →
        bL.mem x (wa (mainSlot p.cn k) K') = bL.mem y (wa (mainSlot p.cn k) K') := fun K' h8 hlt => by
      have e : (wa (mainSlot p.cn k) K').val = (mainSlot p.cn k).val + K'.val := waV (by omega)
      exact xc _ (al _ _ (by omega) h8 (by omega)) (by omega) (by omega)
    refine ⟨e2, wk, ?_⟩
    unfold capA
    rw [xc _ a0 (by omega) (by omega), wk 8#u64 (by simp) (by simp)]
  have capK : ∀ k : U64, k.val < 8192 → ∀ c, capA bst y (mainSlot p.cn k) = c →
      obj.Slot.cap bst (mainSlot p.cn k) x = ok c := fun k hk8 c h => by
    rw [capA_eq, (slotK k hk8).2.2, h]
  have clk : ClockStill (st := bst) AR1 a x ∧ bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now ∧
      bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 := by
    have nw : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeAt y (bL.cpu y) o) = bL.mem y4 (bL.nodeAt y (bL.cpu y) o) :=
      fun o ho h8 => by
        have hn := M.nR o ho
        exact kx _ (nodeAt_aligned R.placed ho h8) (fun q hq e => (hbo q hq).node o ho e.symm) (by omega)
    have hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 := by
      show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64
      rw [en, nw _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]
      exact q6
    have hnT : bL.mem y4 (bL.nodeAt y (bL.cpu y) layout.node.CUR_TIME) = p.now := by
      have a0 := nodeAt_aligned R.placed (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
      have nR := M.nR layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
      have nT := M.nT layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
      have nS := inv.dSc.nSc layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
      rw [w4.2.2 _ a0 ?_]
      · exact inv.curTime
      rintro (h | h)
      · exact notUsrAW4 hr (fun q hq e => (hbo q hq).node _ (by simp [layout.node.CUR_TIME]) e.symm) (by omega) h
      · rcases h with (h | h | h | h | h) | h
        · exact ne _ _ (by omega) h
        · exact ne _ _ (by omega) h
        · exact ne _ _ (by omega) h
        · exact ne _ _ (by omega) h
        · exact ne _ _ (by omega) h
        · unfold SchedResW LawfulStore.nodeA at h
          simp only [hnX] at h
          have nv : ∀ o : U64, o.val < 4288 → o.val ≠ layout.node.CUR_TIME.val →
              bL.nodeAt y (bL.cpu y) layout.node.CUR_TIME ≠ bL.nodeAt y (bL.cpu y) o := fun o ho hne => ne _ _ (by
            rw [nodeAt_val R.placed (by simp [layout.node.CUR_TIME]), nodeAt_val R.placed ho]; omega)
          rcases h with h | h | h | h | h <;>
            exact nv _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
              layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) (by simp [layout.node.CUR_TIME, layout.node.SCHED_ACTION,
              layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) h
    have e : bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now := by
      show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME) = p.now
      rw [en, nw _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
      exact hnT
    obtain ⟨a1, hn⟩ := hclk'
    exact ⟨⟨a1, by rw [e]; exact hn⟩, e, hcons⟩
  obtain ⟨clk, hnow, hcons⟩ := clk
  have hhi : bL.rhead x p.rsc = p.hi := by
    show bL.mem x (wa p.rsc layout.sc.REFILL_HEAD) = p.hi
    have e : (wa p.rsc layout.sc.REFILL_HEAD).val = p.rsc.val + layout.sc.REFILL_HEAD.val :=
      waV (by simp [layout.sc.REFILL_HEAD]; omega)
    have h8 : layout.sc.REFILL_HEAD.val % 8 = 0 ∧ layout.sc.REFILL_HEAD.val < 128 := by simp [layout.sc.REFILL_HEAD]
    rw [xr _ (al _ _ inv.rscAl h8.1 (by omega)) (by omega) (by omega)]
    exact inv.rscHead
  have hamt : bL.mem x (raA p.rsc p.hi) = p.hA := by
    rw [kx _ hra.1 hra.2.1 hrAB, kra]; exact inv.rscRh.2
  have hbudx : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ p.hA.val ∧
      mb.val ≤ p.hA.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val) := fun a1 hn mb hmb => by
    rw [hnow] at hn
    have := hbud' a1 mb hn hmb
    rw [hcons]
    exact ⟨by simp, by simpa using this⟩
  have eM : (wa p.rsc layout.sc.REFILL_MAX).val = p.rsc.val + 72 := waL _ _ 72 (by simp [layout.sc.REFILL_MAX]) (by omega)
  have hca : Aligned (wa p.rsc layout.sc.REFILL_MAX) := by
    have := inv.rscAl
    unfold Aligned; omega
  have hrm : bL.mem x (wa p.rsc layout.sc.REFILL_MAX) ≠ 0#u64 := by
    rw [xr _ hca (by omega) (by omega)]
    have e := inv.rscMax
    unfold maxA at e
    rw [e]; exact inv.rscMax0
  have hcap : obj.Tcb.reg bst p.r x layout.reg.CAP = ok 1001#u64 := by
    rw [tcb_reg_eqA]; exact congrArg ok (rg _ _ (by simp [rl5]))
  have hbufx : msg.lookup_ipc_buffer bst x false p.r = ok ib := rc_ipcBuffer R1
  have haff0 : bL.mem x (affA p.t) = bL.cpu x := by
    rw [affA_eq, twy _ (by simp) (by simp) (by simp), ← affA_eq, inv.tAff, hc]
  have hvc : vcpu.bound bst x p.t = ok 0#u64 := by
    have h := inv.tVcpu
    unfold vcpu.bound at h ⊢
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec] at h ⊢
    simp only [lift, bind_ok, LawfulStore.read_eq] at h ⊢
    rw [twy _ (by simp) (by simp) (by simp)]; exact h
  have hts : bL.mem x (stA p.t) = sched.TS_INACTIVE := by
    rw [stA_eq, tw _ (by simp) (by simp), ← stA_eq]; exact q5
  have hN : ∀ i : U64, i.val < 3 → capA bst x (slotIdx p.t i) = .Null := fun i hi => by
    have e : (slotIdx p.t i).val = p.t.val + 32 * i.val := (slotIdx_val htf (show i.val < 7 by omega)).trans (by rw [Nat.mul_comm])
    have a0 : Aligned (slotIdx p.t i) := by unfold Aligned; omega
    have h0 : bL.mem x (slotIdx p.t i) = 0#u64 := by
      rw [xt _ a0 (by omega) (by omega), kt _ a0 (by omega) (by omega)]
      have : i = 0#u64 ∨ i = 1#u64 ∨ i = 2#u64 := by
        rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
        · exact Or.inl (UScalar.eq_of_val_eq (by simpa using h))
        · exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by simpa using h)))
        · exact Or.inr (Or.inr (UScalar.eq_of_val_eq (by simpa using h)))
      rcases this with rfl | rfl | rfl
      · exact inv.tSlot0.1.trans eS0a
      · exact inv.tSlot1.1.trans eS1a
      · exact inv.tSlot2.1
    exact capA_null (s := x) h0
  have c2 := slotK 2#u64 (by simp)
  have c3 := slotK 3#u64 (by simp)
  have hn0 : (nxA bst (bL.wr x (stA p.r) sched.TS_RESTART) (mainSlot p.cn 2#u64)).val = p.r.val := by
    have e : (wa (mainSlot p.cn 2#u64) 24#u64).val = p.cn.val + 88 := by
      rw [waL _ _ 24 (by simp) (by rw [c2.1]; simp; omega), c2.1]; simp
    have c8 := inv.cnAl
    have aS : Aligned (stA p.r) := by unfold Aligned; omega
    have aR : Aligned (wa (mainSlot p.cn 2#u64) 24#u64) := by unfold Aligned; omega
    have cR := M.cnR
    have k : bL.mem (bL.wr x (stA p.r) sched.TS_RESTART) (wa (mainSlot p.cn 2#u64) 24#u64) =
        bL.mem x (wa (mainSlot p.cn 2#u64) 24#u64) := bL.mem_wr_ne aS aR (by omega)
    show (sxF _).val = _
    rw [k, c2.2.1 _ (by simp) (by simp), inv.nxCn, eNxCn]
  have eT0 : (slotIdx p.t layout.tcb.SLOT_CTABLE).val = p.t.val := by
    rw [show layout.tcb.SLOT_CTABLE = 0#u64 by simp [layout.tcb.SLOT_CTABLE]]
    exact slotIdx_val htf (by simp)
  have hn1 : (nxA bst (insSl bst (bL.wr x (stA p.r) sched.TS_RESTART) (slotIdx p.t layout.tcb.SLOT_CTABLE)
      (mainSlot p.cn 2#u64) w0 w1) (mainSlot p.cn 3#u64)).val = p.r.val + 32 := by
    have e2 : (wa (mainSlot p.cn 2#u64) 24#u64).val = p.cn.val + 88 := by
      rw [waL _ _ 24 (by simp) (by rw [c2.1]; simp; omega), c2.1]; simp
    have e3 : (wa (mainSlot p.cn 3#u64) 24#u64).val = p.cn.val + 120 := by
      rw [waL _ _ 24 (by simp) (by rw [c3.1]; simp; omega), c3.1]; simp
    have c8 := inv.cnAl
    have cR := M.cnR
    have cT := M.cnT
    have aS : Aligned (stA p.r) := by unfold Aligned; omega
    have aR : Aligned (wa (mainSlot p.cn 3#u64) 24#u64) := by unfold Aligned; omega
    have aD : Aligned (slotIdx p.t layout.tcb.SLOT_CTABLE) := by unfold Aligned; omega
    have a2 : Aligned (mainSlot p.cn 2#u64) := by unfold Aligned; rw [c2.1]; simp; omega
    have nx0 : nxA bst (bL.wr x (stA p.r) sched.TS_RESTART) (mainSlot p.cn 2#u64) = p.r := UScalar.eq_of_val_eq hn0
    have W := insW.writes (st := bst) (bL.wr x (stA p.r) sched.TS_RESTART) (w0 := w0) (w1 := w1) aD a2
      (nx := nxA bst (bL.wr x (stA p.r) sched.TS_RESTART) (mainSlot p.cn 2#u64)) (fun _ => by rw [nx0]; unfold Aligned; omega)
    have k1 : bL.mem (insSl bst (bL.wr x (stA p.r) sched.TS_RESTART) (slotIdx p.t layout.tcb.SLOT_CTABLE)
          (mainSlot p.cn 2#u64) w0 w1) (wa (mainSlot p.cn 3#u64) 24#u64) =
        bL.mem (bL.wr x (stA p.r) sched.TS_RESTART) (wa (mainSlot p.cn 3#u64) 24#u64) :=
      W.mem_eq aR (fun h => by
        rw [nx0] at h
        have := InsFoot.val h (by rw [eT0]; omega) (by rw [c2.1]; simp; omega) (by omega)
        have v2 : (2#u64 : U64).val = 2 := rfl
        rw [eT0, c2.1, e3, v2] at this
        omega)
    have k2 : bL.mem (bL.wr x (stA p.r) sched.TS_RESTART) (wa (mainSlot p.cn 3#u64) 24#u64) =
        bL.mem x (wa (mainSlot p.cn 3#u64) 24#u64) := bL.mem_wr_ne aS aR (by omega)
    show (sxF _).val = _
    rw [k1, k2, c3.2.1 _ (by simp) (by simp), inv.nxVs, eNxVs]
    exact waL _ _ 32 (by simp) (by omega)
  have sl3 : Slots3 p.cn (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) (mainSlot p.cn 1001#u64) := by
    have a1 := (slotK 1001#u64 (by simp)).1
    have b2 := c2.1
    have b3 := c3.1
    simp at a1 b2 b3
    exact { ha := by omega, hb := by omega, hc := by omega, ab := by omega, ac := by omega, bc := by omega }
  have c1001 := (slotK 1001#u64 (by simp)).1
  have c0' := (slotK 0#u64 (by simp)).1
  obtain ⟨y', a', hstep, hsys5, w, R', p1, p2, p3, p4, p5⟩ := rc_cfgT_step (Kt := Kt) (Re := Re) (KLv := KLv) (n0 := n0)
    (ia := ia) (ie := ie) (K := K) (extra := extra) (gslot := gslot) g1 hP (T := g1.H.tcbs) (s := usrS4 p.r y4 (bl5 ib) rl5)
    (x := x) (a := a) (cptr := 1001#u64) (buf := ib) (slot := mainSlot p.cn 1001#u64)
    (sa0 := mainSlot p.cn 2#u64) (sa1 := mainSlot p.cn 3#u64) (sa2 := mainSlot p.cn 0#u64) (hi := p.hi) (amt := p.hA)
    (bc := 122#u64) (cp0 := 2#u64) (cp1 := 3#u64) (cp2 := 0#u64) (t := p.t) (cb := .Null)
    R5 hx clk hhi hamt hbudx inv.rsc0 hca hrm inv.tIn Mx sl3 inv.cnAl inv.cn0 hcap
    (rg _ _ (by simp [rl5])) (rg _ _ (by simp [rl5])) (rg _ _ (by simp [rl5])) (rg _ _ (by simp [rl5])) hib
    (eq_of_spec_fd Fl4ProofsA64.P0.Consts.msg.BUF_CAPS.spec)
    (bg _ _ (by simp [bl5]; rfl)) (bg _ _ (by simp [bl5]; rfl)) (bg _ _ (by simp [bl5]; rfl))
    (by simp) (by simp) (by simp) (by simp)
    (by simpa using c1001) (by simpa using c2.1) (by simpa using c3.1) (by simpa using c0')
    (capK _ (by simp) _ inv.slNew) hbufx haff0 hvc (c2.2.2.trans inv.slCn) (c3.2.2.trans inv.slVs)
    ((slotK 0#u64 (by simp)).2.2.trans inv.slFh) hE0 hE1
    (hN _ (by simp [layout.tcb.SLOT_CTABLE])) (hN _ (by simp [layout.tcb.SLOT_VTABLE])) (hN _ (by simp [layout.tcb.SLOT_BUFFER]))
    hcons hts hn0 hn1
  have step := run_next_user prev4 exit4 (c := p.r) (sc := p.rsc) (cn := p.cn) (ib := ib) (by rw [R4y.cur]; exact R4y.nidle)
    R4y hSP4 hUP5 hal5 hrl hAp5 hstep
  have w5 : WritesIn bst y4 y' (fun b => UsrAW (bl5 ib) rl5 p.r b ∨
      CfgTW x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1 b) :=
    ((wU.mono fun b h => Or.inl h).trans (w.mono fun b h => Or.inr h)).mono fun b h => h.elim id id
  -- step 5 keeps step 4's values
  have nx0 : nxA bst (bL.wr x (stA p.r) sched.TS_RESTART) (mainSlot p.cn 2#u64) = p.r := UScalar.eq_of_val_eq hn0
  have nx1 : nxA bst (insSl bst (bL.wr x (stA p.r) sched.TS_RESTART) (slotIdx p.t layout.tcb.SLOT_CTABLE)
      (mainSlot p.cn 2#u64) w0 w1) (mainSlot p.cn 3#u64) = wa p.r 32#u64 :=
    UScalar.eq_of_val_eq (hn1.trans (waL _ _ 32 (by simp) (by omega)).symm)
  have w5' : WritesIn bst y4 y' (fun b => UsrAW (bl5 ib) rl5 p.r b ∨ Cfg5W p y b) := w5.mono fun b h => by
    rcases h with h | ((h | ((h | h) | h)) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · rw [nx0] at h; exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl h))))
    · rw [nx1] at h; exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · refine Or.inr (Or.inr ?_)
      have hk' : bL.ksb (cfgX x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1) = bL.ksb y := by
        unfold cfgX cfgState insSl insW; dsimp only; split_ifs <;> (simp only [LawfulStore.ksb_wr]; exact hk)
      have hc' : bL.cpu (cfgX x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1) = bL.cpu y := by
        unfold cfgX cfgState insSl insW; dsimp only; split_ifs <;> (simp only [LawfulStore.cpu_wr]; exact hc)
      unfold SchedResW LawfulStore.nodeA at h ⊢
      rw [hc'] at h
      simp only [nodeAt_of_ksb hk'] at h
      exact h
  have k5 : ∀ b : U64, Aligned b → (∀ q ∈ bl4 ib, q.1 ≠ b) → (b.val < p.r.val ∨ p.r.val + 4096 ≤ b.val) →
      (b.val < p.cn.val ∨ p.cn.val + 2 ^ 18 ≤ b.val) → b ≠ wa p.t 3512#u64 →
      (∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ b) →
      (b.val < p.t.val ∨ p.t.val + 64 ≤ b.val) → bL.mem y' b = bL.mem y4 b := by
    intro b ab h1 h2 h3 h5 h6 h8
    refine w5.2.2 b ab ?_
    rintro (h | h)
    · exact notUsrAW5 hr h1 (by omega) h
    have eT1 : (slotIdx p.t layout.tcb.SLOT_VTABLE).val = p.t.val + 32 := by
      rw [show layout.tcb.SLOT_VTABLE = 1#u64 by simp [layout.tcb.SLOT_VTABLE]]
      exact slotIdx_val htf (by simp)
    rcases h with (h | h) | h
    · exact ne _ _ (by omega) h
    · rcases h with (h | h) | h
      · rw [nx0] at h
        have := InsFoot.val h (by rw [eT0]; omega) (by rw [c2.1]; simp; omega) (by omega)
        rw [eT0, c2.1] at this
        simp at this
        omega
      · rw [nx1] at h
        have r32 : (wa p.r 32#u64).val = p.r.val + 32 := waL _ _ 32 (by simp) (by omega)
        have := InsFoot.val h (by rw [eT1]; omega) (by rw [c3.1]; simp; omega) (by rw [r32]; omega)
        rw [eT1, c3.1, r32] at this
        simp at this
        omega
      · exact h5 h
    · unfold SchedResW LawfulStore.nodeA at h
      have e : ∀ o : U64, bL.nodeAt (cfgX x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1)
          (bL.cpu (cfgX x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1)) o = bL.nodeAt y (bL.cpu y) o := by
        intro o
        have hk' : bL.ksb (cfgX x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1) = bL.ksb y := by
          unfold cfgX cfgState insSl insW; dsimp only; split_ifs <;> (simp only [LawfulStore.ksb_wr]; exact hk)
        have hc' : bL.cpu (cfgX x p.r p.t (mainSlot p.cn 2#u64) (mainSlot p.cn 3#u64) w0 w1 v0 v1) = bL.cpu y := by
          unfold cfgX cfgState insSl insW; dsimp only; split_ifs <;> (simp only [LawfulStore.cpu_wr]; exact hc)
        rw [hc', nodeAt_of_ksb hk']
      simp only [e] at h
      rcases h with h | h | h | h | h <;>
        exact h6 _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) h.symm
  have keepT : ∀ b : U64, Aligned b → p.t.val + 3440 ≤ b.val → b.val < p.t.val + 3480 → bL.mem y' b = bL.mem y4 b :=
    fun b ab h1 h2 => by
      have cT := M.cnT
      refine k5 b ab (fun q hq e => ?_) (by omega) (by omega)
        (ne _ _ (by rw [waL _ _ 3512 (by simp) (by omega)]; omega)) (fun o ho => ne _ _ ?_) (by omega)
      · have := (hbo q hq).t; rw [e] at this; omega
      · have := M.nT o ho; omega
  have keepS : bL.mem y' (scTcbA p.sc) = bL.mem y4 (scTcbA p.sc) := by
    have cS := inv.dSc.cnSc
    have e12 : (wa p.t 3512#u64).val = p.t.val + 3512 := waL _ _ 3512 (by simp) (by omega)
    have a0 : Aligned (scTcbA p.sc) := by have := inv.scAl; unfold Aligned; omega
    have hb4 : ∀ q ∈ bl4 ib, q.1 ≠ scTcbA p.sc := fun q hq e => by
      have := (hbo q hq).sc; rw [e] at this; omega
    have hn4 : ∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ scTcbA p.sc := fun o ho => ne _ _ (by
      have := inv.dSc.nSc o ho; omega)
    exact k5 _ a0 hb4 (by omega) (by omega) (ne _ _ (by omega)) hn4 (by omega)
  have hPre := rc_cfg_pre (a := a) (cptr := 1001#u64) (buf := ib) (slot := mainSlot p.cn 1001#u64)
    (sa0 := mainSlot p.cn 2#u64) (sa1 := mainSlot p.cn 3#u64) (sa2 := mainSlot p.cn 0#u64) (hi := p.hi) (amt := p.hA)
    (bc := 122#u64) (cp0 := 2#u64) (cp1 := 3#u64) (cp2 := 0#u64) (t := p.t)
    R5 hx clk hhi hamt hbudx (by have := Mx.cnFit; omega) inv.cn0 hcap
    (rg _ _ (by simp [rl5])) (rg _ _ (by simp [rl5])) hib
    (eq_of_spec_fd Fl4ProofsA64.P0.Consts.msg.BUF_CAPS.spec)
    (bg _ _ (by simp [bl5]; rfl)) (bg _ _ (by simp [bl5]; rfl)) (bg _ _ (by simp [bl5]; rfl))
    (by simp) (by simp) (by simp) (by simp)
    (by simpa using c1001) (by simpa using c2.1) (by simpa using c3.1) (by simpa using c0')
    (capK _ (by simp) _ inv.slNew) hbufx
    (hN _ (by simp [layout.tcb.SLOT_CTABLE])) (hN _ (by simp [layout.tcb.SLOT_VTABLE])) (hN _ (by simp [layout.tcb.SLOT_BUFFER]))
  have hSP5 := cfg_place_next (a := a) exit4 (by rw [R4y.cur]; exact R4y.nidle) R4y hSP4 hUP5 hal5 hrl hAp5 hP R5 hPre hsys5
  refine ⟨y', step.1, step.2, R', ?_, ?_, ?_, ?_, p4, p1, p2, p3, ?_, ?_, y4, a4, a', hsys4, hsys5, hSP5⟩
  · rw [keepT _ (al _ _ (by omega) (by simp) (by simp; omega)) (by omega) (by omega)]; exact q1
  · have a0 : Aligned (prioA p.t) := by unfold Aligned; omega
    rw [keepT _ a0 (by omega) (by omega)]; exact q2
  · have a0 : Aligned (scA p.t) := by unfold Aligned; omega
    rw [keepT _ a0 (by omega) (by omega)]; exact q3
  · rw [keepS]; exact q4
  · rw [← en]; exact p5
  · exact ((w4.mono fun b h => Or.inl h).trans (w5'.mono fun b h => Or.inr h)).mono fun b h => h.elim id id

end Fl4ProofsA64.P3
