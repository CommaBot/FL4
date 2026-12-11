import Fl4ProofsA64.P3.S1aMainInv
import Fl4ProofsA64.P3.S1aMainRunBase
import Fl4ProofsA64.P3.S1aMainSspStep
import Fl4ProofsA64.P3.S1aMainChain

/-!
P3 (aarch64, W36 slot 2): **step 4 of the main line from `MainInv`** (**`main_step4`**): from a run that ends at the
step-3 exit state `y` with `MainInv H p y`, the user step and the `SetSchedParams` entry extend the run.
The user step writes the three extra-cap words of the IPC buffer (`bl4`) and the registers (`rl4`).

Premises: `e3` (`MainP.AtExit3`: the changing words have their step-3 values); [P] `hP` (`ArchPlat`), `hclk` (`ClockStill`); [W] `hbud` (`BudArchOK`: the root SC's head covers the minimal budget);
[g] `hUP`, `hbo`, `hAp` (the buffer words are in a user page, off every region the step reads and off every `OS` slot);
step-3 exit facts not in `MainInv`: `RunCtx`, `SysPlace`, `ib ≠ 0`, `t ≠ 0`. The premises are not shown satisfiable together on one state **[V?]**.
No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- The extra-cap words of step 4: authority (slot 1), SC (slot 1000), fault handler (slot 0, Null). -/
def bl4 (ib : U64) : List (U64 × U64) := [(wa ib 976#u64, 1#u64), (wa ib 984#u64, 1000#u64), (wa ib 992#u64, 0#u64)]

/-- The registers of step 4. -/
def rl4 (mcp : U64) : List (U64 × U64) :=
  [(layout.reg.CAP, 1001#u64), (layout.reg.X1, 33154#u64), (layout.reg.X2, mcp), (layout.reg.X3, 255#u64)]

theorem rl4_lt (mcp : U64) : ∀ q ∈ rl4 mcp, q.1.val < 37 := by
  intro q hq
  simp only [rl4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3]

theorem rl4_nodup (mcp : U64) : ((rl4 mcp).map Prod.fst).Nodup := by
  simp [rl4, layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3]

/-- **A buffer word is off the regions the main line reads**: the 4 KiB of `r`, `t` and the idle TCB, the two SCs, the
root CNode, the node block and the two kernel-state words. -/
structure BufOff (p : MainP) (y : BS) (b : U64) : Prop where
  r : b.val < p.r.val ∨ p.r.val + 4096 ≤ b.val
  t : b.val < p.t.val ∨ p.t.val + 4096 ≤ b.val
  idl : b.val < p.idl.val ∨ p.idl.val + 4096 ≤ b.val
  sc : b.val < p.sc.val ∨ p.sc.val + 128 ≤ b.val
  rsc : b.val < p.rsc.val ∨ p.rsc.val + 128 ≤ b.val
  cn : b.val < p.cn.val ∨ p.cn.val + 2 ^ 18 ≤ b.val
  node : ∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ b
  dt : b ≠ wa (bL.ksb y) layout.ks.DOMAIN_TIME
  cd : b ≠ wa (bL.ksb y) layout.ks.CUR_DOMAIN

/-- A word the user step does not write. -/
theorem notUsrAW4 {r ib mcp a : U64} (hT : TcbAddr r) (hb : ∀ q ∈ bl4 ib, q.1 ≠ a)
    (ha : a.val < r.val + 256 ∨ r.val + 552 ≤ a.val) : ¬ UsrAW (bl4 ib) (rl4 mcp) r a := by
  rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩ | e)
  · exact hb q hq e
  · have h37 := rl4_lt mcp q hq
    have := Endp.regA_val hT (i := q.1) h37
    have := congrArg UScalar.val e
    omega
  · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
    have := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
    have := congrArg UScalar.val e
    omega

/-- **The root SC's head `amount` word** lies in the 128-byte SC (a two-refill ring, `rscHi2`). -/
theorem raHead_in {H : Heap} {p : MainP} {y : BS} (inv : MainInv H p y) :
    Aligned (raA p.rsc p.hi) ∧ p.rsc.val + 96 ≤ (raA p.rsc p.hi).val ∧ (raA p.rsc p.hi).val + 8 ≤ p.rsc.val + 128 := by
  have f := inv.dRsc.scFit
  have h2 := inv.rscHi2
  have a8 := inv.rscAl
  have e1 : (core.num.U64.wrapping_mul p.hi layout.sc.REFILL_SIZE).val = p.hi.val * 16 := by
    have c : (layout.sc.REFILL_SIZE).val = 16 := by simp [layout.sc.REFILL_SIZE]
    rw [core.num.U64.wrapping_mul_val_eq, c]; simp [U64.size_def, U64.numBits]; omega
  have e2 : (wa p.rsc layout.sc.REFILLS).val = p.rsc.val + 96 := waL _ _ 96 (by simp [layout.sc.REFILLS]) (by omega)
  have e3 : (rtA p.rsc p.hi).val = p.rsc.val + 96 + p.hi.val * 16 := by
    unfold rtA; rw [waV (by rw [e1, e2]; omega), e1, e2]
  have e4 : (raA p.rsc p.hi).val = p.rsc.val + 104 + p.hi.val * 16 := by
    unfold raA; rw [waL _ _ 8 (by simp) (by omega), e3]; omega
  refine ⟨?_, by omega, by omega⟩
  unfold Aligned; omega

/-- **Step 4 of the main line** (module docstring). -/
theorem main_step4 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} {g g1 : S1aG BS} {s y : BS} (p : MainP) {ib mcp : U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (R : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y) (inv : MainInv g1.H p y) (e3 : p.AtExit3)
    (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa) (a : WA) (hclk : ClockStill (st := bst) AR1 a y)
    (hbud : BudArchOK a y (fun mb => mb.val ≤ p.hA.val))
    (hib : ib ≠ 0#u64) (ht0 : p.t ≠ 0#u64) (hmcp : mcp.val ≤ 255)
    (hSP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra gslot)
    (hUP : UsrPage g1 y (bl4 ib)) (hbo : ∀ q ∈ bl4 ib, BufOff p y q.1)
    (hAp : ∀ b, UsrAW (bl4 ib) (rl4 mcp) p.r b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32)) :
    ∃ y' : BS,
      S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y' ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y' ∧
      RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y' ∧
      WritesIn bst y y' (fun b => UsrAW (bl4 ib) (rl4 mcp) p.r b ∨
        SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b) ∧
      bL.mem y' (wa p.t 3440#u64) = mcp ∧ bL.mem y' (prioA p.t) = 255#u64 ∧ bL.mem y' (scA p.t) = p.sc ∧
      bL.mem y' (scTcbA p.sc) = p.t ∧ bL.mem y' (stA p.t) = sched.TS_INACTIVE ∧
      bL.mem y' (bL.nodeAt y (bL.cpu y) layout.node.CONSUMED) = 0#u64 ∧
      ∃ a4 : WA, syscall.syscall bst AR1 (usrS4 p.r y (bl4 ib) (rl4 mcp)) a fl4_abi.syscall.SysSend false = ok (false, y', a4) := by
  obtain ⟨eMcp, eSc, eScTcb, eS0a, eS0b, eS1a, eS1b, eNxCn, eNxVs, eState, eInq, eQ255⟩ := e3
  have hclk' : ∃ a1, AR1.now a = ok (p.now, a1) := by
    obtain ⟨a1, hn⟩ := hclk
    exact ⟨a1, by rw [← inv.curTime]; exact hn⟩
  have hbud' : ∀ a1 mb, AR1.now a = ok (p.now, a1) → sporadic.min_budget AR1 a1 = ok mb → mb.val ≤ p.hA.val :=
    fun a1 mb hn hm => hbud a1 (by rw [← inv.curTime] at hn; exact hn) mb hm
  have M := inv.dRsc
  have hr := M.tr
  have ht := M.tt
  have hrf := hr.fits
  have htf := ht.fits
  have hra : Aligned (raA p.rsc p.hi) ∧ (∀ q ∈ bl4 ib, q.1 ≠ raA p.rsc p.hi) ∧
      ((raA p.rsc p.hi).val < p.r.val + 256 ∨ p.r.val + 552 ≤ (raA p.rsc p.hi).val) := by
    have h := raHead_in inv
    refine ⟨h.1, fun q hq e => ?_, ?_⟩
    · have := (hbo q hq).rsc; rw [e] at this; omega
    · have := M.scR; omega
  have hal4 : ∀ q ∈ bl4 ib, Aligned q.1 := fun q hq => by
    obtain ⟨ptr, sl, size, rights, x1, x2, x3, x4, bits, hpg, hsl, hcp, hbits, hb, hw⟩ := hUP.ex
    exact (hw q hq).2.1
  have hrl := rl4_lt mcp
  have hTP : TcbPlaced g1.H.tcbs := by
    obtain ⟨Q, R0, h⟩ := sqi_of_exit exit
    exact h.tcbs
  have hF : ∀ q ∈ bl4 ib, ¬ RcFoot bst p.r y q.1 := fun q hq h => by
    have o := hbo q hq
    rcases RcFoot.val hr h with ⟨K', hK', e⟩ | ⟨i, hi, e⟩
    · have := o.r; omega
    · exact o.node i hi e.symm
  -- the entry state of step 4
  have R4 : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib (usrS4 p.r y (bl4 ib) (rl4 mcp)) :=
    (R.usrBuf hal4 hF).usrReg hTP hrl
  have hx : rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r =
      bL.wr (usrS4 p.r y (bl4 ib) (rl4 mcp)) (Endp.regA p.r layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem (usrS4 p.r y (bl4 ib) (rl4 mcp)) (regWA p.r layout.reg.NEXT_IP)) 4#u64) := rfl
  generalize ex : rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r = x at hx ⊢
  have wU : WritesIn bst y x (UsrAW (bl4 ib) (rl4 mcp) p.r) := ex ▸ usr_writes hr hal4 hrl y
  have kx : ∀ b : U64, Aligned b → (∀ q ∈ bl4 ib, q.1 ≠ b) → (b.val < p.r.val + 256 ∨ p.r.val + 552 ≤ b.val) →
      bL.mem x b = bL.mem y b := fun b ab h1 h2 => wU.2.2 b ab (notUsrAW4 hr h1 h2)
  have hk : bL.ksb x = bL.ksb y := wU.1
  have hc : bL.cpu x = bL.cpu y := wU.2.1
  have R1 : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib x := hx ▸ R4.wrFip _
  have Mx : MainDisj bst x p.r p.t p.rsc p.cn := M.node_congr hk hc
  have Nx : MainDisj bst x p.r p.t p.sc p.cn := inv.dSc.node_congr hk hc
  -- words of `t`, the two SCs, the CNode, the node block
  have kT : ∀ b : U64, Aligned b → p.t.val ≤ b.val → b.val < p.t.val + 4096 → bL.mem x b = bL.mem y b := fun b ab h1 h2 => by
    refine kx b ab (fun q hq e => ?_) ?_
    · have := (hbo q hq).t; rw [e] at this; omega
    · have := M.trne; have := hr.align; have := ht.align; omega
  have kSc : ∀ b : U64, Aligned b → p.sc.val ≤ b.val → b.val < p.sc.val + 128 → bL.mem x b = bL.mem y b := fun b ab h1 h2 => by
    refine kx b ab (fun q hq e => ?_) ?_
    · have := (hbo q hq).sc; rw [e] at this; omega
    · have := inv.dSc.scR; omega
  have kRsc : ∀ b : U64, Aligned b → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 → bL.mem x b = bL.mem y b := fun b ab h1 h2 => by
    refine kx b ab (fun q hq e => ?_) ?_
    · have := (hbo q hq).rsc; rw [e] at this; omega
    · have := M.scR; omega
  have kCn : ∀ b : U64, Aligned b → p.cn.val ≤ b.val → b.val < p.cn.val + 2 ^ 18 → bL.mem x b = bL.mem y b := fun b ab h1 h2 => by
    refine kx b ab (fun q hq e => ?_) ?_
    · have := (hbo q hq).cn; rw [e] at this; omega
    · have := M.cnR; omega
  have kR : ∀ K' : U64, Aligned (wa p.r K') → K'.val < 4096 → (K'.val < 256 ∨ 552 ≤ K'.val) →
      bL.mem x (wa p.r K') = bL.mem y (wa p.r K') := fun K' ab h1 h2 => by
    have e : (wa p.r K').val = p.r.val + K'.val := waV (by omega)
    refine kx _ ab (fun q hq eq => ?_) (by omega)
    have := (hbo q hq).r; rw [eq] at this; omega
  have en : ∀ o : U64, bL.nodeAt x (bL.cpu x) o = bL.nodeAt y (bL.cpu y) o := fun o => by rw [hc, nodeAt_of_ksb hk]
  have kN : ∀ o : U64, o.val < 4288 → Aligned (bL.nodeAt y (bL.cpu y) o) → p.r.val + 4096 ≤ (bL.nodeAt y (bL.cpu y) o).val ∨
      (bL.nodeAt y (bL.cpu y) o).val < p.r.val → bL.mem x (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o) :=
    fun o ho ab h => kx _ ab (fun q hq e => (hbo q hq).node o ho e.symm) (by omega)
  -- the user step's registers and buffer words
  have hreg : ∀ q ∈ bl4 ib, ∀ i : U64, i.val < 37 → (Endp.regA p.r i).val ≠ q.1.val := fun q hq i hi e => by
    have := Endp.regA_val hr hi
    have := (hbo q hq).r
    omega
  have rg : ∀ i v : U64, (i, v) ∈ rl4 mcp → bL.mem x (regWA p.r i) = v := fun i v hm =>
    ex ▸ usr_regRd hr hrl (rl4_nodup mcp) (fun q hq => by
      simp only [rl4, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3]) _ hm
  have hnd : ((bl4 ib).map Prod.fst).Nodup := by
    have h : ∀ i j : U64, i ≠ j → wa ib i ≠ wa ib j := fun i j ne e => by
      apply ne
      have := congrArg UScalar.val e
      simp only [core.num.U64.wrapping_add_val_eq] at this
      apply UScalar.eq_of_val_eq
      have hi := i.hBounds
      have hj := j.hBounds
      have hib := ib.hBounds
      simp [U64.size_def, U64.numBits] at this hi hj hib
      omega
    simp [bl4, h 976#u64 984#u64 (by decide), h 976#u64 992#u64 (by decide), h 984#u64 992#u64 (by decide)]
  have bg : ∀ i v : U64, (wa ib (core.num.U64.wrapping_mul i 8#u64), v) ∈ bl4 ib → msg.buf_get bst x ib i = ok v :=
    fun i v hm => ex ▸ usr_bufGet hr hal4 hnd hrl hreg y hm
  -- offsets of the root SC and the new TCB
  have al : ∀ (u : U64) (K' : U64), u.val % 8 = 0 → K'.val % 8 = 0 → u.val + K'.val < 2 ^ 64 → Aligned (wa u K') :=
    fun u K' hu hk' hf => by unfold Aligned; rw [waV hf]; omega
  have fsc := inv.dSc.scFit
  have frsc := M.scFit
  have fcn := M.cnFit
  have tw : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → bL.mem x (wa p.t K') = bL.mem y (wa p.t K') := fun K' h8 hlt => by
    have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
    exact kT _ (al _ _ (by have := ht.align; omega) h8 (by omega)) (by omega) (by omega)
  have sw : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 128 → bL.mem x (wa p.sc K') = bL.mem y (wa p.sc K') := fun K' h8 hlt => by
    have e : (wa p.sc K').val = p.sc.val + K'.val := waV (by omega)
    exact kSc _ (al _ _ inv.scAl h8 (by omega)) (by omega) (by omega)
  have rw' : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 128 → bL.mem x (wa p.rsc K') = bL.mem y (wa p.rsc K') := fun K' h8 hlt => by
    have e : (wa p.rsc K').val = p.rsc.val + K'.val := waV (by omega)
    exact kRsc _ (al _ _ inv.rscAl h8 (by omega)) (by omega) (by omega)
  have rr : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → (K'.val < 256 ∨ 552 ≤ K'.val) →
      bL.mem x (wa p.r K') = bL.mem y (wa p.r K') := fun K' h8 hlt h => kR K' (al _ _ (by have := hr.align; omega) h8 (by omega)) hlt h
  have nw : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o) :=
    fun o ho h8 => by
      have hn := M.nR o ho
      exact kN o ho (nodeAt_aligned R.placed ho h8) (by omega)
  -- the two CNode words of a root slot
  have slotK : ∀ k : U64, k.val < 8192 → capA bst x (mainSlot p.cn k) = capA bst y (mainSlot p.cn k) ∧
      (mainSlot p.cn k).val = p.cn.val + 32 * k.val := fun k hk8 => by
    have e1 : (core.num.U64.wrapping_mul k 32#u64).val = 32 * k.val := by
      rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
    have e2 : (mainSlot p.cn k).val = p.cn.val + 32 * k.val := by
      unfold mainSlot
      rw [waV (by rw [e1]; omega), e1]
    have c8 := inv.cnAl
    have a0 : Aligned (mainSlot p.cn k) := by unfold Aligned; omega
    have e8 : (wa (mainSlot p.cn k) 8#u64).val = (mainSlot p.cn k).val + 8 := waL _ _ 8 (by simp) (by omega)
    have a8 : Aligned (wa (mainSlot p.cn k) 8#u64) := by unfold Aligned; omega
    refine ⟨?_, e2⟩
    unfold capA
    rw [kCn _ a0 (by omega) (by omega), kCn _ a8 (by omega) (by omega)]
  have capK : ∀ k : U64, k.val < 8192 → ∀ c, capA bst y (mainSlot p.cn k) = c →
      obj.Slot.cap bst (mainSlot p.cn k) x = ok c := fun k hk8 c h => by
    rw [capA_eq, (slotK k hk8).1, h]
  -- the step-4 premises at `x`
  have clk : ClockStill (st := bst) AR1 a x := by
    obtain ⟨a1, hn⟩ := hclk'
    refine ⟨a1, ?_⟩
    have e : bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now := by
      show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME) = p.now
      rw [en, nw _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
      exact inv.curTime
    rw [e]; exact hn
  have hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 := by
    show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64
    rw [en, nw _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]
    exact inv.consumed
  have hhi : bL.rhead x p.rsc = p.hi := by
    show bL.mem x (wa p.rsc layout.sc.REFILL_HEAD) = p.hi
    rw [rw' _ (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])]
    exact inv.rscHead
  have hamt : bL.mem x (raA p.rsc p.hi) = p.hA := by
    rw [kx _ hra.1 hra.2.1 hra.2.2]; exact inv.rscRh.2
  have hbudx : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ p.hA.val ∧
      mb.val ≤ p.hA.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val) := fun a1 hn mb hmb => by
    have e : bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now := by
      show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME) = p.now
      rw [en, nw _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
      exact inv.curTime
    rw [e] at hn
    have := hbud' a1 mb hn hmb
    rw [hcons]
    exact ⟨by simp, by simpa using this⟩
  have hrm : bL.mem x (wa p.rsc layout.sc.REFILL_MAX) ≠ 0#u64 := by
    rw [rw' _ (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])]
    have e := inv.rscMax
    unfold maxA at e
    rw [e]; exact inv.rscMax0
  have hca : Aligned (wa p.rsc layout.sc.REFILL_MAX) :=
    al _ _ inv.rscAl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX]; omega)
  have hcap : obj.Tcb.reg bst p.r x layout.reg.CAP = ok 1001#u64 := by
    rw [tcb_reg_eqA]; exact congrArg ok (rg _ _ (by simp [rl4]))
  have hmr : obj.Tcb.mcp bst p.r x = ok 255#u64 := by
    unfold obj.Tcb.mcp
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.MCP.spec]
    simp only [lift, bind_ok, LawfulStore.read_eq]
    rw [rr _ (by simp) (by simp) (by simp), inv.rMcp]
  have hbufx : msg.lookup_ipc_buffer bst x false p.r = ok ib := rc_ipcBuffer R1
  have sa : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → wa p.t K' = wa p.t K' := fun _ _ _ => rfl
  have haff0 : bL.mem x (affA p.t) = bL.cpu x := by
    rw [affA_eq, tw _ (by simp) (by simp), ← affA_eq, inv.tAff, hc]
  have hvc : vcpu.bound bst x p.t = ok 0#u64 := by
    have h := inv.tVcpu
    unfold vcpu.bound at h ⊢
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec] at h ⊢
    simp only [lift, bind_ok, LawfulStore.read_eq] at h ⊢
    rw [tw _ (by simp) (by simp)]; exact h
  have hts : bL.mem x (stA p.t) = sched.TS_INACTIVE := by
    rw [stA_eq, tw _ (by simp) (by simp), ← stA_eq]; exact inv.tState.trans eState
  have hs0 : bL.mem x (scA p.t) = 0#u64 := by
    rw [scA_eq, tw _ (by simp) (by simp), ← scA_eq]; exact inv.tSc.trans eSc
  have hsctcb : bL.mem x (scTcbA p.sc) = 0#u64 := by
    show bL.mem x (wa p.sc layout.sc.TCB) = 0#u64
    rw [sw _ (by simp [layout.sc.TCB]) (by simp [layout.sc.TCB])]; exact inv.scTcb.trans eScTcb
  have hcore : bL.mem x (scCoreA p.sc) = bL.cpu x := by
    rw [hc]; show bL.mem x (wa p.sc layout.sc.CORE) = bL.cpu y
    rw [sw _ (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])]; exact inv.scCore
  have hsp : bL.mem x (sporA p.sc) = 0#u64 := by
    show bL.mem x (wa p.sc layout.sc.SPORADIC) = 0#u64
    rw [sw _ (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC])]; exact inv.scSpor
  have hfh : capA bst x (slotIdx p.t layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
    have e : (slotIdx p.t 3#u64).val = p.t.val + 96 := slotIdx_val htf (by simp)
    have h0 : bL.mem x (slotIdx p.t 3#u64) = 0#u64 := by
      have a0 : Aligned (slotIdx p.t 3#u64) := by have := ht.align; unfold Aligned; omega
      rw [kT _ a0 (by omega) (by omega)]; exact inv.tSlot3.1
    rw [show layout.tcb.SLOT_FAULT_HANDLER = 3#u64 by simp [layout.tcb.SLOT_FAULT_HANDLER]]
    exact capA_null (s := x) h0
  have snm : ∀ u ∈ [p.idl, p.r, p.t], (bL.mem x (wa u 3440#u64)).val < 256 := fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · have di := inv.dIdlR
      have hi := di.ti.fits
      have e : (wa p.idl 3440#u64).val = p.idl.val + 3440 := waL _ _ 3440 (by simp) (by omega)
      have a0 : Aligned (wa p.idl 3440#u64) := al _ _ (by have := di.ti.align; omega) (by simp) (by simp; omega)
      have kI : bL.mem x (wa p.idl 3440#u64) = bL.mem y (wa p.idl 3440#u64) := by
        refine kx _ a0 (fun q hq eq => ?_) ?_
        · have := (hbo q hq).idl; rw [eq] at this; omega
        · have := di.ir; omega
      rw [kI]; exact inv.idlMcp
    · rw [rr _ (by simp) (by simp) (by simp), inv.rMcp]; decide
    · rw [tw _ (by simp) (by simp), inv.tMcp, eMcp]; decide
  have hys : ∀ u ∈ g1.H.tcbs, u ∈ [p.idl, p.r, p.t] := fun u hu => by
    rcases inv.tcbs u hu with h | h | h <;> simp [h]
  have c1001 := (slotK 1001#u64 (by simp)).2
  have c1 := (slotK 1#u64 (by simp)).2
  have c1000 := (slotK 1000#u64 (by simp)).2
  have c0' := (slotK 0#u64 (by simp)).2
  obtain ⟨y', a', hstep, hsys, w, R', q1, q2, q3, q4, q5, q6⟩ := rc_sspT_step (Kt := Kt) (Re := Re) (KLv := KLv) (n0 := n0)
    (ia := ia) (ie := ie) (K := K) (extra := extra) (gslot := gslot) g1 hP (T := g1.H.tcbs) (s := usrS4 p.r y (bl4 ib) (rl4 mcp))
    (x := x) (a := a) (n := 0#u64) (cptr := 1001#u64) (buf := ib) (mcp := mcp) (m := 255#u64) (slot := mainSlot p.cn 1001#u64)
    (sa0 := mainSlot p.cn 1#u64) (sa1 := mainSlot p.cn 1000#u64) (sa2 := mainSlot p.cn 0#u64) (hi := p.hi) (amt := p.hA)
    (bc := 122#u64) (cp0 := 1#u64) (cp1 := 1000#u64) (cp2 := 0#u64) (c0 := p.c0) (sc := p.sc) (t := p.t)
    R4 hx clk hhi hamt hbudx inv.rsc0 hca hrm inv.tIn hcap (capK _ (by simp) _ inv.slNew) hbufx haff0 hvc
    (capK _ (by simp) _ inv.slTcb) (capK _ (by simp) _ inv.slSc) (capK _ (by simp) _ inv.slFh) hmr
    (by scalar_tac) (by simp) hts hs0 hsctcb inv.sc0 ht0 hfh hcore hsp hcons Mx Nx inv.dScs inv.scAl inv.cn0
    (rg _ _ (by simp [rl4])) (rg _ _ (by simp [rl4])) (rg _ _ (by simp [rl4])) hib
    (eq_of_spec_fd Fl4ProofsA64.P0.Consts.msg.BUF_CAPS.spec)
    (bg _ _ (by simp [bl4]; rfl)) (bg _ _ (by simp [bl4]; rfl)) (bg _ _ (by simp [bl4]; rfl))
    (by simp) (by simp) (by simp) (by simp)
    (by simpa using c1001) (by simpa using c1) (by simpa using c1000) (by simpa using c0')
    [p.idl, p.r, p.t] hys snm
  have step := run_next_user prev exit (c := p.r) (sc := p.rsc) (cn := p.cn) (ib := ib) (by rw [R.cur]; exact R.nidle) R hSP
    hUP hal4 hrl hAp hstep
  refine ⟨y', step.1, step.2, R', ?_, q1, q2, q3, q4, q6, ?_, a', hsys⟩
  · exact ((wU.mono fun b h => Or.inl h).trans (w.mono fun b h => Or.inr h)).mono fun b h => h.elim id id
  · rw [← en]; exact q5

end Fl4ProofsA64.P3
