import Fl4ProofsA64.P3.S1aMainInv

/-!
P3 (aarch64, W36 slot 2): **`MainOld.of_writes` / `MainNew.of_writes` / `MainInv.of_writes`: the invariant moves along a step whose write set misses the pinned words.**
`MainInv = MainOld + MainNew` fixes the values of the words that stay put along the main line and takes the words that change as the `MainP` parameters `vMcp … vQ255`.
`MainOld.of_writes` (the part that exists before step 3 makes `t`) and `MainNew.of_writes` (the part about `t`) carry them from `y` to `y'` for the parameters `p.withV v`: the pinned words (`MainPinOld`, `MainPinNew`) are off the step's write set `W`, and the changed words hold their new values at `y'` (`MainChgOld`, `MainChgNew`); `MainInv.of_writes` is the two together.
* `MainV`, `MainP.withV`: the twelve new values and the parameters with them replaced.
* `MainChgOld p y` / `MainChgNew p y` / `MainChg`: the equations of the changing words (the ten fields of `MainInv` that read a `v*` parameter); `MainInv.chg` reads them back.
* `MainPinOld p y` / `MainPinNew p` / `MainPin`: the words the other fields read, by address (the new TCB's words but its slot 0/1 / `STATE` / `MCP` / `SC` / `IN_QUEUES`, the new SC's words but `TCB`, the root SC, three root-TCB words, the idle TCB's `MCP`, the two words of root-CNode slots `0 1 2 3 1000 1001`, three node words and two kernel-state words).
* `MainFit p`: the address-range facts `MainOld.of_writes` reads (root TCB and idle TCB placed, both SCs and the root CNode fit); `MainInv.fit` reads them off the disjointness records.
Premises: `hN` (`NodePlaced`, from `RunCtx.placed`) and `MainFit` (`MainOld` only). `H'` of `MainOld.of_writes` only needs the SC set to grow. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

/-- **The twelve changing values** (the `MainP` fields `vMcp … vQ255`). -/
structure MainV where
  vMcp : U64
  vSc : U64
  vScTcb : U64
  vS0a : U64
  vS0b : U64
  vS1a : U64
  vS1b : U64
  vNxCn : U64
  vNxVs : U64
  vState : U64
  vInq : U64
  vQ255 : U64

/-- **The parameters with the changing values replaced.** -/
def MainP.withV (p : MainP) (v : MainV) : MainP :=
  { p with
    vMcp := v.vMcp
    vSc := v.vSc
    vScTcb := v.vScTcb
    vS0a := v.vS0a
    vS0b := v.vS0b
    vS1a := v.vS1a
    vS1b := v.vS1b
    vNxCn := v.vNxCn
    vNxVs := v.vNxVs
    vState := v.vState
    vInq := v.vInq
    vQ255 := v.vQ255 }

/-- **The changing words at `y` that exist before step 3** (the `MainOld` fields that read a `v*` parameter). -/
structure MainChgOld (p : MainP) (y : BS) : Prop where
  nxCn : bL.mem y (wa (mainSlot p.cn 2#u64) 24#u64) = p.vNxCn
  nxVs : bL.mem y (wa (mainSlot p.cn 3#u64) 24#u64) = p.vNxVs
  scTcb : bL.mem y (scTcbA p.sc) = p.vScTcb
  q255 : (bL.rqQ y (bL.cpu y) 255#u64).head = p.vQ255

/-- **The changing words of the new TCB `t`** (the `MainNew` fields that read a `v*` parameter). -/
structure MainChgNew (p : MainP) (y : BS) : Prop where
  tSlot0 : bL.mem y (slotIdx p.t 0#u64) = p.vS0a ∧ bL.mem y (wa (slotIdx p.t 0#u64) 8#u64) = p.vS0b
  tSlot1 : bL.mem y (slotIdx p.t 1#u64) = p.vS1a ∧ bL.mem y (wa (slotIdx p.t 1#u64) 8#u64) = p.vS1b
  tState : bL.mem y (stA p.t) = p.vState
  tMcp : bL.mem y (wa p.t 3440#u64) = p.vMcp
  tSc : bL.mem y (scA p.t) = p.vSc
  tInq : bL.mem y (inqA p.t) = p.vInq

/-- **The changing words at `y`.** -/
structure MainChg (p : MainP) (y : BS) : Prop extends MainChgOld p y, MainChgNew p y

/-- **`MainInv` gives its changing words.** -/
theorem MainInv.chg {H : Heap} {p : MainP} {y : BS} (inv : MainInv H p y) : MainChg p y where
  nxCn := inv.nxCn
  nxVs := inv.nxVs
  tSlot0 := inv.tSlot0
  tSlot1 := inv.tSlot1
  tState := inv.tState
  tMcp := inv.tMcp
  tSc := inv.tSc
  tInq := inv.tInq
  scTcb := inv.scTcb
  q255 := inv.q255

/-- **The new SC's pinned words**: its 128-byte window but the `TCB` word. -/
abbrev MainPinSc (p : MainP) (b : U64) : Prop :=
  p.sc.val ≤ b.val ∧ b.val < p.sc.val + 128 ∧ b.val ≠ p.sc.val + 24

/-- **The pinned words of `MainOld` but the new SC's**: the root SC's window, three root-TCB words, the idle TCB's `MCP`, the root-CNode slots `0 1 2 3 1000`, three node words and the two kernel-state words. -/
abbrev MainPinNoSc (p : MainP) (y : BS) (b : U64) : Prop :=
  (p.rsc.val ≤ b.val ∧ b.val < p.rsc.val + 128 ∧ b.val ≠ p.rsc.val + 8) ∨
  b.val = p.r.val + 3440 ∨ b.val = p.r.val + 3448 ∨ b.val = p.r.val + 3520 ∨
  b.val = p.idl.val + 3440 ∨
  (∃ k : Nat, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 1000) ∧
    (b.val = p.cn.val + 32 * k ∨ b.val = p.cn.val + 32 * k + 8)) ∨
  b = bL.nodeA y layout.node.CONSUMED ∨ b = bL.nodeA y layout.node.CUR_TIME ∨ b = bL.nodeA y layout.node.IDLE_SC ∨
  b = wa (bL.ksb y) layout.ks.DOMAIN_TIME ∨ b = wa (bL.ksb y) layout.ks.CUR_DOMAIN ∨
  b = bL.nodeA y layout.node.IDLE_THREAD ∨
  b.val = p.r.val + 3432 ∨ b.val = p.r.val + 3368

/-- **The pinned words of `MainOld`**: `MainPinSc` and `MainPinNoSc`. -/
abbrev MainPinOld (p : MainP) (y : BS) (b : U64) : Prop := MainPinSc p b ∨ MainPinNoSc p y b

/-- **The pinned words of `MainNew`**: the new TCB's words but the changing ones, and the two words of root-CNode slot 1001. -/
def MainPinNew (p : MainP) (b : U64) : Prop :=
  (p.t.val ≤ b.val ∧ b.val < p.t.val + 4096 ∧ b.val ≠ p.t.val ∧ b.val ≠ p.t.val + 8 ∧ b.val ≠ p.t.val + 32 ∧
      b.val ≠ p.t.val + 40 ∧ b.val ≠ p.t.val + 3328 ∧ b.val ≠ p.t.val + 3440 ∧ b.val ≠ p.t.val + 3464 ∧
      b.val ≠ p.t.val + 3592) ∨
  b.val = p.cn.val + 32 * 1001 ∨ b.val = p.cn.val + 32 * 1001 + 8

/-- **The pinned words**: `MainPinOld` and `MainPinNew`. -/
def MainPin (p : MainP) (y : BS) (b : U64) : Prop := MainPinOld p y b ∨ MainPinNew p b

/-- **The address-range facts `MainOld.of_writes` reads.** -/
structure MainFit (p : MainP) : Prop where
  tr : TcbAddr p.r
  ti : TcbAddr p.idl
  scFit : p.sc.val + 128 ≤ 2 ^ 64
  rscFit : p.rsc.val + 128 ≤ 2 ^ 64
  cnFit : p.cn.val + 2 ^ 18 ≤ 2 ^ 64

/-- **`MainInv` gives `MainFit`.** -/
theorem MainInv.fit {H : Heap} {p : MainP} {y : BS} (inv : MainInv H p y) : MainFit p where
  tr := inv.dRsc.tr
  ti := inv.dIdlR.ti
  scFit := inv.dSc.scFit
  rscFit := inv.dRsc.scFit
  cnFit := inv.dRsc.cnFit

/-- The two words of a refill: `rtA` / `raA` of ring slot `i < 2` of a 128-byte SC. -/
theorem rtA_raA_val {sc i : U64} (hs : sc.val % 8 = 0) (hf : sc.val + 128 ≤ 2 ^ 64) (hi : i.val < 2) :
    (rtA sc i).val = sc.val + 96 + i.val * 16 ∧ (raA sc i).val = sc.val + 104 + i.val * 16 := by
  have e1 : (core.num.U64.wrapping_mul i layout.sc.REFILL_SIZE).val = i.val * 16 := by
    have c : (layout.sc.REFILL_SIZE).val = 16 := by simp [layout.sc.REFILL_SIZE]
    rw [core.num.U64.wrapping_mul_val_eq, c]; simp [U64.size_def, U64.numBits]; omega
  have e2 : (wa sc layout.sc.REFILLS).val = sc.val + 96 := waL _ _ 96 (by simp [layout.sc.REFILLS]) (by omega)
  have e3 : (rtA sc i).val = sc.val + 96 + i.val * 16 := by
    unfold rtA; rw [waV (by rw [e1, e2]; omega), e1, e2]
  refine ⟨e3, ?_⟩
  unfold raA; rw [waL _ _ 8 (by simp) (by omega), e3]; omega

/-- A root-CNode slot's address. -/
theorem mainSlot_val {cn k : U64} (hf : cn.val + 32 * k.val < 2 ^ 64) (hk : k.val < 2 ^ 58) :
    (mainSlot cn k).val = cn.val + 32 * k.val := by
  have e1 : (core.num.U64.wrapping_mul k 32#u64).val = 32 * k.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  unfold mainSlot
  rw [waV (by rw [e1]; omega), e1]

/-- A TCB slot's address. -/
theorem slotIdx_val {u i : U64} (hf : u.val + 32 * i.val < 2 ^ 64) (hk : i.val < 2 ^ 58) :
    (slotIdx u i).val = u.val + 32 * i.val := by
  have e1 : (core.num.U64.wrapping_mul i 32#u64).val = 32 * i.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  unfold slotIdx
  rw [waV (by rw [e1]; omega), e1]

/-- **`MainOld` along a step** (module docstring): the pinned words are off the write set, the changed words hold their new values. -/
theorem MainOld.of_writes {H H' : Heap} {T : Set U64} {p : MainP} {v : MainV} {y y' : BS} {W : U64 → Prop}
    (inv : MainOld H p y) (w : WritesIn bst y y' W) (hW : ∀ b, Aligned b → W b → ¬ MainPinOld p y b)
    (hN : NodePlaced bst T y (bL.cpu y)) (fit : MainFit p) (hH : ∀ q ∈ H.scs, q ∈ H'.scs)
    (c : MainChgOld (p.withV v) y') : MainOld H' (p.withV v) y' := by
  have hk : bL.ksb y' = bL.ksb y := w.1
  have hc : bL.cpu y' = bL.cpu y := w.2.1
  have kp : ∀ b : U64, b.val % 8 = 0 → MainPinOld p y b → bL.mem y' b = bL.mem y b :=
    fun b h8 hp => w.2.2 b h8 (fun hw => hW b h8 hw hp)
  have hnA : ∀ o, bL.nodeA y' o = bL.nodeA y o := fun o => by
    unfold LawfulStore.nodeA; rw [hc, nodeAt_of_ksb hk]
  have hrf := fit.tr.fits
  have hr12 := fit.tr.align
  have hif := fit.ti.fits
  have hia := fit.ti.align
  have fsc := fit.scFit
  have frsc := fit.rscFit
  have fcn := fit.cnFit
  have c8 := inv.cnAl
  have s8 := inv.scAl
  have r8 := inv.rscAl
  have alW : ∀ u K : U64, u.val % 8 = 0 → K.val % 8 = 0 → Aligned (wa u K) := fun u K hu hK => by
    show (wa u K).val % 8 = 0
    rw [wa_valP]; omega
  have al : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (bL.nodeA y o) := fun o ho h8 =>
    nodeAt_aligned hN ho h8
  have alDT : Aligned (wa (bL.ksb y) layout.ks.DOMAIN_TIME) := alW _ _ inv.ksbAl (by simp [layout.ks.DOMAIN_TIME])
  have alCD : Aligned (wa (bL.ksb y) layout.ks.CUR_DOMAIN) := alW _ _ inv.ksbAl (by simp [layout.ks.CUR_DOMAIN])
  -- the pinned words by offset
  have sK : ∀ (b : U64) (n : Nat), b.val = p.sc.val + n → n % 8 = 0 → n < 128 → n ≠ 24 →
      bL.mem y' b = bL.mem y b := fun b n e h8 hl hn =>
    kp b (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have rsK : ∀ (b : U64) (n : Nat), b.val = p.rsc.val + n → n % 8 = 0 → n < 128 → n ≠ 8 →
      bL.mem y' b = bL.mem y b := fun b n e h8 hl hn =>
    kp b (by omega) (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  have rK : ∀ b : U64, (b.val = p.r.val + 3440 ∨ b.val = p.r.val + 3448 ∨ b.val = p.r.val + 3520) →
      b.val % 8 = 0 → bL.mem y' b = bL.mem y b := fun b h h8 =>
    kp b h8 (Or.inr (Or.inr (by rcases h with h | h | h <;> simp [h])))
  have iK : ∀ b : U64, b.val = p.idl.val + 3440 → b.val % 8 = 0 → bL.mem y' b = bL.mem y b := fun b h h8 =>
    kp b h8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have cK : ∀ (b : U64) (k : Nat), (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 1000) →
      (b.val = p.cn.val + 32 * k ∨ b.val = p.cn.val + 32 * k + 8) → b.val % 8 = 0 →
      bL.mem y' b = bL.mem y b := fun b k hk' h h8 =>
    kp b h8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk', h⟩)))))))
  have nK : ∀ o : U64, (o = layout.node.CONSUMED ∨ o = layout.node.CUR_TIME ∨ o = layout.node.IDLE_SC) →
      Aligned (bL.nodeA y o) → bL.mem y' (bL.nodeA y' o) = bL.mem y (bL.nodeA y o) := fun o ho ha => by
    rw [hnA]
    refine kp _ ha ?_
    rcases ho with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  have itK : bL.idleW y' = bL.idleW y := by
    show bL.mem y' (bL.nodeA y' layout.node.IDLE_THREAD) = bL.mem y (bL.nodeA y layout.node.IDLE_THREAD)
    rw [hnA]
    exact kp _ (al _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]))
      (by unfold MainPinOld MainPinSc MainPinNoSc; simp)
  have dtK : bL.mem y' (wa (bL.ksb y) layout.ks.DOMAIN_TIME) = bL.mem y (wa (bL.ksb y) layout.ks.DOMAIN_TIME) :=
    kp _ alDT (by unfold MainPinOld MainPinSc MainPinNoSc; simp)
  have cdK : bL.mem y' (wa (bL.ksb y) layout.ks.CUR_DOMAIN) = bL.mem y (wa (bL.ksb y) layout.ks.CUR_DOMAIN) :=
    kp _ alCD (by unfold MainPinOld MainPinSc MainPinNoSc; simp)
  -- address values
  have sw : ∀ K : U64, K.val % 8 = 0 → K.val < 128 → K.val ≠ 24 → bL.mem y' (wa p.sc K) = bL.mem y (wa p.sc K) :=
    fun K h8 hl hn => sK _ K.val (waV (by omega)) h8 hl hn
  have rsw : ∀ K : U64, K.val % 8 = 0 → K.val < 128 → K.val ≠ 8 → bL.mem y' (wa p.rsc K) = bL.mem y (wa p.rsc K) :=
    fun K h8 hl hn => rsK _ K.val (waV (by omega)) h8 hl hn
  have capK : ∀ k : U64, (k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 1000) →
      capA bst y' (mainSlot p.cn k) = capA bst y (mainSlot p.cn k) := fun k hk' => by
    have e := mainSlot_val (cn := p.cn) (k := k) (by omega) (by omega)
    have e8 : (wa (mainSlot p.cn k) 8#u64).val = (mainSlot p.cn k).val + 8 := waL _ _ 8 (by simp) (by omega)
    unfold capA
    rw [cK _ k.val hk' (Or.inl e) (by omega), cK _ k.val hk' (Or.inr (by omega)) (by omega)]
  have rt : ∀ i : U64, i.val < 2 → ∀ (e : U64), (e = rtA p.sc i ∨ e = raA p.sc i) →
      bL.mem y' e = bL.mem y e := fun i hi' e he => by
    have ev := rtA_raA_val (sc := p.sc) (i := i) s8 fsc hi'
    rcases he with rfl | rfl
    · exact sK _ (96 + i.val * 16) (by omega) (by omega) (by omega) (by omega)
    · exact sK _ (104 + i.val * 16) (by omega) (by omega) (by omega) (by omega)
  have rts : ∀ i : U64, i.val < 2 → ∀ (e : U64), (e = rtA p.rsc i ∨ e = raA p.rsc i) →
      bL.mem y' e = bL.mem y e := fun i hi' e he => by
    have ev := rtA_raA_val (sc := p.rsc) (i := i) r8 frsc hi'
    rcases he with rfl | rfl
    · exact rsK _ (96 + i.val * 16) (by omega) (by omega) (by omega) (by omega)
    · exact rsK _ (104 + i.val * 16) (by omega) (by omega) (by omega) (by omega)
  have hrt : ∀ K : U64, K.val % 8 = 0 → (K.val = 3440 ∨ K.val = 3448 ∨ K.val = 3520) →
      bL.mem y' (wa p.r K) = bL.mem y (wa p.r K) := fun K h8 h => by
    have e : (wa p.r K).val = p.r.val + K.val := waV (by omega)
    exact rK _ (by omega) (by omega)
  have hrt2 : ∀ K : U64, K.val % 8 = 0 → (K.val = 3432 ∨ K.val = 3368) →
      bL.mem y' (wa p.r K) = bL.mem y (wa p.r K) := fun K h8 h => by
    have e : (wa p.r K).val = p.r.val + K.val := waV (by omega)
    exact kp _ (by omega) (by
      unfold MainPinOld MainPinSc MainPinNoSc
      rcases h with h | h <;> simp [e, h])
  have iw : bL.mem y' (wa p.idl 3440#u64) = bL.mem y (wa p.idl 3440#u64) := by
    have e : (wa p.idl 3440#u64).val = p.idl.val + 3440 := waL _ _ 3440 (by simp) (by omega)
    exact iK _ e (by omega)
  refine
    { slFh := ?_, slTcb := ?_, slCn := ?_, slVs := ?_, slSc := ?_,
      nxCn := c.nxCn, nxVs := c.nxVs,
      rMcp := ?_, rPrio := ?_, rAff := ?_, rDom := ?_, rBntfn := ?_,
      scTcb := c.scTcb, scCore := ?_, scSpor := ?_, scPeriod := ?_, scMax := ?_, scHead := ?_, scTail := ?_,
      scR0 := ?_, scR1 := ?_,
      rscMax := ?_, rscMax0 := inv.rscMax0, rscMx2 := inv.rscMx2, rscHi2 := inv.rscHi2, rscTi2 := inv.rscTi2,
      rscHead := ?_, rscTail := ?_, rscPeriod := ?_, rscSpor := ?_, rscRh := ?_, rscRt := ?_,
      consumed := ?_, curTime := ?_, q255 := c.q255, idleSc := ?_, idleScNew := ?_, idleW := itK.trans inv.idleW, domTime := ?_, domTime0 := inv.domTime0,
      curDom := ?_, rscIn := hH _ inv.rscIn, scIn := hH _ inv.scIn, idlMcp := ?_,
      dScs := inv.dScs, scAl := inv.scAl, rscAl := inv.rscAl, sc0 := inv.sc0, rsc0 := inv.rsc0,
      cnAl := inv.cnAl, cn0 := inv.cn0, ksbAl := ?_ }
  · exact (capK 0#u64 (by simp)).trans inv.slFh
  · exact (capK 1#u64 (by simp)).trans inv.slTcb
  · exact (capK 2#u64 (by simp)).trans inv.slCn
  · exact (capK 3#u64 (by simp)).trans inv.slVs
  · exact (capK 1000#u64 (by simp)).trans inv.slSc
  · exact (hrt _ (by simp) (by simp)).trans inv.rMcp
  · exact (hrt _ (by simp) (by simp)).trans inv.rPrio
  · exact ((hrt _ (by simp) (by simp)).trans inv.rAff).trans hc.symm
  · exact (hrt2 _ (by simp) (by simp)).trans inv.rDom
  · exact (hrt2 _ (by simp) (by simp)).trans inv.rBntfn
  · exact ((sw _ (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])).trans inv.scCore).trans hc.symm
  · exact (sw _ (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC])).trans inv.scSpor
  · exact (sw _ (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans inv.scPeriod
  · exact (sw _ (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans inv.scMax
  · exact (sw _ (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])).trans inv.scHead
  · exact (sw _ (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL])).trans inv.scTail
  · exact ⟨(rt 0#u64 (by simp) _ (Or.inl rfl)).trans inv.scR0.1, (rt 0#u64 (by simp) _ (Or.inr rfl)).trans inv.scR0.2⟩
  · exact ⟨(rt 1#u64 (by simp) _ (Or.inl rfl)).trans inv.scR1.1, (rt 1#u64 (by simp) _ (Or.inr rfl)).trans inv.scR1.2⟩
  · exact (rsw _ (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans inv.rscMax
  · exact (rsw _ (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])).trans inv.rscHead
  · exact (rsw _ (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL])).trans inv.rscTail
  · exact (rsw _ (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans inv.rscPeriod
  · exact (rsw _ (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC])).trans inv.rscSpor
  · exact ⟨(rts p.hi (by have := inv.rscHi2; omega) _ (Or.inl rfl)).trans inv.rscRh.1,
      (rts p.hi (by have := inv.rscHi2; omega) _ (Or.inr rfl)).trans inv.rscRh.2⟩
  · exact ⟨(rts p.ti (by have := inv.rscTi2; omega) _ (Or.inl rfl)).trans inv.rscRt.1,
      (rts p.ti (by have := inv.rscTi2; omega) _ (Or.inr rfl)).trans inv.rscRt.2⟩
  · exact (nK _ (Or.inl rfl) (al _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))).trans inv.consumed
  · exact (nK _ (Or.inr (Or.inl rfl)) (al _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))).trans inv.curTime
  · exact fun h => inv.idleSc ((nK _ (Or.inr (Or.inr rfl)) (al _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]))).symm.trans h)
  · exact fun h => inv.idleScNew ((nK _ (Or.inr (Or.inr rfl)) (al _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]))).symm.trans h)
  · show bL.mem y' (wa (bL.ksb y') layout.ks.DOMAIN_TIME) = p.dtime
    rw [hk]; exact dtK.trans inv.domTime
  · show bL.mem y' (wa (bL.ksb y') layout.ks.CUR_DOMAIN) = p.dom
    rw [hk]; exact cdK.trans inv.curDom
  · exact iw ▸ inv.idlMcp
  · show (bL.ksb y').val % 8 = 0
    rw [hk]; exact inv.ksbAl

/-- **`MainNew` along a step** (module docstring). -/
theorem MainNew.of_writes {H : Heap} {p : MainP} {v : MainV} {y y' : BS} {W : U64 → Prop}
    (inv : MainNew H p y) (w : WritesIn bst y y' W) (hW : ∀ b, Aligned b → W b → ¬ MainPinNew p b)
    (c8 : p.cn.val % 8 = 0) (c : MainChgNew (p.withV v) y') : MainNew H (p.withV v) y' := by
  have hk : bL.ksb y' = bL.ksb y := w.1
  have hc : bL.cpu y' = bL.cpu y := w.2.1
  have kp : ∀ b : U64, b.val % 8 = 0 → MainPinNew p b → bL.mem y' b = bL.mem y b :=
    fun b h8 hp => w.2.2 b h8 (fun hw => hW b h8 hw hp)
  have M := inv.dRsc
  have ht := M.tt
  have htf := ht.fits
  have ht12 := ht.align
  have fcn := M.cnFit
  have tK : ∀ (b : U64) (n : Nat), b.val = p.t.val + n → n % 8 = 0 → n < 4096 →
      (n ≠ 0 ∧ n ≠ 8 ∧ n ≠ 32 ∧ n ≠ 40 ∧ n ≠ 3328 ∧ n ≠ 3440 ∧ n ≠ 3464 ∧ n ≠ 3592) →
      bL.mem y' b = bL.mem y b := fun b n e h8 hl hn => by
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hn
    exact kp b (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩)
  have cK : ∀ b : U64, (b.val = p.cn.val + 32 * 1001 ∨ b.val = p.cn.val + 32 * 1001 + 8) → b.val % 8 = 0 →
      bL.mem y' b = bL.mem y b := fun b h h8 => kp b h8 (Or.inr h)
  have tw : ∀ K : U64, K.val % 8 = 0 → K.val < 4096 →
      (K.val ≠ 0 ∧ K.val ≠ 8 ∧ K.val ≠ 32 ∧ K.val ≠ 40 ∧ K.val ≠ 3328 ∧ K.val ≠ 3440 ∧ K.val ≠ 3464 ∧ K.val ≠ 3592) →
      bL.mem y' (wa p.t K) = bL.mem y (wa p.t K) := fun K h8 hl hn =>
    tK _ K.val (waV (by omega)) h8 hl hn
  have capK : ∀ k : U64, k.val = 1001 →
      capA bst y' (mainSlot p.cn k) = capA bst y (mainSlot p.cn k) := fun k hk' => by
    have e := mainSlot_val (cn := p.cn) (k := k) (by omega) (by omega)
    have e8 : (wa (mainSlot p.cn k) 8#u64).val = (mainSlot p.cn k).val + 8 := waL _ _ 8 (by simp) (by omega)
    unfold capA
    rw [cK (mainSlot p.cn k) (Or.inl (by omega)) (by omega),
      cK (wa (mainSlot p.cn k) 8#u64) (Or.inr (by omega)) (by omega)]
  have slotT : ∀ i : U64, i.val = 2 ∨ i.val = 3 →
      bL.mem y' (slotIdx p.t i) = bL.mem y (slotIdx p.t i) ∧
      bL.mem y' (wa (slotIdx p.t i) 8#u64) = bL.mem y (wa (slotIdx p.t i) 8#u64) := fun i hi' => by
    have e := slotIdx_val (u := p.t) (i := i) (by omega) (by omega)
    have e8 : (wa (slotIdx p.t i) 8#u64).val = (slotIdx p.t i).val + 8 := waL _ _ 8 (by simp) (by omega)
    exact ⟨tK _ (32 * i.val) (by omega) (by omega) (by omega) (by omega),
      tK _ (32 * i.val + 8) (by omega) (by omega) (by omega) (by omega)⟩
  refine
    { slNew := ?_, tSlot0 := c.tSlot0, tSlot1 := c.tSlot1, tSlot2 := ?_, tSlot3 := ?_,
      tState := c.tState, tMcp := c.tMcp, tSc := c.tSc, tYield := ?_, tFlags := ?_, tAff := ?_, tInq := c.tInq,
      tRunVcpu := ?_, tVcpu := ?_, tDom := ?_,
      tIn := inv.tIn, tcbs := inv.tcbs,
      dRsc := M.node_congr hk hc, dSc := inv.dSc.node_congr hk hc, dIdlR := inv.dIdlR.node_congr hk hc,
      dIdlS := inv.dIdlS.node_congr hk hc, ksDT := ?_, ksCD := ?_ }
  · exact (capK 1001#u64 (by simp)).trans inv.slNew
  · exact ⟨(slotT 2#u64 (by simp)).1.trans inv.tSlot2.1, (slotT 2#u64 (by simp)).2.trans inv.tSlot2.2⟩
  · exact ⟨(slotT 3#u64 (by simp)).1.trans inv.tSlot3.1, (slotT 3#u64 (by simp)).2.trans inv.tSlot3.2⟩
  · exact (tw _ (by simp) (by simp) (by simp)).trans inv.tYield
  · exact (tw _ (by simp) (by simp) (by simp)).trans inv.tFlags
  · exact ((tw _ (by simp) (by simp) (by simp)).trans inv.tAff).trans hc.symm
  · exact (tw _ (by simp) (by simp) (by simp)).trans inv.tRunVcpu
  · dsimp only [MainP.withV]
    have h := inv.tVcpu
    unfold vcpu.bound at h ⊢
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec] at h ⊢
    simp only [lift, bind_ok, LawfulStore.read_eq] at h ⊢
    rw [tw _ (by simp) (by simp) (by simp)]; exact h
  · exact (tw _ (by simp) (by simp) (by simp)).trans inv.tDom
  · show KsDisj (wa (bL.ksb y') layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn
    rw [hk]; exact inv.ksDT
  · show KsDisj (wa (bL.ksb y') layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn
    rw [hk]; exact inv.ksCD

/-- **`MainInv` along a step**: `MainOld.of_writes` and `MainNew.of_writes`. -/
theorem MainInv.of_writes {H : Heap} {T : Set U64} {p : MainP} {v : MainV} {y y' : BS} {W : U64 → Prop}
    (inv : MainInv H p y) (w : WritesIn bst y y' W) (hW : ∀ b, Aligned b → W b → ¬ MainPin p y b)
    (hN : NodePlaced bst T y (bL.cpu y)) (c : MainChg (p.withV v) y') : MainInv H (p.withV v) y' :=
  { toMainOld := MainOld.of_writes inv.toMainOld w (fun b ab hb hp => hW b ab hb (Or.inl hp)) hN inv.fit
      (fun _ h => h) c.toMainChgOld
    toMainNew := MainNew.of_writes inv.toMainNew w (fun b ab hb hp => hW b ab hb (Or.inr hp)) inv.cnAl
      c.toMainChgNew }

end Fl4ProofsA64.P3
