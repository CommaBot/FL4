import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aMainInv
import Fl4ProofsA64.P3.S1aMainOfW
import Fl4ProofsA64.P3.A64WitW1A
import Fl4ProofsA64.P3.ScSchedA

/-!
P3 (aarch64, W36 slot 4): **`W3` is apart from the words `MainOld` pins and from the four words that change** (`W3_apart_old`; the `hW` of `MainOld.of_writes`).
On the main line every address is a boot literal (the root thread `RTb`, the root SC `SCb`, the root CNode `RRb`, the new SC `UTb`, the kernel base `KB`, the idle TCB `IB`, core `0`), so the case split is arithmetic: each word of `W3` (`stA r`, `FAULT_IP` of `r`, the node words, the source / destination slots, the window of `t`, `dpA` of a TCB, `nx + 16`) against each pinned word.
Premises: the boot positions of the parameters (`hr` … `hidl`), the arch facts (`ksb y = KB`, `cpu y = 0`), the window of `t` (`Post3.addr`), the TCB set `{idl, r}` of the entry heap, and `hnx` (`nx + 16` of the source's old successor is apart; from `nx ∈ OS` and `w1OS_val`, `W3_nx16` below).
No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The four words of `MainOld` that change along the line** (as addresses). -/
def MainChgOldAddr (p : MainP) (y : BS) (b : U64) : Prop :=
  b = wa (mainSlot p.cn 2#u64) 24#u64 ∨ b = wa (mainSlot p.cn 3#u64) 24#u64 ∨ b = scTcbA p.sc ∨
  b = bL.nodeAt y (bL.cpu y) (rqOff 255#u64)

theorem tcbAddr_lit {u : U64} {n : Nat} (hu : u.val = n) (h0 : n ≠ 0) (h4 : n % 4096 = 0) (hf : n + 4096 ≤ 2 ^ 64) : TcbAddr u :=
  { ne0 := fun e => h0 (by rw [e] at hu; simpa using hu.symm), align := by rw [hu]; exact h4, fits := by rw [hu]; exact hf }

/-- **Boot positions of the parameters and arch facts** (module docstring). -/
structure W3Geo (p : MainP) (cf : Tcb3Cfg) (s y : BS) : Prop where
  hk : cf.k = 53#u64
  hd : cf.d = 1001#u64
  hr : p.r = bwv RTb
  hcn : p.cn = bwv RRb
  hrsc : p.rsc = bwv SCb
  hsc : p.sc = bwv UTb
  hidl : p.idl.val = IBn
  hksb : bL.ksb y = KB
  hcpu : bL.cpu y = 0#u64
  hks : bL.ksb s = bL.ksb y
  hcs : bL.cpu s = bL.cpu y
  ht4 : p.t.val % 4096 = 0
  htlo : UTb + 128 ≤ p.t.val
  hthi : p.t.val + 4096 ≤ UTb + 2 ^ 20

section geo
variable {p : MainP} {cf : Tcb3Cfg} {s y : BS} (G : W3Geo p cf s y)
include G

theorem W3Geo.vr : p.r.val = RTb := by rw [G.hr]; exact vRT
theorem W3Geo.vcn : p.cn.val = RRb := by rw [G.hcn]; exact vRR
theorem W3Geo.vrsc : p.rsc.val = SCb := by rw [G.hrsc]; exact vSC
theorem W3Geo.vsc : p.sc.val = UTb := by rw [G.hsc]; exact vUT
theorem W3Geo.vk : (bL.ksb y).val = KBn := by rw [G.hksb]; exact kbv

/-- A node word of the state `y` (core `0`): `KB + 223488 + o`. -/
theorem W3Geo.nv {o : U64} (ho : o.val < 4288) : (bL.nodeAt y (bL.cpu y) o).val = KBn + 223488 + o.val := by
  have hf : (bL.ksb y).val + ksSizeA ≤ 2 ^ 64 := by rw [G.vk]; unfold ksSizeA; norm_num
  have hc : (bL.cpu y).val < 128 := by rw [G.hcpu]; simp
  rw [Fl4ProofsA64.P3.Sched.nodeAt_valSc hf hc ho, G.vk, G.hcpu]; simp

theorem W3Geo.nsy (o : U64) : bL.nodeAt s (bL.cpu s) o = bL.nodeAt y (bL.cpu y) o := by
  rw [G.hcs, nodeAt_of_ksb G.hks]

/-- The node words of the state after the entry prefix (`rcPre s p.r`) are the state `y`'s. -/
theorem W3Geo.nsr (o : U64) : bL.nodeAt (rcPre s p.r) (bL.cpu (rcPre s p.r)) o = bL.nodeAt y (bL.cpu y) o := by
  unfold rcPre
  rw [LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr ..), G.nsy]

end geo

section pinnum
variable {p : MainP} {cf : Tcb3Cfg} {s y : BS} (G : W3Geo p cf s y)
include G

/-- **The pinned words of `MainOld` as numbers** (boot positions). -/
theorem W3Geo.pin_num {b : U64} (h : MainPinOld p y b) :
    (UTb ≤ b.val ∧ b.val < UTb + 128 ∧ b.val ≠ UTb + 24) ∨ (SCb ≤ b.val ∧ b.val < SCb + 128) ∨
    b.val = RTb + 3440 ∨ b.val = RTb + 3448 ∨ b.val = RTb + 3520 ∨ b.val = IBn + 3440 ∨
    b.val = RRb ∨ b.val = RRb + 8 ∨ b.val = RRb + 32 ∨ b.val = RRb + 40 ∨ b.val = RRb + 64 ∨ b.val = RRb + 72 ∨
    b.val = RRb + 96 ∨ b.val = RRb + 104 ∨ b.val = RRb + 32000 ∨ b.val = RRb + 32008 ∨
    b.val = KBn + 223488 + 40 ∨ b.val = KBn + 223488 + 48 ∨ b.val = KBn + 223488 + 32 ∨
    b.val = KBn + 16 ∨ b.val = KBn + 8 ∨ b.val = KBn + 223488 + 8 ∨
    b.val = RTb + 3432 ∨ b.val = RTb + 3368 := by
  have vsc := G.vsc
  have vrsc := G.vrsc
  have vr := G.vr
  have vk := G.vk
  have hid := G.hidl
  have vcn := G.vcn
  have nA : ∀ o : U64, o.val < 4288 → (bL.nodeA y o).val = KBn + 223488 + o.val := fun o ho => G.nv ho
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | h | h | h | h | ⟨k, hk, hb⟩ | h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;> rcases hb with hb | hb <;> omega
  · have := nA layout.node.CONSUMED (by simp); rw [h]; simp at this ⊢; omega
  · have := nA layout.node.CUR_TIME (by simp); rw [h]; simp at this ⊢; omega
  · have := nA layout.node.IDLE_SC (by simp); rw [h]; simp at this ⊢; omega
  · have : b.val = KBn + 16 := by
      rw [h, waL _ _ 16 (by simp) (by rw [vk]; norm_num), vk]
    omega
  · have : b.val = KBn + 8 := by
      rw [h, waL _ _ 8 (by simp) (by rw [vk]; norm_num), vk]
    omega
  · have := nA layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]); rw [h]
    simp [layout.node.IDLE_THREAD] at this ⊢; omega
  · omega
  · omega

/-- **The four changing words of `MainOld` as numbers.** -/
theorem W3Geo.chg_num {b : U64} (h : MainChgOldAddr p y b) :
    b.val = RRb + 64 + 24 ∨ b.val = RRb + 96 + 24 ∨ b.val = UTb + 24 ∨ b.val = KBn + 223488 + 4256 := by
  have vsc := G.vsc
  have vcn := G.vcn
  have hmain : ∀ k : U64, k.val < 8192 → (mainSlot p.cn k).val = RRb + 32 * k.val := fun k hk => by
    rw [mainSlot_val (by rw [vcn]; omega) (by omega), vcn]
  have rq : (rqOff 255#u64).val = 4256 := by unfold rqOff w64; rfl
  rcases h with h | h | h | h
  · have e := hmain 2#u64 (by simp)
    have hv : b.val = RRb + 64 + 24 := by
      rw [h, waL _ _ 24 (by simp) (by rw [e]; norm_num), e]; norm_num
    omega
  · have e := hmain 3#u64 (by simp)
    have hv : b.val = RRb + 96 + 24 := by
      rw [h, waL _ _ 24 (by simp) (by rw [e]; norm_num), e]; norm_num
    omega
  · have hv : b.val = UTb + 24 := by
      rw [h, scTcbA, waL _ _ 24 (by simp [layout.sc.TCB]) (by rw [vsc]; norm_num), vsc]
    omega
  · have hv : b.val = KBn + 223488 + 4256 := by
      rw [h, G.nv (by rw [rq]; norm_num), rq]
    omega

end pinnum

/-- **The words of `W3` as numbers** (the case split of `W3`, every address a boot literal but the window of `t`). -/
def W3Num (t : U64) (b : U64) : Prop :=
  b.val = RTb + 3328 ∨ b.val = RTb + 528 ∨ b.val = RTb + 3584 ∨ b.val = IBn + 3584 ∨
  b.val = KBn + 223488 + 16 ∨ b.val = KBn + 223488 + 80 ∨ b.val = KBn + 223488 + 56 ∨ b.val = KBn + 223488 + 120 ∨
  b.val = KBn + 223488 + 128 ∨ b.val = KBn + 223488 + 88 ∨
  b.val = RRb + 1696 ∨ b.val = RRb + 1704 ∨ b.val = RRb + 1720 ∨
  b.val = RRb + 32032 ∨ b.val = RRb + 32040 ∨ b.val = RRb + 32048 ∨ b.val = RRb + 32056 ∨
  (t.val ≤ b.val ∧ b.val < t.val + 4096)

section apart
variable {p : MainP} {cf : Tcb3Cfg} {s y : BS} (G : W3Geo p cf s y)
include G

/-- **A word of `W3Num` is no pinned and no changing word** (the arithmetic). -/
theorem W3Geo.apart_of_num {b : U64} (hn : W3Num p.t b) : ¬ MainPinOld p y b ∧ ¬ MainChgOldAddr p y b := by
  have tlo := G.htlo
  have thi := G.hthi
  refine ⟨fun hp => ?_, fun hc => ?_⟩
  · have := G.pin_num hp
    clear hp
    unfold W3Num at hn
    omega
  · have := G.chg_num hc
    unfold W3Num at hn
    omega

/-- **`W3` as numbers, but the PREV word of the old successor** (`nx + 16`). -/
theorem W3Geo.num_of_W3 {H : Heap} (hT : ∀ u, H u = some .tcb → u = p.idl ∨ u = p.r) {b : U64} (h : W3 s p.r p.cn p.t cf H b)
    (hnx : ¬ ∃ nx : U64, nx ≠ 0#u64 ∧ nx = nxA bst (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn cf) ∧
      b = wa nx 16#u64) :
    W3Num p.t b := by
  have vr := G.vr
  have vcn := G.vcn
  have vk := G.vk
  have hid := G.hidl
  have ar : TcbAddr p.r := tcbAddr_lit vr (by norm_num) (by norm_num) (by norm_num)
  have ai : TcbAddr p.idl := tcbAddr_lit hid (by norm_num) (by norm_num) (by norm_num)
  have sl : ∀ k : U64, k.val < 8192 → (mainSlot p.cn k).val = RRb + 32 * k.val := fun k hk => by
    rw [mainSlot_val (by rw [vcn]; omega) (by omega), vcn]
  have s53 : (tcbSrc p.cn cf).val = RRb + 1696 := by
    have e := sl 53#u64 (by simp)
    unfold tcbSrc
    rw [G.hk]
    show (mainSlot p.cn 53#u64).val = _
    rw [e]; simp
  have s1001 : (tcbDst p.cn cf).val = RRb + 32032 := by
    have e := sl 1001#u64 (by simp)
    unfold tcbDst
    rw [G.hd]
    show (mainSlot p.cn 1001#u64).val = _
    rw [e]; simp
  have nw : ∀ o : U64, o.val < 4288 → (bL.nodeAt (rcPre s p.r) (bL.cpu (rcPre s p.r)) o).val = KBn + 223488 + o.val := fun o ho => by
    rw [G.nsr, G.nv ho]
  have hksr : bL.ksb (rcPre s p.r) = bL.ksb s := LawfulStore.ksb_wr ..
  have hkw : bL.ksb (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART) = bL.ksb (rcPre s p.r) := LawfulStore.ksb_wr ..
  have nwv : (nwA bst (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART)).val = KBn + 223488 + 88 := by
    have hf : (bL.ksb (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART)).val + ksSizeA ≤ 2 ^ 64 := by
      rw [hkw, hksr, G.hks, vk]; unfold ksSizeA; norm_num
    unfold nwA
    rw [Fl4ProofsA64.P3.Sched.nodeAt_valSc hf (by simp) (by simp), hkw, hksr, G.hks, vk]; simp
  unfold W3Num
  rcases h with h | h | h | h | h
  · have hv : b.val = RTb + 3328 := by rw [h, vStA ar, vr]
    omega
  · have hv : b.val = KBn + 223488 + 16 := by rw [h, nw _ (by simp)]; simp
    omega
  · have hv : b.val = RTb + 528 := by
      rw [h, Endp.regA_val ar (by simp [layout.reg.FAULT_IP]), vr]; simp [layout.reg.FAULT_IP]
    omega
  · have hv : ∀ o : U64, b = bL.nodeA (rcPre s p.r) o → o.val < 4288 → b.val = KBn + 223488 + o.val := fun o e ho => by
      rw [e]; unfold LawfulStore.nodeA; exact nw o ho
    rcases h with h | h | h | h | h
    · have := hv _ h (by simp); simp at this; omega
    · have := hv _ h (by simp); simp at this; omega
    · have := hv _ h (by simp); simp at this; omega
    · have := hv _ h (by simp); simp at this; omega
    · have := hv _ h (by simp); simp at this; omega
  · rcases h with h | h | h | ⟨h0, h⟩ | ⟨i, hi, h⟩ | ⟨-, h1, h2⟩ | h | ⟨u, hu, h⟩
    · have hv : b.val = RRb + 1696 := by rw [h, s53]
      omega
    · have hv : b.val = RRb + 1704 := by rw [h, waL _ _ 8 (by simp) (by rw [s53]; norm_num), s53]
      omega
    · have hv : b.val = RRb + 1720 := by rw [h, waL _ _ 24 (by simp) (by rw [s53]; norm_num), s53]
      omega
    · exact absurd ⟨_, h0, rfl, h⟩ hnx
    · have : i = 0 := by omega
      subst this
      have hd0 : djA p.cn cf.d 0 = tcbDst p.cn cf := by
        unfold djA tcbDst; rw [G.hd]; rfl
      rw [hd0] at h
      rcases h with h | h | h | h
      · have hv : b.val = RRb + 32032 := by rw [h, s1001]
        omega
      · have hv : b.val = RRb + 32040 := by rw [h, waL _ _ 8 (by simp) (by rw [s1001]; norm_num), s1001]
        omega
      · have hv : b.val = RRb + 32048 := by rw [h, waL _ _ 16 (by simp) (by rw [s1001]; norm_num), s1001]
        omega
      · have hv : b.val = RRb + 32056 := by rw [h, waL _ _ 24 (by simp) (by rw [s1001]; norm_num), s1001]
        omega
    · simp at h2; omega
    · have hv : b.val = KBn + 223488 + 88 := by rw [h, nwv]
      omega
    · rcases hT u hu with rfl | rfl
      · have hv : b.val = IBn + 3584 := by
          rw [h, dpA_val' (by rw [hid]; norm_num), hid]
        omega
      · have hv : b.val = RTb + 3584 := by
          rw [h, dpA_val' (by rw [vr]; norm_num), vr]
        omega

end apart

section nxsec
variable {p : MainP} {cf : Tcb3Cfg} {s y : BS} (G : W3Geo p cf s y)
include G

/-- **The PREV word of an `OS` slot is no pinned and no changing word** (`nx + 16`, `nx ∈ w1OS`; the four shapes of `w1OS_val`). -/
theorem W3Geo.nx16 {x : U64} (hx : x ∈ w1OS KB IB 1) :
    ¬ (MainPinOld p y (wa x 16#u64) ∨ MainChgOldAddr p y (wa x 16#u64)) := by
  have hib := ibv
  have hkb := kbv
  have hkR := lay1.kbR
  have hiR := lay1.ibR
  rintro (hp | hc)
  · have hn := G.pin_num hp
    clear hp
    rcases w1OS_val lay1 hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
  · have hn := G.chg_num hc
    rcases w1OS_val lay1 hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega
    · have e : (wa x 16#u64).val = x.val + 16 := waL _ _ 16 (by simp) (by omega)
      omega

/-- **`W3` is apart from the pinned and the changing words of `MainOld`** (the `hW` of `MainOld.of_writes`; module docstring). `hnx`: the source's old successor, if non-null, is an `OS` slot (`MdbST`). -/
theorem W3Geo.apart_old {H : Heap} (hT : ∀ u, H u = some .tcb → u = p.idl ∨ u = p.r)
    (hnx : nxA bst (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn cf) ≠ 0#u64 →
      nxA bst (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn cf) ∈ w1OS KB IB 1)
    {b : U64} (h : W3 s p.r p.cn p.t cf H b) : ¬ MainPinOld p y b ∧ ¬ MainChgOldAddr p y b := by
  by_cases hx : ∃ nx : U64, nx ≠ 0#u64 ∧ nx = nxA bst (bL.wr (rcPre s p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn cf) ∧
      b = wa nx 16#u64
  · obtain ⟨nx, h0, he, hb⟩ := hx
    subst hb
    have hm : nx ∈ w1OS KB IB 1 := he ▸ hnx (he ▸ h0)
    exact ⟨fun hp => G.nx16 hm (Or.inl hp), fun hc => G.nx16 hm (Or.inr hc)⟩
  · exact G.apart_of_num (G.num_of_W3 hT h hx)

end nxsec

end

end Fl4ProofsA64.P3
