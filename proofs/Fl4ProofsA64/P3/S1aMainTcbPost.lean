import Fl4ProofsA64.P3.S1aActUtPreGeom
import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aMainDisj

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **block C of main-line step 3**: the Retype's footprint misses the words the run reads (`tcb_foot_out`), and the new thread's words and the two slots pass the tail (`tcb_post_y`).

* **`tcb_foot_out`** (C1): under `TcbGeom` every word of `RFw'` at the new TCB `t` (the source slot's words, the old successor's `PREV`, the destination slot, the window, the debug words) is outside `RcFoot c`, is not `maxA sc`, and is not the node's `CONSUMED` word.
* **`tcb_post_y`** (C2): `WinT`, `TcbInit0` and the two caps survive the tail `q → y` that writes only `stA c` and `SchedResW`.
Premises: `TcbGeom` (hypotheses). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **C1: the Retype's footprint avoids the words the run reads** (module docstring). -/
theorem tcb_foot_out {s : BS} {H : Heap} {c sc cn t nx : U64} {cf : Tcb3Cfg} (G : TcbGeom s H c sc cn t nx) :
    ∀ b, RFw' bst H (bL.wr s (stA c) sched.TS_RESTART) (WKA 1#u64) (tcbSrc cn cf) nx t 12#u64 (djA cn cf.d) 1 b →
      ¬ RcFoot bst c s b ∧ b ≠ maxA sc ∧ b ≠ bL.nodeA s layout.node.CONSUMED := by
  intro b hR
  have hc := G.tc
  have hcf := hc.fits
  have hca' : c.val % 4096 = 0 := by simpa using hc.align
  have tta : t.val % 4096 = 0 := by simpa using G.tt.align
  have cnF := G.cnFit
  have scF := G.scFit
  have hk8 := cf.klt
  have hd8 := cf.dlt
  have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have vs : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    unfold tcbSrc; rw [waV (by rw [mk]; omega), mk]
  have vs8 : (wa (tcbSrc cn cf) 8#u64).val = cn.val + 32 * cf.k.val + 8 := by
    rw [waV (by rw [vs]; simp; omega), vs]; simp
  have vs24 : (wa (tcbSrc cn cf) 24#u64).val = cn.val + 32 * cf.k.val + 24 := by
    rw [waV (by rw [vs]; simp; omega), vs]; simp
  have e0 : wa cf.d ⟨BitVec.ofNat 64 0⟩ = cf.d := by
    apply UScalar.eq_of_val_eq
    rw [wa_valP]
    have : (⟨BitVec.ofNat 64 0⟩ : U64).val = 0 := rfl
    rw [this, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hd0 : djA cn cf.d 0 = slotIdx cn cf.d := by
    unfold djA; rw [e0]
  have vd : (slotIdx cn cf.d).val = cn.val + 32 * cf.d.val := by
    rw [slotIdx_valG (by omega)]
  have vd8 : (wa (slotIdx cn cf.d) 8#u64).val = cn.val + 32 * cf.d.val + 8 := by
    rw [waV (by rw [vd]; simp; omega), vd]; simp
  have vd16 : (wa (slotIdx cn cf.d) 16#u64).val = cn.val + 32 * cf.d.val + 16 := by
    rw [waV (by rw [vd]; simp; omega), vd]; simp
  have vd24 : (wa (slotIdx cn cf.d) 24#u64).val = cn.val + 32 * cf.d.val + 24 := by
    rw [waV (by rw [vd]; simp; omega), vd]; simp
  have vmax : (maxA sc).val = sc.val + 72 := by
    unfold maxA; rw [waV (by simp [layout.sc.REFILL_MAX]; omega)]; simp [layout.sc.REFILL_MAX]
  have cons_lt : (layout.node.CONSUMED).val < 4288 := by simp [layout.node.CONSUMED]
  have dbg_lt : (layout.node.DEBUG_TCBS).val < 4288 := by simp [layout.node.DEBUG_TCBS]
  have dbg_ne : layout.node.DEBUG_TCBS ≠ layout.node.CONSUMED := by simp [layout.node.DEBUG_TCBS, layout.node.CONSUMED]
  -- a word of a region: the three goals from "off `c`'s window, off every node word, off `sc`"
  have fin : ∀ b' : U64,
      (∀ K : Nat, (K = 0 ∨ K = 8 ∨ K = 64 ∨ K = 72 ∨ K = 3328 ∨ K = 3456 ∨ K = 3464 ∨ K = 3472 ∨ K = 3512 ∨ K = 3592) → b'.val ≠ c.val + K) →
      (∀ o : U64, o.val < 4288 → b' ≠ bL.nodeAt s (bL.cpu s) o) →
      b'.val ≠ sc.val + 72 → ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := by
    intro b' h1 h2 h3
    refine ⟨fun h => ?_, fun e => h3 (by rw [e, vmax]), fun e => h2 _ cons_lt e⟩
    rcases rcFoot_val' hc h with ⟨K, hK, hl⟩ | ⟨o, ho, -, hb⟩
    · exact h1 K hl hK
    · exact h2 o ho hb
  have cnReg : ∀ b' : U64, cn.val ≤ b'.val → b'.val < cn.val + 2 ^ 18 →
      ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := fun b' l1 l2 => by
    refine fin b' (fun K hl e => ?_) (fun o ho e => ?_) (fun e => ?_)
    · have := G.cnc; omega
    · have := G.ncn o ho; rw [← e] at this; omega
    · have := G.cnsc; omega
  have tReg : ∀ b' : U64, t.val ≤ b'.val → b'.val < t.val + 4096 →
      ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := fun b' l1 l2 => by
    refine fin b' (fun K hl e => ?_) (fun o ho e => ?_) (fun e => ?_)
    · have := G.tct; omega
    · have := G.nt o ho; rw [← e] at this; omega
    · have := G.sct; omega
  have uReg : ∀ u b' : U64, H u = some .tcb → u.val ≤ b'.val → b'.val < u.val + 4096 →
      (∀ K : Nat, (K = 0 ∨ K = 8 ∨ K = 64 ∨ K = 72 ∨ K = 3328 ∨ K = 3456 ∨ K = 3464 ∨ K = 3472 ∨ K = 3512 ∨ K = 3592) → b'.val ≠ c.val + K) →
      ¬ RcFoot bst c s b' ∧ b' ≠ maxA sc ∧ b' ≠ bL.nodeA s layout.node.CONSUMED := fun u b' hu l1 l2 hK => by
    refine fin b' hK (fun o ho e => ?_) (fun e => ?_)
    · have := G.tcbN u hu o ho; rw [← e] at this; omega
    · have := G.tcbSc u hu; omega
  rcases hR with h | h | h | ⟨hn0, h⟩ | ⟨i, hi, h⟩ | ⟨-, h1, h2⟩ | h | ⟨u, hu, h⟩
  · exact cnReg b (by rw [h, vs]; omega) (by rw [h, vs]; omega)
  · exact cnReg b (by rw [h, vs8]; omega) (by rw [h, vs8]; omega)
  · exact cnReg b (by rw [h, vs24]; omega) (by rw [h, vs24]; omega)
  · rcases G.nxOk with e | ⟨l1, l2⟩ | ⟨u, i, hu, hi, hv⟩
    · exact absurd e hn0
    · have v16 : (wa nx 16#u64).val = nx.val + 16 := waV (by simp; omega)
      exact cnReg b (by rw [h, v16]; omega) (by rw [h, v16]; omega)
    · have ua : u.val % 4096 = 0 := by simpa using (G.tcbs u hu).align
      have v16 : (wa nx 16#u64).val = nx.val + 16 := waV (by have := (G.tcbs u hu).fits; simp; omega)
      refine uReg u b hu (by rw [h, v16]; omega) (by rw [h, v16]; omega) (fun K hl e => ?_)
      rw [h, v16] at e
      omega
  · have i0 : i = 0 := by omega
    subst i0
    rw [hd0] at h
    rcases h with h | h | h | h
    · exact cnReg b (by rw [h, vd]; omega) (by rw [h, vd]; omega)
    · exact cnReg b (by rw [h, vd8]; omega) (by rw [h, vd8]; omega)
    · exact cnReg b (by rw [h, vd16]; omega) (by rw [h, vd16]; omega)
    · exact cnReg b (by rw [h, vd24]; omega) (by rw [h, vd24]; omega)
  · exact tReg b h1 (by simpa using h2)
  · -- the debug node word
    have hnw : b = bL.nodeAt s (bL.cpu s) layout.node.DEBUG_TCBS := by
      rw [h]
      unfold nwA
      rw [nodeAt_of_ksb (LawfulStore.ksb_wr ..), G.cpu0]
    refine ⟨fun hF => ?_, fun e => ?_, fun e => ?_⟩
    · rcases rcFoot_val' hc hF with ⟨K, hK, hl⟩ | ⟨o, ho, hne, hb⟩
      · have := G.nc _ dbg_lt; rw [← hnw] at this; omega
      · exact G.ninj _ _ dbg_lt ho (fun e' => hne e'.symm) (hnw.symm.trans hb)
    · have := G.nsc _ dbg_lt; rw [← hnw] at this; rw [e, vmax] at this; omega
    · exact G.ninj _ _ dbg_lt cons_lt dbg_ne (hnw.symm.trans e)
  · have ua : u.val % 4096 = 0 := by simpa using (G.tcbs u hu).align
    have vdp : (dpA u).val = u.val + 3584 := by
      unfold dpA; rw [waV (by have := (G.tcbs u hu).fits; simp; omega)]; simp
    refine uReg u b hu (by rw [h, vdp]; omega) (by rw [h, vdp]; omega) (fun K hl e => ?_)
    rw [h, vdp] at e
    omega

/-- **C2: the new thread's words and the two slots pass the tail `q → y`** (module docstring). -/
theorem tcb_post_y {H : Heap} {c sc cn t nx UT nfi : U64} {cf : Tcb3Cfg} {s q y : BS}
    (Gm : TcbGeom (rcPre s c) H c sc cn t nx)
    (win : WinT bst q t 12#u64 1) (zero : TcbInit0 bst q t)
    (src : capA bst q (tcbSrc cn cf) = .Untyped UT cf.sb (core.num.U64.wrapping_sub (core.num.U64.wrapping_add t 4096#u64) UT) false)
    (cap : capA bst q (tcbDst cn cf) = .Thread t)
    (tail : WritesIn bst q y (fun b => b = stA c ∨ SchedResW (rcPre s c) b)) :
    WinT bst y t 12#u64 1 ∧ TcbInit0 bst y t ∧
    capA bst y (tcbSrc cn cf) = .Untyped UT cf.sb (core.num.U64.wrapping_sub (core.num.U64.wrapping_add t 4096#u64) UT) false ∧
    capA bst y (tcbDst cn cf) = .Thread t := by
  have hc := Gm.tc
  have hcf := hc.fits
  have hca' : c.val % 4096 = 0 := by simpa using hc.align
  have tta : t.val % 4096 = 0 := by simpa using Gm.tt.align
  have cnF := Gm.cnFit
  have cnA := Gm.cnAl
  have vst := vStA hc
  have keep : ∀ b : U64, Aligned b → ((t.val ≤ b.val ∧ b.val < t.val + 4096) ∨ (cn.val ≤ b.val ∧ b.val < cn.val + 2 ^ 18)) →
      bL.mem y b = bL.mem q b := by
    intro b ab hb
    refine tail.2.2 b ab ?_
    have nodeOut : ∀ o : U64, o.val < 4288 → b = bL.nodeA (rcPre s c) o → False := fun o ho e => by
      have e2 : b = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o := e
      have n1 := Gm.nt o ho
      have n2 := Gm.ncn o ho
      rw [← e2] at n1 n2
      omega
    rintro (e | e)
    · have h1 := Gm.tct
      have h2 := Gm.cnc
      rw [e, vst] at hb
      omega
    · unfold SchedResW at e
      rcases e with e | e | e | e | e <;>
        exact nodeOut _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
          layout.node.IPI_PENDING_HI]) e
  have capKeep : ∀ x : U64, cn.val ≤ x.val → x.val + 16 ≤ cn.val + 2 ^ 18 → x.val % 8 = 0 →
      capA bst y x = capA bst q x := fun x l1 l2 l3 => by
    have x8 : (wa x 8#u64).val = x.val + 8 := waV (by simp; omega)
    unfold capA
    rw [keep x (by unfold Aligned; omega) (Or.inr ⟨by omega, by omega⟩),
      keep (wa x 8#u64) (by unfold Aligned; omega) (Or.inr ⟨by omega, by omega⟩)]
  have hk8 := cf.klt
  have hd8 := cf.dlt
  have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have md : (core.num.U64.wrapping_mul cf.d 32#u64).val = 32 * cf.d.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have vs : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    unfold tcbSrc; rw [waV (by rw [mk]; omega), mk]
  have vd : (tcbDst cn cf).val = cn.val + 32 * cf.d.val := by
    unfold tcbDst; rw [waV (by rw [md]; omega), md]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w aw h1 h2
    have h2' : w.val < t.val + 4096 := by simpa using h2
    rw [keep w aw (Or.inl ⟨h1, h2'⟩)]
    exact win w aw h1 h2
  · intro K hK
    have hK' : K.val < 4096 ∧ K.val % 8 = 0 := TcbZK.facts hK
    have v : (wa t K).val = t.val + K.val := waV (by have := Gm.tt.fits; omega)
    rw [keep (wa t K) (by unfold Aligned; omega) (Or.inl ⟨by omega, by omega⟩)]
    exact zero K hK
  · rw [capKeep _ (by rw [vs]; omega) (by rw [vs]; omega) (by rw [vs]; omega)]; exact src
  · rw [capKeep _ (by rw [vd]; omega) (by rw [vd]; omega) (by rw [vd]; omega)]; exact cap

end

end Fl4ProofsA64.P3
