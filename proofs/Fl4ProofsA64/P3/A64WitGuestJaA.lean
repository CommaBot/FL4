/-
P3 (aarch64, line `witguest`, module 2b, part 1): **the framing obligations of `JStage3A.of_stepFinA` from `richWS` to
`w1g`**: reply stacks, buffer alignment, idle faults, MCP, yield links, run links and blocked-queue facts, each from the
record at `richWS`.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitGuestRdA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.G
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "S3" => guestS c0 r now mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 now mt sl uw
local notation "σ3" => guestSA c0 now mt sl uw
local notation "H1" => richH KB IB 1
local notation "M1" => richMA IB 1
local notation "ZW" => richWZA KB IB 1

/-- A TCB of `σ2` is still a TCB. -/
theorem kh3_fwd {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : (σ2).kheap p = some (.tcb x)) :
    ∃ y, (σ3).kheap p = some (.tcb y) ∧
      (y = x ∨ (x = witTcbRA c0 ∧ y = rootTcbGA c0) ∨ (x = tcbVmA ∧ y = tcbVmGA)) := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
    e | ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, a, -⟩
  · exact ⟨x, e.trans h, Or.inl rfl⟩
  · rw [a] at h; cases h; exact ⟨_, b, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [a] at h; cases h; exact ⟨_, b, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [a] at h; cases h

/-- An SC of `σ2` is still an SC, with the same `scYieldFrom`. -/
theorem kh3_sc_fwd {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {k : Nat}
    (h : (σ2).kheap p = some (.schedContext x k)) :
    ∃ y, (σ3).kheap p = some (.schedContext y k) ∧ y.scYieldFrom = x.scYieldFrom := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
    e | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, b⟩
  · exact ⟨x, e.trans h, rfl⟩
  · rw [a] at h; cases h
  · rw [a] at h; cases h
  · rw [a] at h; cases h; exact ⟨_, b, rfl⟩

theorem kh3_sc_yf {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.SchedContext} {k : Nat}
    (h : (σ3).kheap p = some (.schedContext y k)) :
    ∃ x, (σ2).kheap p = some (.schedContext x k) ∧ y.scYieldFrom = x.scYieldFrom := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
    e | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, a, b⟩
  · exact ⟨y, e ▸ h, rfl⟩
  · rw [b] at h; cases h
  · rw [b] at h; cases h
  · rw [b] at h; cases h; exact ⟨_, a, rfl⟩

variable {A : Type} {ar : machine.Arch A} {n : U64} {a : A}
variable
  (J : JSyscallA bst (A := A) (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1)
    w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
    (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n))
    (richWS c0 1 r now mt sl uw) a (richWSA c0 KB IB 1 now mt sl uw) (richMA IB 1))
include J

theorem reply3 : ReplyStackRelA (bL.mem S3) ∅ (ZW).C σ3 (scNameA M1) (fun _ => []) := by
  refine ⟨fun c hc => ?_, fun _ _ _ _ _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Set.notMem_empty _),
    fun _ h => absurd h (Set.notMem_empty _)⟩
  obtain ⟨⟨x, k, e, f⟩, -⟩ := J.reply.stackRel c hc
  obtain ⟨y, hy, -⟩ := kh3_sc_fwd e
  have hc' : c ∈ (H1).scs := hc
  have es : bL.mem S3 (scReplyA c) = bL.mem S2 (scReplyA c) :=
    scW3 hc' (by simp [layout.sc.REPLY]) (fun _ => by simp [layout.sc.REPLY])
  refine ⟨⟨y, k, hy, ?_⟩, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [es]; exact f

theorem bufAl3 : UtBufAlA (ZW).T σ3 := fun t ht y hy => by
  obtain ⟨x, hx, c⟩ := kh3_back hy
  have := J.bufAl t ht x hx
  rcases c with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact this

theorem idleNoFault3 : IdleNoFaultA M1 σ3 := fun c hc => by
  obtain ⟨x, hx, f⟩ := J.idleNoFault c hc
  obtain ⟨y, hy, d⟩ := kh3_fwd hx
  refine ⟨y, hy, ?_⟩
  rcases d with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact f

theorem mcp3 : McpRelA (ZW).T M1 (bL.mem S3) σ3 :=
  J.mcp.congrA (fun t ht => ⟨fld3o (show t ∈ (H1).tcbs from ht) (by simp) (by simp) (by simp),
      fld3o (show t ∈ (H1).tcbs from ht) (by simp) (by simp) (by simp)⟩)
    (fun t ht x hx => by
      obtain ⟨y, hy, d⟩ := kh3_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases d with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩)

theorem yieldRel3 : YieldRelA (ZW).T (ZW).C M1 (bL.mem S3) σ3 := by
  have ye : ∀ t ∈ (ZW).T, bL.mem S3 (yieldA t) = bL.mem S2 (yieldA t) := fun t ht =>
    fld3o (show t ∈ (H1).tcbs from ht) (by simp) (by simp) (by simp)
  refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hc y k h p hp => ?_⟩
  · obtain ⟨x, hx, f⟩ := J.yieldRel.tcb t ht
    obtain ⟨y, hy, d⟩ := kh3_fwd hx
    refine ⟨y, hy, ?_⟩
    rw [ye t ht]
    rcases d with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact f
  · rw [ye t ht] at h ⊢
    obtain ⟨m, y, k, e, f⟩ := J.yieldRel.toSc t ht h
    obtain ⟨y', hy', e'⟩ := kh3_sc_fwd e
    exact ⟨m, y', k, hy', e' ▸ f⟩
  · obtain ⟨x, hx, e'⟩ := kh3_sc_yf h
    obtain ⟨t, ht, e, f⟩ := J.yieldRel.frm c hc x k hx p (e' ▸ hp)
    exact ⟨t, ht, e, (ye t ht).trans f⟩

theorem runVcpu3 : RunVcpuInv bst (ZW).T S3 := fun t ht h => by
  have ht' : t ∈ (H1).tcbs := ht
  have e : bL.mem S3 (runVcpuA t) = bL.mem S2 (runVcpuA t) := fld3o ht' (by simp) (by simp) (by simp)
  rw [e] at h
  have q := J.runVcpu t ht h
  by_cases hr : t.val = RTb
  · have et : t = bwv RTb := UScalar.eq_of_val_eq (by rw [hr, vRT])
    rw [et, RP.stA2 RP.rtMem1, RP.rt_stA1] at q
    exact absurd q (by simp [sched.TS_RUNNING_VM])
  · rw [stA3 ht' hr]; exact q

theorem blkQ3 : BlkQueuedA (ZW).T ∅ ∅ (bL.mem S3) σ3 := by
  refine ⟨fun t ht x hx e he => ?_, fun t ht x hx p he => ?_⟩
  · obtain ⟨x0, h0, d⟩ := kh3_back hx
    have he0 : Fl4SpecA64.epBlocked x0.tcbState = some e := by
      rcases d with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he
      · cases he
      · cases he
    exact absurd (J.blkQ.ep t ht x0 h0 e he0).1 (Set.notMem_empty _)
  · obtain ⟨x0, h0, d⟩ := kh3_back hx
    have he0 : x0.tcbState = .blockedOnNotification p := by
      rcases d with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he
      · cases he
      · cases he
    exact absurd (J.blkQ.ntfn t ht x0 h0 p he0).1 (Set.notMem_empty _)

end

end Fl4ProofsA64.P3.Wit.G
