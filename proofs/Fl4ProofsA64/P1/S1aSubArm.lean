/-
P1 (aarch64, E0.4): **Page DeriveSubframe to `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ SubSlots`** (Stage 5 E0.4).

`vspace.derive_subframe`'s walk (argument checks, `subframe_dest`, `ensure_empty_run`, the caller's restart, then
`insert_subframes`) over the decode's state: every error leaf is `ArmQIAt.ofPR` at the unchanged state; the success
path is MdbIrqCQ's restart step followed by S1aSubLoop's `insert_subframes.subS`, whose hypotheses come from the
argument checks (S1aSubGeo) and the destination run (S1aSubDest, S1aSubRun).

* **`vspace.derive_subframe.armSAt`**, top **`syscall.decode_invocation.deriveSub_armSAt`** (a `Frame` cap at
  `ARMPageDeriveSubframe`: `decode_frame`'s label chain).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aSubGeo
import Fl4ProofsA64.P1.S1aSubRun
import Fl4ProofsA64.P1.MdbVsGaQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## Small value lemmas -/

theorem shl21_val : (1#u64 <<< 21#i32 : Result U64) ⦃ z => z.val = 2097152 ⦄ := by
  rw [CapRt.shl_eq 1#u64 21#i32 (by decide) (by decide), WP.spec_ok]
  rfl

theorem shr12_val {x : U64} : (x >>> 12#i32 : Result U64) ⦃ z => z.val = x.val / 4096 ⦄ := by
  rw [CapRt.shr_eq x 12#i32 (by decide) (by decide), WP.spec_ok]
  show (x.bv >>> (12#i32 : I32).toNat).toNat = x.val / 4096
  rw [BitVec.toNat_ushiftRight]
  have e : (12#i32 : I32).toNat = 12 := by decide
  rw [e, Nat.shiftRight_eq_div_pow]
  rfl

theorem and4095_val {x : U64} : (x &&& 4095#u64).val = x.val % 4096 := by
  rw [UScalar.val_and, show (4095#u64).val = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem large_ram_frame_some {c : capability.Cap} {ptr rights : U64}
    (h : vspace.large_ram_frame c = ok (some (ptr, rights))) :
    ∃ m e a v, c = .Frame ptr .Large rights false m e a v := by
  cases c <;> simp [vspace.large_ram_frame] at h
  rename_i p sz r d m e a v
  cases sz <;> cases d <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨m, e, a, v, rfl⟩

theorem large_ram_frame_tot (c : capability.Cap) : ∃ o, vspace.large_ram_frame c = ok o := by
  cases c with
  | Frame p sz r d m e a v => cases sz <;> cases d <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- A frame cap read from a slot has a canonical pointer (every decoded cap is `EncWf`). -/
theorem capA_frame_canon {s : S} {x p r a v : U64} {sz : capability.FrameSize} {d m e : Bool}
    (h : capA st s x = .Frame p sz r d m e a v) : CapRt.Canonical p := by
  have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
  have e' : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Frame p sz r d m e a v := h
  rw [e'] at w
  cases e <;> exact w.1

theorem vspace.is_cache_label.derive :
    vspace.is_cache_label fl4_abi.label.ARMPageDeriveSubframe = ok false := by
  unfold vspace.is_cache_label
  simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageClean_Data, fl4_abi.label.ARMPageInvalidate_Data,
    fl4_abi.label.ARMPageCleanInvalidate_Data, fl4_abi.label.ARMPageUnify_Instruction]

/-! ## The arm -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errS" : tactic => `(tactic| (
  obtain ⟨q, t⟩ := ArmQIAt.ofPR (Vc := Vc) ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  first
  | exact (WP.spec_ok _).2 ⟨q, t, ArmVsK.refl s, SubSlots.refl s⟩
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     exact (WP.spec_ok _).2 ⟨q, t, ArmVsK.refl s, SubSlots.refl s⟩)))

set_option maxHeartbeats 8000000 in
/-- **`derive_subframe` to `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ SubSlots`** (module docstring). -/
theorem vspace.derive_subframe.armSAt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (len buf : U64) :
    vspace.derive_subframe st s len slot cap buf extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2 ∧ TabKeepOrZero st s r.2 ∧ ArmVsK st H OS Vc s r.2 ∧
        SubSlots st OS s r.2 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hc0 : capA st s slot = cap := by
    rw [capA_eq] at hcap
    exact okinj hcap
  unfold vspace.derive_subframe
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun o ho => ?_
  rcases o with _ | x
  · errS
  try dsimp only
  have hx : x ∈ OS := P.ext x (ho x rfl).1 (ho x rfl).2
  refine spec_ite (fun _ => ?_) (fun _ => by errS)
  obtain ⟨o1, ho1⟩ := large_ram_frame_tot cap
  rw [ho1, bind_ok]
  rcases o1 with _ | ⟨ptr, rights⟩
  · errS
  try dsimp only
  obtain ⟨fm, fe, fa, fv, hcapF⟩ := large_ram_frame_some ho1
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun ni _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun nd _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun no _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun off _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun cnt _ => ?_
  refine WP.spec_bind shl21_val fun i hi => ?_
  refine spec_ite (fun _ => by errS) (fun hoff => ?_)
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errS) (fun hlo => ?_)
  have hoff' : off.val < 2097152 := by scalar_tac
  have hlo' : off.val % 4096 = 0 := by
    have h0 : off.val &&& 4095 = 0 := by simpa using hlo
    have h1 : off.val &&& (2 ^ 12 - 1) = off.val % 2 ^ 12 := Nat.and_two_pow_sub_one_eq_mod _ _
    norm_num at h1
    rw [h1] at h0
    exact h0
  step as ⟨i2, hi2⟩
  refine WP.spec_bind shr12_val fun mx hmx => ?_
  refine spec_ite (fun _ => by errS) (fun hc1 => ?_)
  refine spec_ite (fun _ => by errS) (fun hc2 => ?_)
  have hcnt1 : 1 ≤ cnt.val := by scalar_tac
  have hcnt2 : cnt.val ≤ mx.val := by scalar_tac
  have hcnt3 : cnt.val * 4096 + off.val ≤ 2097152 := by
    have : mx.val = (i.val - off.val) / 4096 := by rw [hmx, hi2]
    rw [hi] at this
    omega
  refine WP.spec_bind (vspace.subframe_dest.window P.heap B P.ty hx) fun r hr => ?_
  rcases r with dst | e
  swap
  · errS
  obtain ⟨hcv, hinj⟩ := hr dst rfl
  simp only [irq_branch_ok, bind_ok]
  refine WP.spec_bind (vspace.ensure_empty_run.spec s dst no cnt) fun r1 hr1 => ?_
  rcases r1 with _ | e
  swap
  · errS
  have hnull := hr1 rfl
  simp only [irq_branch_ok, bind_ok]
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun mask _ => ?_
  refine WP.spec_bind (P0.capability.Rights.from_word.p0 _) fun r2 _ => ?_
  refine WP.spec_bind (capability.mask_vm_rights.lt4 rights r2) fun vm hvm => ?_
  refine WP.spec_bind (sched.set_thread_state.restartQ I D P B Y) fun s1 ⟨R1, Q1, k1, K1⟩ => ?_
  try simp only [lift, bind_ok]
  obtain ⟨Ac1, hb1⟩ := R1.jv.1.parts
  have I0 : SubInv st H Cs OS Vc ia ie s s1 s1 :=
    { sys := R1.sys, sym := R1.sym, blk := ⟨Ac1, hb1.blk⟩, vc := R1.vc, pool := Q1,
      z0 := ⟨K1.toZ, fun _ hf => FrUb.keepO hf k1⟩, kl := ⟨ArmVsK.refl s1, FrC.refl' s1⟩,
      slots := SubSlots.refl s1 }
  have hFr := (B.sys.fr slot P.src) ptr .Large rights fm fe fa fv (by rw [hc0, hcapF])
  have hF : FrAt H ptr 21#u64 := hFr 21#u64 rfl
  have hpal : ptr.val % 2097152 = 0 := hF.al P.heap
  have hfit : ptr.val + 2097152 ≤ 18446744073709551616 := hF.fits P.heap
  have hcanP : CapRt.Canonical ptr := capA_frame_canon (by rw [hc0, hcapF])
  have hsc : capA st s1 slot = .Frame ptr .Large rights false fm fe fa fv := by
    rw [k1.capA P.src, hc0, hcapF]
  have SS1 : SubSlots st OS s s1 := fun z hz => Or.inl (k1.capA hz)
  refine WP.spec_bind (vspace.insert_subframes.subS P.heap P.os P.win I.del.vr R1.jv.ksb I0 P.src hsc
    (fun j hj => ⟨(hcv j hj).1, (hcv j hj).2.keepSub SS1⟩)
    (fun j hj => by rw [k1.capA (hcv j hj).1]; exact hnull j hj) hinj (by omega) hfit (by omega)
    (fun i z hi hz => subGeo_ptr hfit hlo' hcnt3 hi hz) (fun i z hi hz => subGeo_canon hcanP hpal hfit hcnt3 hi hz))
    fun s2 h2 => ?_
  obtain ⟨hI2, -⟩ := h2
  obtain ⟨q, t⟩ := ArmQIAt.ofPR ⟨hI2.sys, hI2.sym⟩ hI2.blk (fun _ => hI2.vc) hI2.pool hI2.z0.1.toVs
  exact (WP.spec_ok _).2 ⟨q, t, ArmVsK.trans K1 k1 hI2.kl.1, SubSlots.trans SS1 hI2.slots⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
