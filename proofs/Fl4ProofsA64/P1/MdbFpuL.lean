/-
P1 (aarch64, gen 108): **TCB ReadFPU keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-29 07:24Z, item 3): the third
of the remaining buffer arms, the one that needs no IPC-buffer alignment — `fpu_transfer` (tcb.rs:327–360, to_frame)
writes `FPU_STATE_SIZE` = 520 bytes of the target's FPU area into an **extra-cap** non-device frame at a 64-aligned
offset with `offset + 520 ≤ 2^bits`, so every written word is a word of that frame's heap object (MdbNHO's `FrameOK`),
off every other heap object (`HeapOK.disj`) and off the `OS` slots, the state block and the nodes (MdbFrOff's
`SysL.fo`).

* **`SysL.cwO`**: a step writing only words of `Ω \ Sg` (`H.omega` minus `H.frame`) off every `OS` slot, from a
  `BXI` state whose current thread is runnable, keeps `SysL ∧ SymL` — every `OS` word kept (`OSKeep.of_in`), no
  liveness word (MdbLiveK's `LvF.ofCwN`), the endpoint heads kept (MdbLiveT's `ep_kept`), `UtZeroA` by its `HW`
  words (`hw_omega`), `SymL ∧ ValidReplies` by MdbLiveK's `SymL.lv0`; the text of MdbLiveX's `SysL.df` with that
  frame.
* **`fpu_chkO`**: `fpu_transfer`'s size and offset checks with their facts (QueueFpu's `fpu_chk`, which drops them).
* **`frame_words`**: the 65 words from `ptr + offset` of a frame object of `H` are words of `Ω \ Sg`, inside
  `[ptr, ptr + 2^bits)`.
* **`tcb.fpu_transfer.readL`** (after the stall, on `SysL ∧ SymL`): the errors at the stalled state; the restart
  (MdbLiveX's `set_thread_state.dfR` with QueueInvoke's `restart_blk`), `SysL.df`; the copy (QueueFpu's
  `copy_words_loop.w`), `SysL.cwO`.
* **`tcb.decode.readFpuL`**, **`syscall.decode_invocation.readFpu_sysL`**. MdbDfM's `DecArmL` / `armL` take the arm.

Named premises: none. No case fact. Not covered here: TCB GetBreakpoint / ReadRegisters (the IPC-buffer writes,
which need the buffer word's alignment, handoff §112).
-/
import Fl4ProofsA64.P1.MdbVcRdL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## A step writing frame-object words -/

set_option maxHeartbeats 1000000 in
/-- **A step writing only `Ω \ Sg` words off the `OS` slots keeps `SysL ∧ SymL`** (module docstring). -/
theorem SysL.cwO {Ac : Set U64} {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {B : U64 → Prop} {s s' : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hrun : Runnable (L.mem s (stA (L.curW s)))) (w : WritesIn st s s' B)
    (hΩ : ∀ b, B b → b ∈ H.omega ∧ b ∉ H.frame)
    (hO : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ B b)
    (Bs : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB.blk
  obtain ⟨Q, R, q⟩ := h.1
  have k : OSKeep st OS s s' := OSKeep.of_in P.os w fun x hx b _ h1 h2 hb => hO x hx b h1 h2 hb
  have f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s' :=
    LvF.ofCwN (LvC.of_blk h) w fun b _ hb => Or.inl (Or.inr (hΩ b hb))
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := Bs.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) P.heap hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO P.os hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ w (fun y0 hy0 p b i hc w' hw => hoff w' (hw_omega (hΩ w' hw).1) y0 hy0 p b i hc) u,
      CoverA.keepO hC k⟩, ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k, UtRV.keepO hur k⟩
  have he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) :=
    ep_kept h w fun b _ hb => Or.inl (hΩ b hb).1
  have g : LiveAg st H Cs s s' := LiveAg.ofLvC (f.mono (LvF.none_le _)) he (runnable_ne_inactive hrun)
  obtain ⟨Y', VR'⟩ := SymL.lv0 h f Y Bs.vr
  exact ⟨⟨sys', Bs.ln.ag g (NamesKept.keepO k), VR', Bs.ly.of_ub g.ksb g.idle (g.idleSc q.idleT) u,
    Bs.cn.keepO k, fun x hx hb => by rw [k.capA hx]; exact Bs.bh x hx hb,
    (Bs.ci.keepO k).idleMv g.idle (g.idleSc q.idleT), Bs.sc.keepO k, CtOff.ks g.ksb (CapInv.keepO Bs.ct k),
    FrOff.ks g.ksb (CapInv.keepO Bs.fo k)⟩, Y'⟩

/-- **The 65 words from `ptr + offset` of a frame object** (module docstring): words of `Ω \ Sg` inside
`[ptr, ptr + 2^bits)`. -/
theorem frame_words (hH : HeapOK H) {ptr offset bits : U64} (hp : H ptr = some (.other bits.val))
    (h12 : 12 ≤ bits.val) (ho : offset.val % 64 = 0) (hob : offset.val + 520 ≤ 2 ^ bits.val) :
    Aligned (wa ptr offset) ∧ (wa ptr offset).val + 8 * (65#u64 : U64).val ≤ 2 ^ 64 ∧
      ∀ b, CWW (wa ptr offset) 65#u64 b → (ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val) ∧
        b ∈ H.omega ∧ b ∉ H.frame := by
  have hf := hH.fits ptr _ hp
  have hal := hH.align ptr _ hp
  simp only [HKind.bits] at hf hal
  have h8 : 8 ∣ 2 ^ bits.val := by
    have : 2 ^ bits.val = 2 ^ 3 * 2 ^ (bits.val - 3) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
  have hp8 : ptr.val % 8 = 0 := by have := Nat.mod_mod_of_dvd ptr.val h8; omega
  have hfv : (wa ptr offset).val = ptr.val + offset.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have h65 : (65#u64 : U64).val = 65 := by simp
  refine ⟨by unfold Aligned; rw [hfv]; omega, by rw [hfv, h65]; omega, fun b ⟨k, hk, e⟩ => ?_⟩
  rw [h65] at hk
  rw [hfv] at e
  have hin : ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val := by omega
  refine ⟨hin, ⟨by unfold Aligned; omega, ptr, _, hp, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), hin⟩, ?_⟩
  rintro ⟨-, q, k', hq, hk', h1, h2⟩
  have hne : q ≠ ptr := by
    rintro rfl
    rw [hp] at hq
    cases hq
    rcases hk' with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  rcases hH.disj q k' ptr _ hq hp hne with g | g
  · omega
  · have g' : ptr.val + 2 ^ bits.val ≤ q.val := g
    omega

/-- **`fpu_transfer`'s size and offset checks with their facts** (QueueFpu's `fpu_chk`, which drops them). -/
theorem fpu_chkO {A : Type _} (s : S) (a : A) (sz : capability.FrameSize) (offset : U64)
    {Q : (core.result.Result Unit error.Exc) × S × A → Prop}
    (K : U64 → Result ((core.result.Result Unit error.Exc) × S × A))
    (hK : ∀ bits : U64, sz.bits = ok bits → offset.val % 64 = 0 → offset.val + 520 ≤ 2 ^ bits.val →
      K 520#u64 ⦃ Q ⦄)
    (herr : ∀ r, Q (r, s, a)) :
    (do
      let i ← capability.FrameSize.bits sz
      let i1 ← lift (i &&& 63#u64)
      let size1 ← 1#u64 <<< i1
      let n ← fl4_abi.consts.FPU_STATE_SIZE
      let i2 ← offset % 64#u64
      if i2 != 0#u64
      then let r ← error.invalid_arg Unit 0#u64
           ok (r, s, a)
      else
        if offset >= size1
        then let r ← error.invalid_arg Unit 0#u64
             ok (r, s, a)
        else
          let i3 ← size1 - offset
          if i3 < n
          then let r ← error.invalid_arg Unit 0#u64
               ok (r, s, a)
          else K n) ⦃ Q ⦄ := by
  have E : ∀ (m : Result (core.result.Result Unit error.Exc)), m ⦃ _ => True ⦄ →
      (do let r ← m; ok (r, s, a)) ⦃ Q ⦄ := fun m hm => WP.spec_bind hm fun r _ => (WP.spec_ok _).2 (herr r)
  obtain ⟨bits, hb, hb64⟩ : ∃ bits : U64, sz.bits = ok bits ∧ bits.val < 64 := by
    cases sz <;> exact ⟨_, rfl, by simp⟩
  rw [hb]
  simp only [bind_ok, lift]
  refine WP.spec_bind (shl1_val hb64) fun size1 hs => ?_
  step as ⟨n, hn⟩
  subst hn
  step as ⟨i2, hi2⟩
  split
  · exact E _ (P0.error.invalid_arg.p0 _ _)
  rename_i h2
  split
  · exact E _ (P0.error.invalid_arg.p0 _ _)
  rename_i h3
  step as ⟨i3, hi3⟩
  split
  · exact E _ (P0.error.invalid_arg.p0 _ _)
  rename_i h4
  refine hK bits hb ?_ ?_
  · have h2' : i2.val = 0 := by simpa using h2
    try simp at hi2
    omega
  · have h3' : offset.val < size1.val := by simpa using h3
    have h4' : 520 ≤ i3.val := by simpa using h4
    omega

/-! ## ReadFPU -/

section dec
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`fpu_transfer` to the frame after the stall keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.fpu_transfer.readL (hA : P0.ArchTotal ar) {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    tcb.fpu_transfer st ar s1 a1 t { length := len, buf, call, slot, extra } true ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  have E1 : SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1 := SysL.df (Ko := ∅) P D.bxi D.run hKo B Y d1
  have osk : ∀ {s' : S}, DF st H Cs (L.curW s) ∅ s s' → OSKeep st OS s s' := fun {s'} d => by
    have h := D.bxi.blk
    obtain ⟨Q, R, q⟩ := h.1
    exact OSKeep.of_in P.os d.w fun x hx b hb h1 h2 hF => by
      rcases hF with hk | ⟨o, ho, -, -, -⟩
      · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q h.2.2.2.2.sub
          (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
          (K8.KW.to7 hk)
      · exact absurd ho (Set.notMem_empty _)
  have k1 := osk d1
  unfold tcb.fpu_transfer
  have E : ∀ (m : Result (core.result.Result Unit error.Exc)), m ⦃ _ => True ⦄ →
      (do let r ← m; ok (r, s1, a1)) ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ :=
    fun m hm => WP.spec_bind hm fun _ _ => (WP.spec_ok _).2 E1
  refine WP.spec_bind (tcb.extra.mem0 _) fun o ho => ?_
  rcases o with _ | x
  · exact E _ (P0.error.truncated.p0 _)
  obtain ⟨hxm, hx0⟩ := ho x rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  show (if len >= 1#u64 then _ else _) ⦃ _ ⦄
  by_cases hl : len >= 1#u64
  swap
  · rw [if_neg hl]; exact E _ (P0.error.truncated.p0 _)
  rw [if_pos hl]
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun off _ => ?_
  rw [capA_eq s1 x, bind_ok]
  generalize hcp : capA st s1 x = cp
  cases cp
  all_goals first | exact E _ (P0.error.invalid_cap.p0 _ _) | skip
  rename_i ptr sz r d m ep asid va
  show (if d = true then _ else _) ⦃ _ ⦄
  by_cases hd : d = true
  · rw [if_pos hd]; exact E _ (P0.error.invalid_cap.p0 _ _)
  rw [if_neg hd]
  have hd' : d = false := by simpa using hd
  subst hd'
  show (if r = capability.VM_KERNEL_ONLY then _ else _) ⦃ _ ⦄
  by_cases hk : r = capability.VM_KERNEL_ONLY
  · rw [if_pos hk]; exact E _ (P0.error.invalid_cap.p0 _ _)
  rw [if_neg hk]
  show (if true = true then _ else _) ⦃ _ ⦄
  rw [if_pos rfl]
  show (if (r != capability.VM_READ_WRITE) = true then _ else _) ⦃ _ ⦄
  by_cases hrw : (r != capability.VM_READ_WRITE) = true
  · rw [if_pos hrw]; exact E _ (P0.error.invalid_cap.p0 _ _)
  rw [if_neg hrw]
  refine fpu_chkO s1 a1 sz off _ (fun bits hb ho hob => ?_) (fun _ => E1)
  beta_reduce
  -- the frame's facts at the decode's start
  have hcap0 : capA st s x = .Frame ptr sz r false m ep asid va := by rw [← k1.capA hxO]; exact hcp
  have h12 : 12 ≤ bits.val := by
    cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp
  have hH : H ptr = some (.other bits.val) := B.sys.fr x hxO ptr sz r m ep asid va hcap0 bits hb
  have hFo := (B.fo x hxO ptr sz r m ep asid va hcap0 bits hb).1
  obtain ⟨hfa, hff, hW⟩ := frame_words P.heap hH h12 ho hob
  -- the restart
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (Pₘ := fun s2 => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      DF st H Cs (L.curW s) ∅ s s2 ∧ L.curW s2 = L.curW s ∧ L.mem s2 (stA (L.curW s)) = sched.TS_RESTART) ?_ ?_
  · unfold tcb.restart_caller
    step with sched.cur_thread.spec as ⟨ct, ect⟩
    have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
    subst e
    refine WP.spec_mono (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)
      (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
        (runnable_ok run1).2)) ?_
    rintro s2 ⟨⟨h2, fw2, l2⟩, -, -, e2, k2⟩
    exact ⟨h2, d1.trans (DF.ofKL fw2 l2 (tc_le _ _)), (KeepT.curW k2).trans h1.cur, e2⟩
  rintro s2 ⟨h2, d2, ec2, e2⟩
  obtain ⟨B2, Y2⟩ := SysL.df (Ko := ∅) P D.bxi D.run hKo B Y d2
  have P2 : SysPlace st H Cs H.frame Rp Nt OS s2 extra slot :=
    ⟨P.heap, P.os, P.win, P.ty.keep (osk d2), P.core0, P.ext, P.src, P.slotw, by rw [d2.w.1]; exact P.wu⟩
  have run2 : Runnable (L.mem s2 (stA (L.curW s2))) := by rw [ec2, e2]; exact Or.inr (Or.inl rfl)
  refine WP.spec_bind (hA.fpu_flush a1 t) fun a2 _ => ?_
  step as ⟨i4, hi4⟩
  step as ⟨words, hw⟩
  have hw' : words = 65#u64 := by
    apply UScalar.eq_of_val_eq; simp at hi4; simp at hw ⊢; omega
  subst hw'
  simp only [lift, bind_ok, obj.Tcb.fpu_addr, ite_true]
  unfold tcb.copy_words
  refine WP.spec_bind (tcb.copy_words_loop.w s2 _ _ _ 0#u64 hfa hff) fun s3 w3 => ?_
  refine (WP.spec_ok _).2 (SysL.cwO P2 h2.bxi run2 w3 (fun b hb => (hW b hb).2) (fun y hy b h1 h2 hb => ?_) B2 Y2)
  have hin := (hW b hb).1
  rcases hFo y hy with g | g <;> omega

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB ReadFPU keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.decode.readFpuL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hl : lbl = fl4_abi.label.TCBReadFPU) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (Stalled.stallD hA (Stalled.refl0 D) (DF.refl s)) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 24
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.fpu_transfer.readL hA D P B Y h1 d1

/-- **The Thread arm of `decode_invocation` at ReadFPU keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.readFpu_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadFPU) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.readFpuL hA D P B Y hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
