/-
P1 (aarch64, gen 110): **the TCB cap-slot arms on `SysL ∧ SymL`** (Architect ruling of 2026-11-29 08:54Z, item 3) and
the top `syscall.decode_invocation.armLD` over MdbDelIn's `DelIn`.

* **TCB SetHighVSpace** (arch/aarch64/tcb.rs `decode_set_high_vspace`, `tcb.decode_arch`'s second branch): the stall
  (MdbDelIn's `smp.remote_tcb_stall.delS`), the extra cap read; a `Null` cap or a mapped `HighVSpace` cap whose ASID
  resolves to its root (`derive_cap` returns it) — the caller's restart (MdbDelIn's `tcb.restart_caller.delR`) and
  MdbInsL's `tcb.install_tcb_cap.sysL` into `SLOT_HIGH_VSPACE` (6); every other path an error at the stalled state
  (MdbLiveX's `SysL.df`). Tops **`tcb.decode_set_high_vspace.sysL`**, **`tcb.decode.highVSL`**,
  **`syscall.decode_invocation.highVS_sysL`**.
* **`DecArmLD`** (`DecArmL` ∨ SetHighVSpace) and **`syscall.decode_invocation.armLD`** (MdbRegRL's `armL` on the
  `DecArmL` arms; `armL` byte-identical, the two to be unified at the entry layer, Rule 3).

Named premises: none. Case facts: MdbDelIn's `DelIn` (every field owed at the entry layer).
-/
import Fl4ProofsA64.P1.MdbInsL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`). -/
local macro "eleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)))

set_option maxHeartbeats 4000000 in
/-- **SetHighVSpace after the stall keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.decode_set_high_vspace.sysL {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_high_vspace st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_HIGH_VSPACE.val < 7 := by simp [layout.tcb.SLOT_HIGH_VSPACE]
  have hi2 : layout.tcb.SLOT_HIGH_VSPACE.val ≠ 2 := by simp [layout.tcb.SLOT_HIGH_VSPACE]
  have inst : ∀ (nc : capability.Cap) (x : U64), x ≠ 0#u64 → x ∈ OS →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) →
      (do
        let s2 ← tcb.restart_caller st s1
        tcb.install_tcb_cap st ar s2 a1 t slot layout.tcb.SLOT_HIGH_VSPACE nc x) ⦃ r =>
          SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := fun nc x _ hx hnc =>
    WP.spec_bind (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1) fun s2 ⟨_, R2⟩ =>
      WP.spec_mono (tcb.install_tcb_cap.sysL I R2 ht hi hi2 P.src (fun _ => hx) hnc
        (by simp [layout.tcb.SLOT_HIGH_VSPACE])) fun _ h => ⟨h.1, h.2.1⟩
  unfold tcb.decode_set_high_vspace
  refine WP.spec_bind (tcb.extra.mem0 _) ?_
  rintro o ho
  rcases o with _ | x
  · eleaf
  obtain ⟨hxm, hx0⟩ := ho x rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  simp only
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s1 x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s1 x = cap at hwf
  cases cap <;> try eleaf
  · exact inst .Null x hx0 hxO fun h => absurd rfl h
  · rename_i ptr b asid
    dsimp only
    split
    · rename_i hb
      subst hb
      refine WP.spec_bind (P0.vspace.find_high_asid.p0 st s1 _ hS) fun r _ => ?_
      rcases r with r1 | e
      · simp only
        split
        · rw [show objects.derive_cap st s1 x (.HighVSpace ptr true asid) =
              ok (.Ok (.HighVSpace ptr true asid)) by simp [objects.derive_cap]]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          exact inst _ x hx0 hxO fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ptr, true, asid, rfl⟩))), hwf⟩
        · eleaf
      · eleaf
    · eleaf

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB SetHighVSpace keeps `SysL ∧ SymL`** (module docstring; `DelIn`). -/
theorem tcb.decode.highVSL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetHighVSpace) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hne : fl4_abi.label.TCBSetHighVSpace ≠ fl4_abi.label.TCBSetPACKeys := by lbl_ne
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) hne) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  unfold tcb.decode_arch
  rw [if_neg (by rw [hl]; exact hne)]
  exact tcb.decode_set_high_vspace.sysL I D P B Y h1 d1 ds1 vk1

/-- **The Thread arm of `decode_invocation` at SetHighVSpace keeps `SysL ∧ SymL`** (`DelIn`). -/
theorem syscall.decode_invocation.highVS_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetHighVSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.highVSL hA I D P B Y hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-! ## The decode top -/

/-- **The `decode_invocation` arms of `armLD`** (module docstring): `DecArmL` and (gen 110) TCB SetHighVSpace. -/
def DecArmLD (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmL cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetHighVSpace

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD` arm** (module docstring): MdbRegRL's `armL` on the
`DecArmL` arms, `highVS_sysL` over the decode's deletion inputs `DelIn`. -/
theorem syscall.decode_invocation.armLD (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.armL hA D P B Y hcap hfm hSA a hc hrv hIB len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.highVS_sysL hA I D P B Y a hl len blk call don fp buf)
      fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
