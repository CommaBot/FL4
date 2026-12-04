/-
P1 (aarch64): **the RAM creation of a Retype decode without a reset, at the retype level**, from the restart state
`s2`, at explicit creation parameters (A64-P3 Untyped, Architect ruling (c)). The decode-level top (`s1aRtVJH` and the
frame lemmas `tabK`, `keepOwnedVsWords`, `keepActivePaths`, `newHighInit`, `keepOldHi`) gives its creation end at
existential parameters; here the same facts are restated at the `retype` call itself, reusing the decode-level
lemmas' `UtEnd` consequences. Merged P1 signatures are unchanged.

Named premises: none new. New theorems only.
-/
import Fl4ProofsA64.P1.S1aRtV
import Fl4ProofsA64.P1.S1aR2RetypeEnd

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap}
variable {OS Cs Pt Kt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
variable {U Ac Sg Scs Vc' Ub' Vc Ub : Set U64} {Z : U64 → Nat} {s0 s2 : S}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

set_option maxHeartbeats 4000000 in
/-- **The retype-level `SysL` post** (`sysLBH`'s non-reset RAM branch) with the new `Tcb` window and the new
`HighVSpace` words. -/
theorem untyped.retype.sysLRam (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    (hU : UtArgs st s0 extra slot p sb fi false false aligned nt us dest off win)
    (hNew : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      ((false : Bool) = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : (false : Bool) = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      SysL st H' Cs OS ia ie r.2.1 ∧ (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧
        WinHi st r.2.1 aligned nt us win.val ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ :
      UtAr H p sb fi false aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  refine WP.spec_mono (WP.spec_and (WP.spec_and (untyped.retype.stZFCA hA R.heap R.os R.win R.ty R.stz R.fr R.cz q
    R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev hal hfi hA0 hAw hNew hHH' hHn hinj hcan)
    (untyped.retype.urU hA R.heap R.os R.win R.ty R.stz R.ur q R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev
      hal hfi hA0 hAw hNew hinj hcan))
    (untyped.retype.live0IBH hA R B.ln B.vr B.ly e a hU hHH' hEx hHn
      (fun H' OS1 s' => (BufInv st H' OS1 s' ∧ CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS1 s' ∧
        (CapInv st (ScCapP H'.scs) OS1 s' ∧ CtOff st (L.ksb s') OS1 s' ∧ (FrOff st Cs OS1 (L.ksb s') s' ∧ (EptSlot st H' OS1 s' ∧ IpcAl st H' s')))) ∧
        ((nt.val = 1 → WinT st s' aligned (zA nt.val us) win.val) ∧ WinHi st s' aligned nt us win.val))
      fun s1 s' lo hi U UB WH => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (UtArgs.devTS hU),
        ⟨U.sc R B.ly B.sc (UtArgs.devTS hU) (fun _ _ _ h => h)
          (fun j hj h5 => ⟨us.val, hHn (UtArgs.dev5 hU h5) j hj _ (by rw [h5]; simp [newKind])⟩),
          U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (UtDecP.fo R hal hA0 hAw), ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩,
        ⟨fun n => UB.wt rfl n, WH⟩⟩)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.1.cn, h8.1.1.bh, h8.1.2.1, h8.1.2.2.1, h8.1.2.2.2.1,
    h8.1.2.2.2.2.1, h8.1.2.2.2.2.2.1, h8.1.2.2.2.2.2.2⟩, h8.2⟩


section top
variable (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    (hU : UtArgs st s0 extra slot p sb fi false false aligned nt us dest off win)
include D P B hcap e hU

/-- The restart write and the creation's frame, at any word set off the objects the decode keeps. -/
theorem untyped.retype.tabKRam (hA : P0.ArchTotal ar)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (a : A) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      WritesIn st s0 r.2.1 (fun b => ¬ AsW (L.ksb s0) b) ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  have F : TabF st H Cs OS s0 := TabF.of hvr q B.ly.ksw R.core0
  have hX : ∀ OS1 : Set U64, (∀ x ∈ OS1, x ∈ OS) → ∀ x ∈ OS1, ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
      wa x o ∉ {b | AsW (L.ksb s0) b} := fun OS1 hs x hx o ho _ hT =>
    F.os _ hT ⟨x, hs x hx, by rw [wv (R.os.fit x (hs x hx)) ho]; omega, by rw [wv (R.os.fit x (hs x hx)) ho]; omega⟩
  have hKs : (L.ksb s0).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s0).val :=
    (R.stz.2.2 slot R.src p sb fi R.cap).2
  obtain ⟨-, w⟩ := restart_frame (OS := OS) R.os q e
  have w2 : WritesIn st s0 s2 (fun b => ¬ AsW (L.ksb s0) b) := WritesIn.monoA w fun b _ hb' hT => by
    rcases hb' with e' | e'
    · exact F.tcb R.heap q.curT (K := layout.tcb.STATE) (by simp) hT e'.symm
    · exact F.node rfl F.cur F.ncur (by simp) hT e'.symm
  have hb0 : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  have C := (CrtP.of0 R e hU).widen (hX OS fun _ h => h)
  refine WP.spec_mono (untyped.retype.liveR hA C hb0 a) ?_
  rintro ⟨r, s', a'⟩ ⟨E, -⟩
  refine WritesIn.monoA (w2.trans E.fr) fun b _ hb' hT => ?_
  rcases hb' with h | h
  · exact h hT
  · refine F.notRFw R.heap (fun _ h => h) w2.1 (fun _ hT _ ⟨g1, g2⟩ => ?_) hT h
    have h1 := (CrtA.of_args R hU).pa
    have h2 := (CrtA.of_args R hU).aw
    exact F.reg hKs hT ⟨by omega, by omega⟩

/-- Retype frames placed VSpace words outside the allocation window. -/
theorem untyped.retype.keepVsWordsRam (hA : P0.ArchTotal ar)
    (vr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) {X : Set U64}
    (pt : ∀ b ∈ X, VsR (L.ksb s0) Pt b)
    (freeOff : ∀ b ∈ X, ¬ (p.val + fi.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)) (a : A) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      ∀ b ∈ X, L.mem r.2.1 b = L.mem s0 b ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have osOff : ∀ x ∈ OS, ∀ o : U64, o.val < 32 → wa x o ∉ X := by
    intro x hx o ho hin
    have value := wv (R.os.fit x hx) ho
    exact vr.os _ (pt _ hin) ⟨x, hx, by rw [value]; omega, by rw [value]; omega⟩
  have outside : ∀ b ∈ X, OutsideObjs st H.tcbs Cs s0 b :=
    fun b hb => q.omega b (vr.om b (pt b hb))
  have tcb : ∀ {t k b : U64}, H t = some .tcb → k.val < 4096 → b ∈ X → wa t k ≠ b :=
    fun ht hk hb eq => out_ne_field (outside _ hb) ht (q.tcbs _ ht) hk (congrArg UScalar.val eq)
  have node : ∀ {s1 : S} {c o b : U64}, L.ksb s1 = L.ksb s0 → c ∈ Cs → o.val < 4288 → b ∈ X →
      L.nodeAt s1 c o ≠ b := by
    intro s1 c o b hks hc ho hb eq
    rw [nodeAt_of_ksb hks] at eq
    exact out_ne_node (outside b hb) hc (q.nodes c hc) ho (congrArg UScalar.val eq)
  have w := (restart_frame R.os q e).2
  have restart : WritesIn st s0 s2 (fun b => b ∉ X) := w.mono fun b h hb => by
    rcases h with eq | eq
    · rw [stA_eq] at eq
      exact tcb q.curT (by simp) hb eq.symm
    · exact node rfl q.cur (by simp) hb eq.symm
  have arith := UtArgs.arithA R.ty R.ext R.cap R.utv hU
  have offWindow : ∀ b ∈ X, WKA nt →
      ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro b hb _ ⟨l, u⟩
    have low : p.val + fi.val ≤ aligned.val := by simpa using arith.2.2.2.1
    exact freeOff b hb ⟨le_trans low l, lt_of_lt_of_le u arith.2.2.2.2.1⟩
  have positive : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  have C := (CrtP.of0 R e hU).widen (X := X) (fun x hx o ho _ => osOff x hx o ho)
  refine WP.spec_mono (untyped.retype.liveR hA C positive a) ?_
  rintro ⟨_, s', _⟩ ⟨E, _⟩ b hb
  have whole : WritesIn st s0 s' (fun b => b ∉ X) :=
    (restart.trans E.fr).mono fun b h hb => by
      rcases h with out | (⟨t, ht, k, hk, eq⟩ | ⟨_, out⟩) | ⟨wk, lo, hi⟩ | eq | ⟨t, ht, eq⟩
      · exact out hb
      · exact tcb ht (by omega) hb eq.symm
      · exact out (Set.mem_union_right _ hb)
      · exact offWindow b hb wk ⟨lo, hi⟩
      · exact node restart.1 R.core0 (by simp) hb eq.symm
      · exact tcb ht (by simp) hb eq.symm
  exact whole.mem_eq (vr.al b (pt b hb)) (fun h => h hb)

end top

section joint
variable (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    (hU : UtArgs st s0 extra slot p sb fi false false aligned nt us dest off win)
include D P B hcap e hU

/-- **The retype-level joint post** (`s1aRtVJH` with the frame lemmas, at the creation's own parameters): P1's
`ArmQIVAt` and the arm columns at the grown heap, the creation end `S1aRtIn`, and the frame facts `S1aRtIn.r2`
and `HiCap511` read. `hUe`: the creation's end (`UtEnd` from the restart state). -/
theorem untyped.retype.s1aTopRam (hA : P0.ArchTotal ar) (Y : SymL st H Cs s0)
    {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s0) (sep : S1aKtUt st OS Kt s0)
    {KLv : U64 → Nat} (kt : KTab ar Kt KLv) (a : A)
    (hNew : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      ((false : Bool) = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : (false : Bool) = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hUe : untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H Cs OS s0 slot p sb false H H' OS s2 r.2.1 lo hi aligned nt us dest off win ⦄) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      ∃ (Vn Vc'' : Set U64) (lo hi : Nat),
        S1aRtIn st H Cs OS U Ac s0 ia ie slot p sb fi false extra H H' OS s2 r.2.1 lo hi aligned nt us dest off
          win ∧
        ArmQIVAt st H Cs OS ia ie s0 H' (s1aRtSlots OS false nt us aligned win) Vn r.2.1 ∧ TabKeep st s0 r.2.1 ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' (s1aRtSlots OS false nt us aligned win) r.2.1 ∧
        S1aArmCol st H' Cs (s1aRtSlots OS false nt us aligned win) Vc'' Ub r.2.1 ∧
        S1aCapCol st H' (s1aRtSlots OS false nt us aligned win) Ub r.2.1 ∧
        (∀ b, VsR (L.ksb s0) Pt b → S1aRetypeWordOwner st H OS Kt s0 b → L.mem r.2.1 b = L.mem s0 b) ∧
        (∀ asid raw, ActiveAsidRoot st Pp r.2.1 asid raw ↔ ActiveAsidRoot st Pp s0 asid raw) ∧
        (∀ tag asid sh base t, S1aPath st Pp n r.2.1 tag asid sh base t ↔ S1aPath st Pp n s0 tag asid sh base t) ∧
        (∀ x ∈ OS, capA st s0 x = .Null →
          (cdt.ensure_no_children st s0 slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
          ∀ t m asid, capA st r.2.1 x = .HighVSpace t m asid → S1aHighInit st Kt r.2.1 t) ∧
        HrW st (HvRt st OS s0) s0 r.2.1 ∧ WinHi st r.2.1 aligned nt us win.val ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have source : capA st s0 slot = .Untyped p sb fi false := R.cap
  have X : UtX H H 0 0 us := UtX.refl (UtArgs.us64 hU)
  have X' : ∀ lo hi : Nat, UtX H H lo hi us := fun _ _ => UtX.refl (UtArgs.us64 hU)
  have keep := (restart_frame (OS := OS) R.os q e).1
  have full := (UtArgs.zalA R.ty R.ext R.cap R.utv hU).1
  have positive : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  -- the words of live objects and kernel tables
  have owned : untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      ∀ b ∈ {b | VsR (L.ksb s0) Pt b ∧ S1aRetypeWordOwner st H OS Kt s0 b}, L.mem r.2.1 b = L.mem s0 b ⦄ := by
    refine untyped.retype.keepVsWordsRam D P B hcap e hU hA vr
      (X := {b | VsR (L.ksb s0) Pt b ∧ S1aRetypeWordOwner st H OS Kt s0 b}) (fun _ g => g.1) ?_ a
    intro b hb' touch
    obtain ⟨t, k, obj, ⟨lo, hi⟩, _⟩ := hb'.2
    obtain ⟨_, _, valid, _, _⟩ := R.stz.1
    have off := valid slot P.src p sb fi source t k obj
    rcases off with left | right <;> omega
  -- the high roots' reserved words
  have hiWords : untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      HrW st (HvRt st OS s0) s0 r.2.1 ⦄ := by
    have hg := h.footprint
    have hv : HvPt st Pt OS s0 := fun y hy t mp asid cap =>
      h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, mp, asid, cap⟩, Or.inl rfl⟩
    let X : Set U64 := {b | ∃ t ∈ HvRt st OS s0, b = wa t 4088#u64}
    have pt : ∀ b ∈ X, VsR (L.ksb s0) Pt b := by
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, hv.rt ht, 4088#u64, by simp, by simp, rfl⟩
    have val : ∀ t ∈ HvRt st OS s0, (wa t 4088#u64).val = t.val + 4088 := by
      intro t ht
      have hf := hg.fit R.heap t (hv.rt ht)
      exact wadd_val (by change t.val + 4088 < 2 ^ 64; omega)
    have freeOff : ∀ b ∈ X, ¬ (p.val + fi.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
      rintro b ⟨t, ht, rfl⟩ bounds
      obtain ⟨_, obj, z, he, hlo, hhi⟩ := hg t (hv.rt ht)
      obtain ⟨⟨_, _, hvalid, _, _⟩, _, _⟩ := R.stz
      have hoff := hvalid slot R.src p sb fi source obj (.other z) he
      simp only [HKind.bits] at hoff
      rw [val t ht] at bounds
      omega
    exact WP.spec_mono (untyped.retype.keepVsWordsRam D P B hcap e hU hA vr pt freeOff a)
      fun _ k t ht => k _ ⟨t, ht, rfl⟩
  have C0 := CrtP.of0 R e hU
  refine WP.spec_mono (WP.spec_and (untyped.retype.sysLRam D P B hcap e a hU hNew hHH' hEx hHn (hA := hA))
    (WP.spec_and hUe (WP.spec_and (untyped.retype.tabKRam D P B hcap e hU hA vr a)
      (WP.spec_and owned (WP.spec_and hiWords
        (untyped.retype.newHighInit hA kt C0 positive full a)))))) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨B', WT, WH⟩, ⟨lo, hi, E⟩, writes, words, hiw, fresh⟩
  have hw : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi false reset aligned nt us dest off win :=
    Or.inr ⟨_, hU⟩
  have rt : S1aRtIn st H Cs OS U Ac s0 ia ie slot p sb fi false extra H H' OS s2 s' lo hi aligned nt us dest off
      win := ⟨D, P, B, hcap, E, X' lo hi, hw, Or.inl rfl⟩
  have B'' : SysL st H' Cs (OS ∪ NewSl false nt us aligned win) ia ie s' := B'.growN (E.freshN (X' lo hi) B'.ly.ksw)
  have blk := UtEnd.blk R B.ly E (X' lo hi) hw ⟨R.blk2 e, fun _ n => WT n⟩
  have tk : TabKeep st s0 s' := TabKeep.ofW vr writes fun _ g => g
  have hR := UtEnd.rtArmI D P B Y hcap H H' OS s2 s' lo hi aligned nt us dest off win E (X' lo hi) hw (Or.inl rfl)
  have hE := UtEnd.s1aEndV D P B hcap C K hal hVC H H' OS s2 s' lo hi aligned nt us dest off win E (X' lo hi) hw
    (Or.inl rfl)
  obtain ⟨_, hQ⟩ := RtArmI.fin P.heap hPN C.case.pobj B'' blk hR tk
  obtain ⟨Vn, Vc'', hVn, hVT, hsub, hC, hcol, hK⟩ := S1aEndV.fin P vr hPN C B'' writes hE
  have words' : ∀ b, VsR (L.ksb s0) Pt b → S1aRetypeWordOwner st H OS Kt s0 b → L.mem s' b = L.mem s0 b :=
    fun b g1 g2 => words b ⟨g1, g2⟩
  have roots : ∀ asid raw, ActiveAsidRoot st Pp s' asid raw ↔ ActiveAsidRoot st Pp s0 asid raw := fun asid raw =>
    tk.activeRootIff fun t ht o width al =>
      let ⟨placed, owner⟩ := h.poolWordOwner P.heap ht width al
      words' _ (Or.inl placed) owner
  have paths : ∀ tag asid sh base t,
      S1aPath st Pp n s' tag asid sh base t ↔ S1aPath st Pp n s0 tag asid sh base t := by
    intro tag asid sh base t
    refine S1aPath.iffOfWords roots ?_ ?_
    · intro asid raw entry tag
      obtain ⟨placed, owner⟩ := h.highWordOwner P.heap entry tag
      exact words' _ (Or.inl placed) owner
    · intro tag asid sh base t path o width al
      obtain ⟨x, hx, root, off', z, obj, _, bound, address, _, key, ptr, _⟩ := h.pathWordObject path width
      exact words' _ (Or.inl (h.pathWord path width al))
        (by rw [address]; exact ⟨root, .other z, obj, inObjWord P.heap obj bound, Or.inr ⟨x, hx, key, ptr⟩⟩)
  exact ⟨Vn, Vc'', lo, hi, rt, hQ.reVn hVT hVn, tk, hsub, hC, hcol, hK, words', roots, paths,
    fun x hx empty _ => fresh x hx ((keep.capA hx).trans empty), hiw, WH⟩

end joint

end Fl4ProofsA64.P1.W7.R.ST
