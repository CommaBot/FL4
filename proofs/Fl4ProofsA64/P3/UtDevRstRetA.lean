/-
P3 (aarch64, Stage 6 `dev`, D3): **P1's retype-level creation top after a device reset, with `J7A`** -- the reset
sibling of `utRt_j7RetDevA` (`P3/UtDevRetA`): the creation end `UtEnd` / `S1aRtIn`, `ArmQIVAt`, `HeapKsOff` and the `J7A`
hook of `utCreate_recDevA`'s premises, at the retype call after `reset_untyped` (from the exit state `s3`).

A device reset rewrites two cap words of the source slot (`utCrtP_resetDevA`), so the creation start `s3` is the
restart state `s2` plus those two words; the end facts are the non-reset ones with the reset's writes composed in.

* `untyped.retype.sysLRstDev`: `sysLRst`'s device twin (the retype-level `SysL` post, from `s3`).
* **`utRt_j7RstDevA`**: `utRt_j7RetDevA` from the reset's exit (`S1aRtIn` at the decode's state `s`, creation start `s3`).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtDevRetA
import Fl4ProofsA64.P3.UtCrtResetDevA
import Fl4ProofsA64.P1.S1aRtTopRst
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000


section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {H H' : Heap} {OS Cs Pt Kt : Set U64} {ia ie : Nat}
variable {U Ac Sg Scs Vc' Ub' Vc Ub : Set U64} {s0 s2 s3 : S}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

/-- A device reset keeps the tree: only the free index is rewritten (`reset_untyped.dev_tree`). -/
theorem utRst_treeDevA {T Ω Sg' : Set U64} {OS1 : Set U64} {s2 s3 : S} {a a3 : A} {slot p sb fi : U64}
    {G : List (List U64)} {par : U64 → Option U64} (hO : OSOK T Ω Sg' OS1) (hxw : CapSlotW T Ω Sg' slot) (hT : TreeA st OS1 G par s2)
    (hx : slot ∈ OS1) (hcap : capA st s2 slot = .Untyped p sb fi true)
    (hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y slot)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3)) :
    TreeA st OS1 G par s3 := by
  obtain ⟨s1, e1, h1⟩ := untyped.reset_untyped.dev_tree (st := st) ar hO hT a hx hxw hcap hnd
  have := okinj (e1.symm.trans eres)
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl, -⟩ := this
  exact h1

section rstsys
variable (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi true) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi true))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    {a a3 : A}
    (hU : UtArgs st s0 extra slot p sb fi true true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3))
include D P B hcap e hU eres

set_option maxHeartbeats 4000000 in
/-- **The retype-level `SysL` post after a device reset** (`sysLRst`'s device twin; the module docstring). -/
theorem untyped.retype.sysLRstDev (hA : P0.ArchTotal ar)
    (hNew : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      ((true : Bool) = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : (true : Bool) = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
      SysL st H' Cs OS ia ie r.2.1 ∧ (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧
        WinHi st r.2.1 aligned nt us win.val ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  obtain ⟨C, keep, hw1⟩ := utCrtP_resetDevA R e a a3 hU eres
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := id C.ar
  obtain ⟨n1, n12, n14⟩ := hdev rfl
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  obtain ⟨hn, -, hval⟩ := untyped.retype_size.okA ers
  have hzl := UtArgs.zalA R.ty R.ext R.cap R.utv hU
  have hS1 := C.stz
  obtain ⟨hSA, -, hK1⟩ := id hS1
  obtain ⟨hS1', -, hV1, hUZ1, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, hNl1, -, hTr1, hUi1⟩ := id hS1'
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hcd : ∀ j, j < win.val → ∃ z ∈ OS, CovBy (capA st s3 z) (djA dest off j) := fun j hj => by
    obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := C.zO j hj
    exact ⟨z, hz, by rw [ez]; exact hcv⟩
  have hR1 : UtRV st H OS s3 := by
    refine UtRV.mono (H := H) (fun y hy => ?_) fun q k hq => hq
    by_cases hyx : y = slot
    · rw [hyx, C.cap]
      have h1 := R.ur slot R.src
      rw [R.cap] at h1
      exact h1.fi
    · rw [keep y hy hyx]; exact R.ur y hy
  have stz := untyped.retype.stZ hA C.heap C.os C.stz a3 C.src C.cap nt us dest off win aligned true rfl C.hn C.hz
    hdev hal hfi hA0 hAw hNew C.core0 C.n0 C.nc C.hd C.dO C.dn C.dc hinj hcan C.hus hcd
  have fr := untyped.retype.fr hA C.heap C.os C.stz C.fr hHH' a3 C.src C.cap nt us dest off win aligned true rfl C.hn
    C.hz hdev hal hfi hA0 hAw hHn C.core0 C.n0 C.nc C.hd C.dO C.dn C.dc hinj hcan C.hus
  have cov := untyped.retype.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hA C.heap C.os ⟨hM1, hTr1, hUi1⟩ hNl1 hV1
    hUZ1 C.cz a3 C.src C.cap nt us dest off win aligned true rfl C.hn C.hz hdev hal hfi hA0 hAw hnA C.nc hnF C.hd C.dO
    C.dn C.dc hinj hcan C.hus (fun j hj => by
      obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := C.zO j hj
      exact ⟨z, hz, by rw [ez]; exact CovZ.cnode hcv⟩)
  have ur := untyped.retype.ur hA C.heap C.os C.stz hR1 a3 C.src C.cap nt us dest off win aligned true rfl C.hn C.hz
    hdev hal hfi hA0 hAw hNew hzl.1 hzl.2 (by rw [← hval]; exact untyped.retype_size.ge4 ers) C.core0 C.n0 C.nc C.hd
    C.dO C.dn C.dc hinj hcan C.hus
  have live : untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
      (LiveNamed st H' Cs OS ia ie r.2.1 ∧ ValidReplies st H' r.2.1 ∧ A64Layout st H' OS ia ie r.2.1) ∧
        ((BufInv st H' OS r.2.1 ∧
          CapInv st (IdP (L.idleW r.2.1) (L.mem r.2.1 (scA (L.idleW r.2.1)))) OS r.2.1 ∧
          (CapInv st (ScCapP H'.scs) OS r.2.1 ∧ CtOff st (L.ksb r.2.1) OS r.2.1 ∧
            (FrOff st Cs OS (L.ksb r.2.1) r.2.1 ∧ (EptSlot st H' OS r.2.1 ∧ IpcAl st H' r.2.1)))) ∧
          (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧ WinHi st r.2.1 aligned nt us win.val) ⦄ := by
    refine WP.spec_mono (utEnd_resetDevA R B.ly e a a3 hU eres hHH' hEx) ?_
    rintro r ⟨lo, hi, E⟩
    exact UtEnd.live (I := fun H2 O2 s2' =>
        (BufInv st H2 O2 s2' ∧ CapInv st (IdP (L.idleW s2') (L.mem s2' (scA (L.idleW s2')))) O2 s2' ∧
          (CapInv st (ScCapP H2.scs) O2 s2' ∧ CtOff st (L.ksb s2') O2 s2' ∧ (FrOff st Cs O2 (L.ksb s2') s2' ∧
            (EptSlot st H2 O2 s2' ∧ IpcAl st H2 s2')))) ∧
          (nt.val = 1 → WinT st s2' aligned (zA nt.val us) win.val) ∧ WinHi st s2' aligned nt us win.val) R B.ln B.vr
        B.ly
        (fun U => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (UtArgs.devTS hU),
          ⟨U.sc R B.ly B.sc (UtArgs.devTS hU) (fun _ _ _ h => h)
            (fun j hj h5 => ⟨us.val, hHn (UtArgs.dev5 hU h5) j hj _ (by rw [h5]; simp [newKind])⟩),
            U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (fun h => absurd h (by simp)),
              ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩,
          fun n => absurd n n1, fun h => (n14 h).elim⟩) (fun _ h _ => h) E
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and stz (WP.spec_and fr cov)) ur) live) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨⟨⟨-, h1⟩, h2, -, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8, h9⟩
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.cn, h8.1.bh, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
    h8.2.2.2.2.2.1, h8.2.2.2.2.2.2⟩, h9⟩

end rstsys

set_option maxHeartbeats 8000000 in
/-- **P1's retype-level creation top after a device reset, with `J7A`** (module docstring). -/
theorem utRt_j7RstDevA (hA : P0.ArchTotal ar) {H : Heap} {Z : XSetsA}
    {OS U Ac Pp0 Tb0 Ud Acd : Set U64} {Lv0 : U64 → Nat} {ia ie : Nat} {s s2 s3 : S} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {n : U64}
    (I : SysInvA st H Z.Cs OS U Ac Pp0 Tb0 Lv0 ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true)
      extra)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s extra slot) (Y : SymL st H Z.Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi true))
    (J : J7A st (J7R2A st ar n) Z H OS s σ m) (ko : HeapKsOff H (L.ksb s))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2) {a a3 : A}
    {aligned nt us dest off win : U64}
    (hU : UtArgs st s extra slot p sb fi true true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ H' : Heap,
      untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
        ∃ lo hi : Nat, UtEnd st H Z.Cs OS s slot p sb true H H' OS s3 r.2.1 lo hi aligned nt us dest off win ⦄ ∧
      untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
        ∃ (Vn : Set U64) (lo hi : Nat),
          S1aRtIn st H Z.Cs OS Ud Acd s ia ie slot p sb fi true extra H H' OS s3 r.2.1 lo hi aligned nt us dest off
            win ∧
          ArmQIVAt st H Z.Cs OS ia ie s H' (OS ∪ NewSl true nt us aligned win) Vn r.2.1 ∧
          HeapKsOff H' (L.ksb s) ∧
          ∀ (Z' : XSetsA) (σ' : Fl4SpecA64.State Unit) (m' : Fl4SpecA64.McState),
            UtJ7SplitA st Z Z' (OS ∪ NewSl true nt us aligned win) s r.2.1 slot p sb nt us aligned win.val →
              J7A st (J7R2A st ar n) Z' H' (OS ∪ NewSl true nt us aligned win) r.2.1 σ' m' ⦄ := by
  obtain ⟨Pt, Ub0, vr0, pools, C0, K0, vc, frame, hic0, sched, apart, frub, alub, vcub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits,
    h, sep, KLv, ktab, hik⟩ := J
  have vr := utAlUb_vrA vr0
  have C := utAlUb_colA C0
  have K := utAlUb_capA K0
  have al := utAlUb_alA Ub0
  have B := I.sysl
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨hdev, -, -, -, -, -, -, H', hNew, hHH', hHn, hEx⟩ :
      UtAr H p sb 0#u64 true aligned nt us dest off win := R.arith true aligned nt us dest off win hU
  have hUe := utEnd_resetDevA R B.ly e a a3 hU eres hHH' hEx
  refine ⟨H', hUe, ?_⟩
  obtain ⟨n1, n12, n14⟩ := hdev rfl
  have X' : ∀ lo hi : Nat, UtX H H lo hi us := fun _ _ => UtX.refl (UtArgs.us64 hU)
  have hw : win.val = 0 ∨ ∃ reset, UtArgs st s extra slot p sb fi true reset aligned nt us dest off win :=
    Or.inr ⟨_, hU⟩
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  obtain ⟨kp, restartW⟩ := restart_frame (OS := OS) R.os q e
  obtain ⟨C1, keep, hw1⟩ := utCrtP_resetDevA R e a a3 hU eres
  obtain ⟨x0, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he0 := hrs.1 rfl
  obtain ⟨Ac', Q', Rq', q', k', w', hact, q2, hDb2, hSt2, hF2, hCZ2, hb2', hcs2, hW2, hnd0, hnd2⟩ := R.restart e he0
  obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
  have hT2 : TreeA st OS G0 par0 s2 := treeA_of_mem hT0 kp
  have hT3 : TreeA st OS G0 par0 s3 := utRst_treeDevA R.os R.slotw hT2 R.src hcs2 (hnd2 G0 par0 hT2) eres
  have hfr := utRetype_frameDevA (ar := ar) hA C1 hT3 a3
  have v8 : (wa slot 8#u64).val = slot.val + 8 := wv (R.os.fit slot R.src) (by simp)
  have hsl : ∀ b, (b = slot ∨ b = wa slot 8#u64) → InOS OS b := by
    rintro b (rfl | rfl)
    · exact ⟨_, R.src, le_refl _, by have := R.os.fit _ R.src; omega⟩
    · exact ⟨slot, R.src, by rw [v8]; omega, by rw [v8]; omega⟩
  have hsw : ∀ b, (b = slot ∨ b = wa slot 8#u64) → W7.CapW H.tcbs H.omega H.frame b := fun b hb' => by
    rcases hb' with e' | e'
    · subst e'; exact R.os.cw0 R.src
    · subst e'; exact R.os.cw R.src (by simp) (by simp)
  -- every word off the slots, the restart write and the creation's slot words is kept
  have keepW : ∀ X : Set U64, (∀ b ∈ X, VsR (L.ksb s) Pt b) →
      untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r => ∀ b ∈ X, L.mem r.2.1 b = L.mem s b ⦄ := by
    intro X pt
    have outside : ∀ b ∈ X, OutsideObjs st H.tcbs Z.Cs s b := fun b hb => q.omega b (vr.om b (pt b hb))
    have tcb : ∀ {t k b : U64}, H t = some .tcb → k.val < 4096 → b ∈ X → wa t k ≠ b :=
      fun ht hk hb eq => out_ne_field (outside _ hb) ht (q.tcbs _ ht) hk (congrArg UScalar.val eq)
    have node : ∀ {s1 : S} {c o b : U64}, L.ksb s1 = L.ksb s → c ∈ Z.Cs → o.val < 4288 → b ∈ X →
        L.nodeAt s1 c o ≠ b := by
      intro s1 c o b hks hc ho hb eq
      rw [nodeAt_of_ksb hks] at eq
      exact out_ne_node (outside b hb) hc (q.nodes c hc) ho (congrArg UScalar.val eq)
    have restart : WritesIn st s s2 (fun b => b ∉ X) := restartW.mono fun b h hb => by
      rcases h with eq | eq
      · rw [stA_eq] at eq
        exact tcb q.curT (by simp) hb eq.symm
      · exact node rfl q.cur (by simp) hb eq.symm
    have rstX : WritesIn st s2 s3 (fun b => b ∉ X) :=
      hw1.mono fun b hb hbX => absurd (hsl b hb) (vr.os b (pt b hbX))
    refine WP.spec_mono hfr ?_
    rintro ⟨_, s', _⟩ E b hb
    have whole : WritesIn st s s' (fun b => b ∉ X) :=
      ((restart.trans rstX).trans E).mono fun b h hb => by
        rcases h with (out | out) | ⟨y, hy, hlo, hhi⟩
        · exact out hb
        · exact out hb
        · exact vr.os b (pt b hb) ⟨y, hy, hlo, hhi⟩
    exact whole.mem_eq (vr.al b (pt b hb)) (fun h => h hb)
  have owned := keepW {b | VsR (L.ksb s) Pt b ∧ S1aRetypeWordOwner st H OS Kt s b} (fun _ g => g.1)
  have hiW : untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
      HrW st (HvRt st OS s) s r.2.1 ⦄ := by
    have hg := h.footprint
    have hv : HvPt st Pt OS s := fun y hy t mp asid cap =>
      h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, mp, asid, cap⟩, Or.inl rfl⟩
    exact WP.spec_mono (keepW {b | ∃ t ∈ HvRt st OS s, b = wa t 4088#u64} (by
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, hv.rt ht, 4088#u64, by simp, by simp, rfl⟩))
      fun _ k t ht => k _ ⟨t, ht, rfl⟩
  have tabK : untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
      WritesIn st s r.2.1 (fun b => ¬ AsW (L.ksb s) b) ⦄ := by
    have F : TabF st H Z.Cs OS s := TabF.of vr q B.ly.ksw R.core0
    have w2 : WritesIn st s s2 (fun b => ¬ AsW (L.ksb s) b) := WritesIn.monoA restartW fun b _ hb' hT => by
      rcases hb' with e' | e'
      · exact F.tcb R.heap q.curT (K := layout.tcb.STATE) (by simp) hT e'.symm
      · exact F.node rfl F.cur F.ncur (by simp) hT e'.symm
    have w3 : WritesIn st s2 s3 (fun b => ¬ AsW (L.ksb s) b) :=
      WritesIn.monoA hw1 fun b _ hb' hT => F.os b hT (hsl b hb')
    refine WP.spec_mono hfr ?_
    rintro ⟨r, s', a'⟩ E
    refine WritesIn.monoA ((w2.trans w3).trans E) fun b _ hb' hT => ?_
    rcases hb' with (g | g) | ⟨y, hy, hlo, hhi⟩
    · exact g hT
    · exact g hT
    · exact F.os b hT ⟨y, hy, hlo, hhi⟩
  refine WP.spec_mono (WP.spec_and (untyped.retype.sysLRstDev D P B hcap e hU eres hA hNew hHH' hEx hHn)
    (WP.spec_and hUe (WP.spec_and tabK (WP.spec_and owned hiW)))) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨B', WT, WH⟩, ⟨lo, hi, E⟩, writes, words, hiw⟩
  have rt : S1aRtIn st H Z.Cs OS Ud Acd s ia ie slot p sb fi true extra H H' OS s3 s' lo hi aligned nt us dest off
      win := ⟨D, P, B, hcap, E, X' lo hi, hw, Or.inl rfl⟩
  have B'' : SysL st H' Z.Cs (OS ∪ NewSl true nt us aligned win) ia ie s' :=
    B'.growN (E.freshN (X' lo hi) B'.ly.ksw)
  obtain ⟨Ac2, hb2⟩ := R.blk2 e
  have hb3 : ∃ Ac, BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 :=
    ⟨Ac2, (W7.blk_of_capw hb2 hw1 fun b hb' => hsw b hb').1⟩
  have blk := UtEnd.blk R B.ly E (X' lo hi) hw ⟨hb3, fun _ n => WT n⟩
  have tk : TabKeep st s s' := TabKeep.ofW vr writes fun _ g => g
  have hR := UtEnd.rtArmI D P B Y hcap H H' OS s3 s' lo hi aligned nt us dest off win E (X' lo hi) hw (Or.inl rfl)
  have hE := UtEnd.s1aEndV D P B hcap C K al vc H H' OS s3 s' lo hi aligned nt us dest off win E (X' lo hi) hw
    (Or.inl rfl)
  obtain ⟨_, hQ⟩ := RtArmI.fin P.heap pools C.case.pobj B'' blk hR tk
  obtain ⟨Vn, Vc'', hVn, hVT, hsub, hC, hcol, hK⟩ := S1aEndV.fin P vr pools C B'' writes hE
  have words' : ∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem s' b = L.mem s b :=
    fun b g1 g2 => words b ⟨g1, g2⟩
  have roots : ∀ asid raw, ActiveAsidRoot st Pp s' asid raw ↔ ActiveAsidRoot st Pp s asid raw := fun asid raw =>
    tk.activeRootIff fun t ht o width al' =>
      let ⟨placed, owner⟩ := h.poolWordOwner P.heap ht width al'
      words' _ (Or.inl placed) owner
  have paths : ∀ tag asid sh base t,
      S1aPath st Pp n s' tag asid sh base t ↔ S1aPath st Pp n s tag asid sh base t := by
    intro tag asid sh base t
    refine S1aPath.iffOfWords roots ?_ ?_
    · intro asid raw entry tag
      obtain ⟨placed, owner⟩ := h.highWordOwner P.heap entry tag
      exact words' _ (Or.inl placed) owner
    · intro tag asid sh base t path o width al'
      obtain ⟨x, hx, root, off', z, obj, _, bound, address, _, key, ptr, _⟩ := h.pathWordObject path width
      exact words' _ (Or.inl (h.pathWord path width al'))
        (by rw [address]; exact ⟨root, .other z, obj, inObjWord P.heap obj bound, Or.inr ⟨x, hx, key, ptr⟩⟩)
  -- a device creation makes no `HighVSpace`
  have hn15 : nt.val < 15 := C1.hn
  have noHigh : ∀ x ∈ OS, capA st s x = .Null → ∀ t m asid, capA st s' x ≠ .HighVSpace t m asid := by
    intro x hx empty t m asid hc
    rcases utEnd_capsA E (y := x) with ⟨-, nfi, g⟩ | ⟨j, hj, -, g⟩ | ⟨-, -, g⟩
    · rw [g] at hc; cases hc
    · rw [g] at hc
      exact utNewCap_notHighA hn15 n14 hc
    · have := g hx
      have hxs : x ≠ slot := fun h => by rw [h, R.cap] at empty; cases empty
      rw [this, (keep x hx hxs).trans empty] at hc
      cases hc
  have fresh : ∀ {Q : U64 → Prop}, ∀ x ∈ OS, capA st s x = .Null →
      ∀ t m asid, capA st s' x = .HighVSpace t m asid → Q t :=
    fun x hx empty t m asid hc => absurd hc (noHigh x hx empty t m asid)
  have offState : (true : Bool) = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val :=
    fun g => absurd g (by simp)
  have ks' := E.heapKsOff (X' lo hi) offState ko
  have after : SysL st H' Z.Cs (s1aRtSlots OS true nt us aligned win) ia ie s' := B''
  obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
  have devs := UtEnd.devFrN D P B hcap E (X' lo hi) hw frame
  have hic := E.hiCap511 (X' lo hi) B.ly.ksw WH hiw hic0
  have tables := UtEnd.ptCapHG D P B hcap E (X' lo hi) hw (Or.inl rfl) h.pageTables h.footprint
  have R2 := rt.r2 h sep words' tk roots paths (fun x hx empty _ => fresh x hx empty) kinds after.sys.fr hic ks'
    tables
  refine ⟨Vn, lo, hi, rt, hQ.reVn hVT hVn, ks', fun Z' σ' m' F => ?_⟩
  exact utRt_j7MadeA rt vr C K al sched apart h sep (hQ.reVn hVT hVn |>.2.2.2.2.2.2.1 pools) hcol hK devs hic R2 rfl F
    (utAlUb_frA frub) (fun b hb m => vcub b hb m.1) ktab hik words' (fun x hx empty _ => fresh x hx empty)


end top

end

end Fl4ProofsA64.P3
