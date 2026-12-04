/-
P1 (aarch64): **the RAM creation of a Retype decode after a reset, at the retype level**, from the reset's exit `s3`
(any successful `reset_untyped` from the restart state `s2`), at explicit creation parameters (A64-P3 Untyped,
Architect ruling (c); the `reset = true` sibling of `S1aRtTopK`). The reset's retype is `reset_untyped` followed by the
creation (`untyped.retype.resetEqA`), so the facts here are stated at `retype … false` from `s3`; at an unused untyped
`s3 = s2`. The decode-level lemmas' reset branches (`sysLBH`, `tabK`, `keepVsWords`, `newHighInit`) are restated at
that call. Merged P1 signatures are unchanged.

Named premises: none new. New theorems only.
-/
import Fl4ProofsA64.P1.S1aRtTopK
import Fl4ProofsA64.P3.UtCrtResetA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap}
variable {OS Cs Pt Kt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
variable {U Ac Sg Scs Vc' Ub' Vc Ub : Set U64} {Z : U64 → Nat} {s0 s2 s3 : S}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

/-- The retype that resets is the reset followed by the retype that does not. -/
theorem untyped.retype.resetEqA {s s3 : S} {a a3 : A} {slot base nt us dest off len : U64} {dev : Bool}
    (e : untyped.reset_untyped st ar s a slot = ok (core.result.Result.Ok (), s3, a3)) :
    untyped.retype st ar s a slot true base nt us dest off len dev =
      untyped.retype st ar s3 a3 slot false base nt us dest off len dev := by
  unfold untyped.retype
  simp only [Bool.false_eq_true, ↓reduceIte, e, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    uncurry_apply_pair]

section reset
variable (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    {a a3 : A}
    (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3))
include D P B hcap e hU eres

/-- A RAM reset's source has no CDT child. -/
theorem untyped.retype.rstChildlessA : cdt.ensure_no_children st s0 slot = ok (.Ok ()) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, resetEq, -⟩ := id hU
  obtain ⟨v, nc⟩ := resetEq.1 rfl
  cases v
  exact nc

/-- **The reset's exit**: the kept slots' ranges (`UtRV`) and A64 P1's `BlkOK` over the dropped heap. -/
theorem untyped.retype.rstExitA (hA : P0.ArchTotal ar) :
    UtRV st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s3 ∧
      ∃ Ac1, BlkOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).replies
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).ntfns
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scBits Ac1 s3 := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨C, keep, -⟩ := utCrtP_resetA hA R e a a3 hU eres
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨Ac, Q, Rq, q, k, w, hact, q2, hDb2, hSt2, hF2, hCZ2, hb2, hcs2, hW2, hnd0, hnd2⟩ := R.restart e he
  obtain ⟨hcap0, hpal, hfit, P0, hnode0, hsz⟩ := R.rst rfl he
  have P2 := DropOK.restart P0 q w hact
  have hnode2 : RegionOffNodes st Cs s2 p.val (p.val + 2 ^ sb.val) := by
    unfold RegionOffNodes LawfulStore.nodeBase at hnode0 ⊢; rw [w.1]; exact hnode0
  have hRk2 : ResetOK st H Cs s2 slot p sb fi false := ⟨by rw [capA_eq, hcs2], hpal, hfit, P2, hnode2, hsz⟩
  have hrun := resetP1Step_holds (st := st) hA H Cs Ac s2 a slot p sb fi false hb2 hRk2.1 R.slotw hpal hfit P2
    hnode2 hsz
  rw [eres, WP.spec_ok] at hrun
  obtain ⟨H2, Ac2, hbR, hsh, -, -⟩ := hrun
  have e2 := reset_heap_eq hsh
  subst e2
  refine ⟨?_, Ac2, hbR⟩
  refine UtRV.mono (H := H) (fun y hy => ?_) fun q k hq => (Heap.drop_eq_some.1 hq).2
  by_cases hyx : y = slot
  · rw [hyx, C.cap]
    have h1 := R.ur slot R.src
    rw [R.cap] at h1
    exact h1.fi
  · rw [keep y hy hyx]; exact R.ur y hy.1

variable (hNew : ∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
      (false = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : false = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
include hNew hHH' hEx hHn

set_option maxHeartbeats 4000000 in
/-- **The retype-level `SysL` post after a reset** (`sysLBH`'s RAM-reset branch) over the kept slots, with the new
`Tcb` window and the new `HighVSpace` words. -/
theorem untyped.retype.sysLRst (hA : P0.ArchTotal ar) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
      SysL st H' Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie r.2.1 ∧
        (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧ WinHi st r.2.1 aligned nt us win.val ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  obtain ⟨C, keep, hw1⟩ := utCrtP_resetA hA R e a a3 hU eres
  obtain ⟨hR1, -⟩ := untyped.retype.rstExitA D P B hcap e hU eres hA
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnd0, -⟩ := R.restart e he
  have F := DropF.of R (R.drop rfl he) hnd0
  obtain ⟨hsrc1, hnn, hRT, hBT, hKT, hIT, hhole, hH1, -, -, hkp, hkps, hoff⟩ := id F
  have hb0 : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  obtain ⟨hn, -, hval⟩ := untyped.retype_size.okA ers
  have hzl := UtArgs.zalA R.ty R.ext R.cap R.utv hU
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := id C.ar
  have hS1 := C.stz
  obtain ⟨hSA, -, hK1⟩ := id hS1
  obtain ⟨hS1', -, hV1, hUZ1, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, hNl1, -, hTr1, hUi1⟩ := id hS1'
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hcd : ∀ j, j < win.val → ∃ z ∈ OffR p.val (p.val + 2 ^ sb.val) OS, CovBy (capA st s3 z) (djA dest off j) :=
    fun j hj => by
      obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := C.zO j hj
      exact ⟨z, hz, by rw [ez]; exact hcv⟩
  have stz := untyped.retype.stZ hA C.heap C.os C.stz a3 C.src C.cap nt us dest off win aligned false rfl C.hn C.hz
    hdev hal hfi hA0 hAw hNew C.core0 C.n0 C.nc C.hd C.dO C.dn C.dc hinj hcan C.hus hcd
  have fr := untyped.retype.fr hA C.heap C.os C.stz C.fr hHH' a3 C.src C.cap nt us dest off win aligned false rfl C.hn
    C.hz hdev hal hfi hA0 hAw hHn C.core0 C.n0 C.nc C.hd C.dO C.dn C.dc hinj hcan C.hus
  have cov := untyped.retype.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hA C.heap C.os ⟨hM1, hTr1, hUi1⟩ hNl1 hV1
    hUZ1 C.cz a3 C.src C.cap nt us dest off win aligned false rfl C.hn C.hz hdev hal hfi hA0 hAw hnA C.nc hnF C.hd C.dO
    C.dn C.dc hinj hcan C.hus (fun j hj => by
      obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := C.zO j hj
      exact ⟨z, hz, by rw [ez]; exact CovZ.cnode hcv⟩)
  have ur := untyped.retype.ur hA C.heap C.os C.stz hR1 a3 C.src C.cap nt us dest off win aligned false rfl C.hn C.hz
    hdev hal hfi hA0 hAw hNew hzl.1 hzl.2 (by rw [← hval]; exact untyped.retype_size.ge4 ers) C.core0 C.n0 C.nc C.hd
    C.dO C.dn C.dc hinj hcan C.hus
  have live : untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
      (LiveNamed st H' Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie r.2.1 ∧ ValidReplies st H' r.2.1 ∧
          A64Layout st H' (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie r.2.1) ∧
        ((BufInv st H' (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
          CapInv st (IdP (L.idleW r.2.1) (L.mem r.2.1 (scA (L.idleW r.2.1)))) (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
          (CapInv st (ScCapP H'.scs) (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
            CtOff st (L.ksb r.2.1) (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧
            (FrOff st Cs (OffR p.val (p.val + 2 ^ sb.val) OS) (L.ksb r.2.1) r.2.1 ∧
              (EptSlot st H' (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ∧ IpcAl st H' r.2.1)))) ∧
          (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧ WinHi st r.2.1 aligned nt us win.val) ⦄ := by
    refine WP.spec_mono (WP.spec_and (utEnd_resetA hA R B.ly e a a3 hU eres hHH' hEx hHn)
      (untyped.retype.liveRWH hA C hb0 a3)) ?_
    rintro r ⟨E, -, -, WT, WH⟩
    exact UtEnd.live (I := fun H2 O2 s2' =>
        (BufInv st H2 O2 s2' ∧ CapInv st (IdP (L.idleW s2') (L.mem s2' (scA (L.idleW s2')))) O2 s2' ∧
          (CapInv st (ScCapP H2.scs) O2 s2' ∧ CtOff st (L.ksb s2') O2 s2' ∧ (FrOff st Cs O2 (L.ksb s2') s2' ∧
            (EptSlot st H2 O2 s2' ∧ IpcAl st H2 s2')))) ∧
          (nt.val = 1 → WinT st s2' aligned (zA nt.val us) win.val) ∧ WinHi st s2' aligned nt us win.val) R B.ln B.vr
        B.ly
        (fun U => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (fun h => absurd h (by simp)),
          ⟨U.sc R B.ly B.sc (fun h => absurd h (by simp)) hkps
            (fun j hj h5 => ⟨us.val, hHn rfl j hj _ (by rw [h5]; simp [newKind])⟩),
            U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (fun _ _ _ x hx => by
              have := (CrtA.of_args R hU).pa
              have := (CrtA.of_args R hU).aw
              rcases hx.2 with h | h <;> omega), ⟨U.ept R.heap B0 B.ep R.cap,
                U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩, fun n => WT n, WH⟩) hBT E
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and stz (WP.spec_and fr cov)) ur) live) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨⟨⟨-, h1⟩, h2, -, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8, h9⟩
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.cn, h8.1.bh, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
    h8.2.2.2.2.2.1, h8.2.2.2.2.2.2⟩, h9⟩

end reset

section frames
variable (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    {a a3 : A}
    (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3))
include D P B hcap e hU eres

set_option maxHeartbeats 4000000 in
/-- The restart write, the reset and the creation's frame, at any word set off the objects the decode keeps. -/
theorem untyped.retype.tabKRst (hA : P0.ArchTotal ar) (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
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
  obtain ⟨C, -, hw1⟩ := utCrtP_resetA hA R e a a3 hU eres
  have w3 : WritesIn st s0 s3 (fun b => ¬ AsW (L.ksb s0) b) :=
    WritesIn.monoA (w2.trans hw1) fun b _ hb' hT => Or.elim hb' (· hT)
      (F.rst w.1 w.2.1 hKs R.src (R.os.fit slot R.src) hT)
  refine WP.spec_mono (untyped.retype.liveR hA (C.widen (hX _ fun x hx => hx.1)) hb0 a3) ?_
  rintro ⟨r, s', a'⟩ ⟨E, -⟩
  refine WritesIn.monoA (w3.trans E.fr) fun b _ hb' hT => ?_
  rcases hb' with h | h
  · exact h hT
  · refine F.notRFw R.heap (fun t ht => (Heap.drop_eq_some.1 ht).2) w3.1 (fun _ hT _ ⟨g1, g2⟩ => ?_) hT h
    have h1 := (CrtA.of_args R hU).pa
    have h2 := (CrtA.of_args R hU).aw
    exact F.reg hKs hT ⟨by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- A reset and its creation keep the placed VSpace words off the source's region. -/
theorem untyped.retype.keepVsWordsRst (hA : P0.ArchTotal ar)
    (vr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) {X : Set U64}
    (pt : ∀ b ∈ X, VsR (L.ksb s0) Pt b)
    (resetOff : ∀ b ∈ X, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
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
  have slotOff : ∀ b ∈ X, ¬ (b = slot ∨ b = wa slot 8#u64) := by
    intro b hb
    rintro (e' | e')
    · rw [e'] at hb
      have hfit := R.os.fit slot R.src
      have hzero : (0#u64 : U64).val = 0 := rfl
      have eq : wa slot 0#u64 = slot := UScalar.eq_of_val_eq (by
        rw [wadd_val (by rw [hzero]; omega), hzero, Nat.add_zero])
      exact osOff slot R.src 0#u64 (by simp) (eq.symm ▸ hb)
    · exact osOff slot R.src 8#u64 (by simp) (e' ▸ hb)
  have w := (restart_frame R.os q e).2
  have restart : WritesIn st s0 s2 (fun b => b ∉ X) := w.mono fun b h hb => by
    rcases h with eq | eq
    · rw [stA_eq] at eq
      exact tcb q.curT (by simp) hb eq.symm
    · exact node rfl q.cur (by simp) hb eq.symm
  obtain ⟨C, -, hw1⟩ := utCrtP_resetA hA R e a a3 hU eres
  have skipReset : ∀ b ∈ X, ¬ RstW st s2 slot p sb b := by
    intro b hb
    rintro (h | h | h)
    · exact resetOff b hb h
    · exact slotOff b hb h
    · rcases PPW.of w.1 w.2.1 h with h | h | h
      · exact vr.ks b (pt b hb) _ (by simp) h.symm
      · exact node rfl q.cur (by simp) hb h.symm
      · exact node rfl q.cur (by simp) hb h.symm
  have afterReset : WritesIn st s0 s3 (fun b => b ∉ X) :=
    (restart.trans (hw1.mono fun b h hb => skipReset b hb h)).mono fun _ h => h.elim id id
  have arith := UtArgs.arithA R.ty R.ext R.cap R.utv hU
  have offWindow : ∀ b ∈ X, WKA nt →
      ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    fun b hb _ ⟨l, u⟩ => resetOff b hb ⟨le_trans (CrtA.of_args R hU).pa l, lt_of_lt_of_le u arith.2.2.2.2.1⟩
  have positive : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  refine WP.spec_mono (untyped.retype.liveR hA (C.widen (X := X) (fun x hx o ho _ => osOff x hx.1 o ho))
    positive a3) ?_
  rintro ⟨_, s', _⟩ ⟨E, _⟩ b hb
  have whole : WritesIn st s0 s' (fun b => b ∉ X) :=
    (afterReset.trans E.fr).mono fun b h hb => by
      rcases h with out | (⟨t, ht, k, hk, eq⟩ | ⟨_, out⟩) | ⟨wk, lo, hi⟩ | eq | ⟨t, ht, eq⟩
      · exact out hb
      · exact tcb (Heap.drop_eq_some.1 ht).2 (by omega) hb eq.symm
      · exact out (Set.mem_union_right _ hb)
      · exact offWindow b hb wk ⟨lo, hi⟩
      · exact node afterReset.1 R.core0 (by simp) hb eq.symm
      · exact tcb (Heap.drop_eq_some.1 ht).2 (by simp) hb eq.symm
  exact whole.mem_eq (vr.al b (pt b hb)) (fun h => h hb)

set_option maxHeartbeats 2000000 in
/-- Each null slot off the source's region that the creation names as a `HighVSpace` holds an initialized root. -/
theorem untyped.retype.newHighInitRst (hA : P0.ArchTotal ar) {KLv : U64 → Nat} (K : KTab ar Kt KLv) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
      ∀ x ∈ OS, capA st s0 x = .Null →
        (cdt.ensure_no_children st s0 slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
        ∀ t m asid, capA st r.2.1 x = .HighVSpace t m asid → S1aHighInit st Kt r.2.1 t ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have childless := untyped.retype.rstChildlessA D P B hcap e hU eres
  obtain ⟨C, keep, -⟩ := utCrtP_resetA hA R e a a3 hU eres
  have positive : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  have full := (UtArgs.zalA R.ty R.ext R.cap R.utv hU).1
  refine WP.spec_mono (untyped.retype.newHighInit hA K C positive full a3) ?_
  intro r new x hx empty off t m asid held
  have xs : x ≠ slot := by
    rintro rfl
    rw [R.cap] at empty
    cases empty
  have xo : x ∈ OffR p.val (p.val + 2 ^ sb.val) OS := ⟨hx, off childless⟩
  exact new x xo ((keep x xo xs).trans empty) t m asid held

end frames

section joint
variable (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    {a a3 : A}
    (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3))
include D P B hcap e hU eres

set_option maxHeartbeats 4000000 in
/-- **The retype-level joint post after a reset**: `S1aRtTopK`'s `s1aTopRam` over the dropped heap and slots. The
creation end `S1aRtIn` has `H1` the dropped heap, `s1` the reset's exit and the hole the whole region. -/
theorem untyped.retype.s1aTopRst (hA : P0.ArchTotal ar) (Y : SymL st H Cs s0)
    {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s0) (sep : S1aKtUt st OS Kt s0)
    {KLv : U64 → Nat} (kt : KTab ar Kt KLv)
    (hNew : ∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
      (false = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : false = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
      ∃ (Vn Vc'' : Set U64),
        S1aRtIn st H Cs OS U Ac s0 ia ie slot p sb fi false extra (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) H'
          (OffR p.val (p.val + 2 ^ sb.val) OS) s3 r.2.1 p.val (p.val + 2 ^ sb.val) aligned nt us dest off win ∧
        ArmQIVAt st H Cs OS ia ie s0 H' (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) Vn
          r.2.1 ∧ TabKeep st s0 r.2.1 ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) r.2.1 ∧
        S1aArmCol st H' Cs (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) Vc'' Ub r.2.1 ∧
        S1aCapCol st H' (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) Ub r.2.1 ∧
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
  have childless := untyped.retype.rstChildlessA D P B hcap e hU eres
  have X : UtX H (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p.val (p.val + 2 ^ sb.val) us :=
    UtX.drop (R.ur.rin R.src R.cap) (UtArgs.us64 hU)
  -- the words of live objects and kernel tables
  have owned : untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
      ∀ b ∈ {b | VsR (L.ksb s0) Pt b ∧ S1aRetypeWordOwner st H OS Kt s0 b}, L.mem r.2.1 b = L.mem s0 b ⦄ := by
    refine untyped.retype.keepVsWordsRst D P B hcap e hU eres hA vr
      (X := {b | VsR (L.ksb s0) Pt b ∧ S1aRetypeWordOwner st H OS Kt s0 b}) (fun _ g => g.1) ?_
    intro b hb'
    obtain ⟨t, k, obj, inside, kernel | held⟩ := hb'.2
    · obtain ⟨ht, rfl⟩ := kernel
      have off := sep t ht slot P.src p sb fi false source
      obtain ⟨lo, hi⟩ := inside
      change b.val < t.val + 4096 at hi
      rcases off with left | right <;> omega
    · exact untypedWordOffNamed P B source childless obj inside held
  -- the high roots' reserved words
  have hiWords : untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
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
    have resetOff : ∀ b ∈ X, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
      rintro b ⟨t, ht, rfl⟩ bounds
      have named := ht
      obtain ⟨x, hx, m, asid, hc⟩ := named
      have hoff := PtHG.keyOffNC P B R.src R.cap childless hg hx
        (by rw [hc]; exact RngKeyA.hv t m asid) (by rw [hc, ptrA_hv]) (hv.rt ht)
      rw [val t ht] at bounds
      omega
    exact WP.spec_mono (untyped.retype.keepVsWordsRst D P B hcap e hU eres hA vr pt resetOff)
      fun _ k t ht => k _ ⟨t, ht, rfl⟩
  refine WP.spec_mono (WP.spec_and (untyped.retype.sysLRst D P B hcap e hU eres hNew hHH' hEx hHn hA)
    (WP.spec_and (utEnd_resetA hA R B.ly e a a3 hU eres hHH' hEx hHn)
      (WP.spec_and (untyped.retype.tabKRst D P B hcap e hU eres hA vr)
        (WP.spec_and owned (WP.spec_and hiWords
          (untyped.retype.newHighInitRst D P B hcap e hU eres hA kt)))))) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨B', WT, WH⟩, E, writes, words, hiw, fresh⟩
  have hw : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi false reset aligned nt us dest off win :=
    Or.inr ⟨_, hU⟩
  have hp : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) = H ∨
      (false = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ p.val = p.val ∧
        p.val + 2 ^ sb.val = p.val + 2 ^ sb.val) :=
    Or.inr ⟨rfl, ⟨(), childless⟩, rfl, rfl⟩
  have rt : S1aRtIn st H Cs OS U Ac s0 ia ie slot p sb fi false extra (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) H'
      (OffR p.val (p.val + 2 ^ sb.val) OS) s3 s' p.val (p.val + 2 ^ sb.val) aligned nt us dest off win :=
    ⟨D, P, B, hcap, E, X, hw, hp⟩
  have B'' : SysL st H' Cs (OffR p.val (p.val + 2 ^ sb.val) OS ∪ NewSl false nt us aligned win) ia ie s' :=
    B'.growN (E.freshN X B'.ly.ksw)
  have hbR := (untyped.retype.rstExitA D P B hcap e hU eres hA).2
  have blk := UtEnd.blk R B.ly E X hw ⟨hbR, fun _ n => WT n⟩
  have tk : TabKeep st s0 s' := TabKeep.ofW vr writes fun _ g => g
  have hR := UtEnd.rtArmI D P B Y hcap _ H' _ s3 s' _ _ aligned nt us dest off win E X hw hp
  have hE := UtEnd.s1aEndV D P B hcap C K hal hVC _ H' _ s3 s' _ _ aligned nt us dest off win E X hw hp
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
  exact ⟨Vn, Vc'', rt, hQ.reVn hVT hVn, tk, hsub, hC, hcol, hK, words', roots, paths, fresh, hiw, WH⟩

end joint

end Fl4ProofsA64.P1.W7.R.ST
