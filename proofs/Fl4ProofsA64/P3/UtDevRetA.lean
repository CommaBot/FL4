/-
P3 (aarch64, Stage 6 `dev`, D1): **P1's retype-level creation top at a device Untyped, with `J7A`** -- the device sibling
of `utRt_j7RetA` (`P3/UtDecRecA`): the creation end `UtEnd` / `S1aRtIn`, `ArmQIVAt`, `HeapKsOff` and the `J7A` hook of
`utCreate_recDevA`'s premises, at the retype call's own parameters.

* `untyped.retype.sysLDev`: `sysLRam`'s device twin (the retype-level `SysL` post).
* `untyped.retype.keepWordsDev`: a device creation writes only the words of `OS` slots (`utRetype_frameDevA`), so every
  word off the slots and off the restart write is kept.
* **`utRt_j7RetDevA`**: `utRt_j7RetA` at `dev = true`: no new TCB, VCPU or `HighVSpace` (`WinHi` is vacuous).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtDevTopA
import Fl4ProofsA64.P3.UtDecRecA
import Fl4ProofsA64.P1.S1aRtTopK
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap}
variable {OS Cs Pt Kt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
variable {U Ac Sg Scs Vc' Ub' Vc Ub : Set U64} {Z : U64 → Nat} {s0 s2 : S}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

set_option maxHeartbeats 4000000 in
/-- **The retype-level `SysL` post** (`sysLBH`'s non-reset device branch) at a device Untyped. -/
theorem untyped.retype.sysLDev (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi true) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi true))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    (hU : UtArgs st s0 extra slot p sb fi true false aligned nt us dest off win)
    (hNew : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      ((true : Bool) = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : (true : Bool) = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r =>
      SysL st H' Cs OS ia ie r.2.1 ∧ (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧
        WinHi st r.2.1 aligned nt us win.val ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ :
      UtAr H p sb fi true aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  obtain ⟨n1, -, -⟩ := hdev rfl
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
        ⟨fun n => absurd n n1, WH⟩⟩)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.1.cn, h8.1.1.bh, h8.1.2.1, h8.1.2.2.1, h8.1.2.2.2.1,
    h8.1.2.2.2.2.1, h8.1.2.2.2.2.2.1, h8.1.2.2.2.2.2.2⟩, h8.2⟩


end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- A device creation's new cap is no `HighVSpace` (its type is not 14). -/
theorem utNewCap_notHighA {n : Nat} (hn : n < 15) (h14 : n ≠ 14) {b u : U64} {d : Bool} {t a : U64} {m : Bool} :
    newCapA n b u d ≠ .HighVSpace t m a := by
  intro h
  interval_cases n <;> first | exact h14 rfl | (simp [newCapA] at h)

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 8000000 in
/-- **P1's retype-level creation top at a device Untyped, with `J7A`** (module docstring). -/
theorem utRt_j7RetDevA (hA : P0.ArchTotal ar) {H : Heap} {Z : XSetsA}
    {OS U Ac Pp0 Tb0 Ud Acd : Set U64} {Lv0 : U64 → Nat} {ia ie : Nat} {s s2 : S} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {n : U64}
    (I : SysInvA st H Z.Cs OS U Ac Pp0 Tb0 Lv0 ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true)
      extra)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s extra slot) (Y : SymL st H Z.Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi true))
    (J : J7A st (J7R2A st ar n) Z H OS s σ m) (ko : HeapKsOff H (L.ksb s))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64}
    (hU : UtArgs st s extra slot p sb fi true false aligned nt us dest off win) :
    ∃ H' : Heap,
      untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r =>
        ∃ lo hi : Nat, UtEnd st H Z.Cs OS s slot p sb true H H' OS s2 r.2.1 lo hi aligned nt us dest off win ⦄ ∧
      untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r =>
        ∃ (Vn : Set U64) (lo hi : Nat),
          S1aRtIn st H Z.Cs OS Ud Acd s ia ie slot p sb fi true extra H H' OS s2 r.2.1 lo hi aligned nt us dest off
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
      UtAr H p sb fi true aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hUe := utEnd_noResetA (ar := ar) hA R B.ly e a hU hHH' hEx hHn
  refine ⟨H', hUe, ?_⟩
  obtain ⟨n1, n12, n14⟩ := hdev rfl
  have X' : ∀ lo hi : Nat, UtX H H lo hi us := fun _ _ => UtX.refl (UtArgs.us64 hU)
  have hw : win.val = 0 ∨ ∃ reset, UtArgs st s extra slot p sb fi true reset aligned nt us dest off win :=
    Or.inr ⟨_, hU⟩
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have kp := (restart_frame (OS := OS) R.os q e).1
  have C1 : CrtP st H Z.Cs H.frame OS s2 slot p sb fi true aligned nt us dest off win := CrtP.of0 R e hU
  obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
  have hT2 : TreeA st OS G0 par0 s2 := treeA_of_mem hT0 kp
  have hfr := utRetype_frameDevA (ar := ar) hA C1 hT2 a
  -- the restart write
  have restartW := (restart_frame (OS := OS) R.os q e).2
  -- every word off the slots, the restart write and the creation's slot words is kept
  have keepW : ∀ X : Set U64, (∀ b ∈ X, VsR (L.ksb s) Pt b) →
      untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r => ∀ b ∈ X, L.mem r.2.1 b = L.mem s b ⦄ := by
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
    refine WP.spec_mono hfr ?_
    rintro ⟨_, s', _⟩ E b hb
    have whole : WritesIn st s s' (fun b => b ∉ X) :=
      (restart.trans E).mono fun b h hb => by
        rcases h with out | ⟨y, hy, hlo, hhi⟩
        · exact out hb
        · exact vr.os b (pt b hb) ⟨y, hy, hlo, hhi⟩
    exact whole.mem_eq (vr.al b (pt b hb)) (fun h => h hb)
  have owned := keepW {b | VsR (L.ksb s) Pt b ∧ S1aRetypeWordOwner st H OS Kt s b} (fun _ g => g.1)
  have hiW : untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r =>
      HrW st (HvRt st OS s) s r.2.1 ⦄ := by
    have hg := h.footprint
    have hv : HvPt st Pt OS s := fun y hy t mp asid cap =>
      h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, mp, asid, cap⟩, Or.inl rfl⟩
    exact WP.spec_mono (keepW {b | ∃ t ∈ HvRt st OS s, b = wa t 4088#u64} (by
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, hv.rt ht, 4088#u64, by simp, by simp, rfl⟩))
      fun _ k t ht => k _ ⟨t, ht, rfl⟩
  have tabK : untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r =>
      WritesIn st s r.2.1 (fun b => ¬ AsW (L.ksb s) b) ⦄ := by
    have F : TabF st H Z.Cs OS s := TabF.of vr q B.ly.ksw R.core0
    have w2 : WritesIn st s s2 (fun b => ¬ AsW (L.ksb s) b) := WritesIn.monoA restartW fun b _ hb' hT => by
      rcases hb' with e' | e'
      · exact F.tcb R.heap q.curT (K := layout.tcb.STATE) (by simp) hT e'.symm
      · exact F.node rfl F.cur F.ncur (by simp) hT e'.symm
    refine WP.spec_mono hfr ?_
    rintro ⟨r, s', a'⟩ E
    refine WritesIn.monoA (w2.trans E) fun b _ hb' hT => ?_
    rcases hb' with g | ⟨y, hy, hlo, hhi⟩
    · exact g hT
    · exact F.os b hT ⟨y, hy, hlo, hhi⟩
  refine WP.spec_mono (WP.spec_and (untyped.retype.sysLDev hA D P B hcap e a hU hNew hHH' hEx hHn)
    (WP.spec_and hUe (WP.spec_and tabK (WP.spec_and owned hiW)))) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨B', WT, WH⟩, ⟨lo, hi, E⟩, writes, words, hiw⟩
  have rt : S1aRtIn st H Z.Cs OS Ud Acd s ia ie slot p sb fi true extra H H' OS s2 s' lo hi aligned nt us dest off
      win := ⟨D, P, B, hcap, E, X' lo hi, hw, Or.inl rfl⟩
  have B'' : SysL st H' Z.Cs (OS ∪ NewSl true nt us aligned win) ia ie s' :=
    B'.growN (E.freshN (X' lo hi) B'.ly.ksw)
  have blk := UtEnd.blk R B.ly E (X' lo hi) hw ⟨R.blk2 e, fun _ n => WT n⟩
  have tk : TabKeep st s s' := TabKeep.ofW vr writes fun _ g => g
  have hR := UtEnd.rtArmI D P B Y hcap H H' OS s2 s' lo hi aligned nt us dest off win E (X' lo hi) hw (Or.inl rfl)
  have hE := UtEnd.s1aEndV D P B hcap C K al vc H H' OS s2 s' lo hi aligned nt us dest off win E (X' lo hi) hw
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
      rw [this, (kp.capA hx).trans empty] at hc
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
