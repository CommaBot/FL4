/-
P3 (aarch64, A64-P3 Untyped, Architect ruling (c)): **the decode-level top theorem of a RAM retype without a
reset**: `untyped::decode` refines the spec and, for every outcome of the spec's `invoke_untyped` body, the whole
record `JStage3A` holds after it.

* **`utRt_j7RetA`**: `utRt_j7TopA` at the retype level, with explicit creation parameters (A64 P1's
  `untyped.retype.s1aTopRam`): the creation end `S1aRtIn`, `ArmQIVAt`, `HeapKsOff` and the `J7A` hook.
* **`utDecode_recNoResetA`**: `utDecode_postA`'s proof with `utRt_j7RetA` and `utCreate_recA` at the one creation.

For an outcome `r` of the body the record holds at `utInvStA … r.2`, the outcome of `fl4InvokeUntypedA64` (the body
followed by `vcpu::init` on new VCPUs; membership `UtInvVcA`, `P3/UtApRec6A`).

Premises: those of `utDecode_postA`. New theorems only.
-/
import Fl4ProofsA64.P1.S1aKtRetype
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P3.UtRtTopA
import Fl4ProofsA64.P3.UtRtRecTopA
import Fl4ProofsA64.P1.S1aRtTopK

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **P1's creation top at the retype level with `J7A`** (module docstring). -/
theorem utRt_j7RetA (hA : P0.ArchTotal ar) {H : Heap} {Z : XSetsA}
    {OS U Ac Pp0 Tb0 Ud Acd : Set U64} {Lv0 : U64 → Nat} {ia ie : Nat} {s s2 : S} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {n : U64}
    (I : SysInvA st H Z.Cs OS U Ac Pp0 Tb0 Lv0 ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false)
      extra)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s extra slot) (Y : SymL st H Z.Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (J : J7A st (J7R2A st ar n) Z H OS s σ m) (ko : HeapKsOff H (L.ksb s))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64}
    (hU : UtArgs st s extra slot p sb fi false false aligned nt us dest off win) :
    ∃ H' : Heap,
      untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
        ∃ lo hi : Nat, UtEnd st H Z.Cs OS s slot p sb false H H' OS s2 r.2.1 lo hi aligned nt us dest off win ⦄ ∧
      untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
        ∃ (Vn : Set U64) (lo hi : Nat),
          S1aRtIn st H Z.Cs OS Ud Acd s ia ie slot p sb fi false extra H H' OS s2 r.2.1 lo hi aligned nt us dest off
            win ∧
          ArmQIVAt st H Z.Cs OS ia ie s H' (OS ∪ NewSl false nt us aligned win) Vn r.2.1 ∧
          HeapKsOff H' (L.ksb s) ∧
          ∀ (Z' : XSetsA) (σ' : Fl4SpecA64.State Unit) (m' : Fl4SpecA64.McState),
            UtJ7SplitA st Z Z' (OS ∪ NewSl false nt us aligned win) s r.2.1 slot p sb nt us aligned win.val →
              J7A st (J7R2A st ar n) Z' H' (OS ∪ NewSl false nt us aligned win) r.2.1 σ' m' ⦄ := by
  obtain ⟨Pt, Ub0, vr0, pools, C0, K0, vc, frame, hic0, sched, apart, frub, alub, vcub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits,
    h, sep, KLv, ktab, hik⟩ := J
  have vr := utAlUb_vrA vr0
  have C := utAlUb_colA C0
  have K := utAlUb_capA K0
  have al := utAlUb_alA Ub0
  have B := I.sysl
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have offState : (false : Bool) = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun _ =>
    (R.stz.2.2 slot R.src p sb fi R.cap).2
  obtain ⟨-, -, -, -, -, -, -, H', hNew, hHH', hHn, hEx⟩ :
      UtAr H p sb fi false aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hUe := utEnd_noResetA (ar := ar) hA R B.ly e a hU hHH' hEx hHn
  refine ⟨H', hUe, ?_⟩
  have fresh1 : untyped.retype st ar s2 a slot false aligned nt us dest off win false ⦃ r =>
      ∀ x ∈ OS, capA st s x = .Null →
        (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
        ∀ t m asid, capA st r.2.1 x = .HighVSpace t m asid → S1aHighInit st (Kt1 ar) r.2.1 t ⦄ := by
    have pos : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
    obtain ⟨_, hb⟩ := R.blk
    obtain ⟨_, _, q0⟩ := hb.1
    have kp := (restart_frame (OS := OS) R.os q0 e).1
    refine WP.spec_mono (untyped.retype.newHighInit hA (Kt1.ktab ktab) (CrtP.of0 R e hU) pos
      (UtArgs.zalA R.ty R.ext R.cap R.utv hU).1 a) ?_
    intro _ new x hx empty _
    exact new x hx ((kp.capA hx).trans empty)
  refine WP.spec_mono (WP.spec_and (untyped.retype.s1aTopRam D P B hcap e hU hA Y vr pools C K al vc h sep ktab a hNew
    hHH' hEx hHn hUe) fresh1) ?_
  rintro ⟨r, q, a'⟩ ⟨⟨Vn, Vc'', lo, hi, rt, arm, tab, hsub, h4, h5, h6, words, roots, paths, fresh, keep, init⟩, fr1⟩
  have E := rt.creation
  have X := rt.kept
  have after : SysL st H' Z.Cs (s1aRtSlots OS false nt us aligned win) ia ie q := arm.1
  obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
  have ks' := E.heapKsOff X offState ko
  have devs := UtEnd.devFrN D P B hcap E X rt.window frame
  have hic := E.hiCap511 X B.ly.ksw init keep hic0
  have tab' := tab
  have tables := UtEnd.ptCapHG D P B hcap rt.creation rt.kept rt.window rt.reset h.pageTables h.footprint
  have R2 := rt.r2 h sep words tab roots paths fresh kinds after.sys.fr hic ks' tables
  refine ⟨Vn, lo, hi, rt, arm, ks', fun Z' σ' m' F => ?_⟩
  exact utRt_j7MadeA rt vr C K al sched apart h sep (arm.2.2.2.2.2.2.1 pools) h5 h6 devs hic R2 rfl F
    (utAlUb_frA frub) (fun b hb m => vcub b hb m.1) ktab hik words fr1

end top

section site2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The decode-level top, no reset** (module docstring). -/
theorem utDecode_recNoResetA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false))
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hfm : A64FrameMasks st s)
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (hchild : ∃ x, σ.cdt x = some sl)
    (hnew : ∀ aligned nt us dest off win : U64,
      UtArgs st s ex (cslotAddrA sl) p sb fi false false aligned nt us dest off win →
      PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s) ∧
        ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl false base retypeBase t us slots false ∧ res.1 = .Ok () ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ aligned nt usF dest off win : U64,
              UtArgs st s ex (cslotAddrA sl) p sb fi false false aligned nt usF dest off win ∧
              (∃ r, r ∈ (utRtBodyA sl base retypeBase t us slots false (stUpdA σ σ.curThread xT .restart)).1) ∧
              ∀ r ∈ (utRtBodyA sl base retypeBase t us slots false (stUpdA σ σ.curThread xT .restart)).1,
                UtInvVcA t retypeBase us slots r.2 ∧
                UtKeepA (stUpdA σ σ.curThread xT .restart) (utInvStA t retypeBase us slots r.2) ∧ ∃ (H'' : Heap) (Z'' : XSetsA) (OS'' U'' Ac' Pp'' Tb'' N'' E'' Rp'' : Set U64)
                    (stack'' : U64 → List U64) (κ'' : U64 → U64) (m'' : McState),
                  JStage3A st AR Z'' H'' OS'' U'' Ac' Pp'' Tb'' Lv ia ie N'' E'' Rp'' Bf stack'' κ'' n (J5A st)
                    (J7A st (J7R2A st ar nA)) res.2.1 res.2.2 (utInvStA t retypeBase us slots r.2) m'' ∧
                  Z'' = utRecZA Z (cslotAddrA sl) nt usF aligned dest off win ∧
                  OS'' = OS ∪ NewSl false nt usF aligned win ∧
                  m'' = utRtMA m (UtOfTyA 1 nt usF aligned win.val)) res ⦄ := by
  have Je := J.toJEntA
  have hV : SlotsValidA Z.th (L.mem s) := Je.j.1.cv
  have hpos : ∀ p k, Z.th p = some k → 0 < k.size := fun p k h => by
    cases k with
    | cnode r => exact Nat.two_pow_pos _
    | tcb => exact Nat.succ_pos _
    | other z => exact J.thPos p z h
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hR := Je.j.1.st
  have hC := Je.j.1.cdt
  have hP := Je.j.1.place
  have hO := Je.sys.ent.os
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    hC.tree.grow hsub fun x hx hn => hnul x hx hn
  have hAs : AbsSlotA Z.th sl := by
    obtain ⟨q, e, hq⟩ := hsrc
    exact ⟨q, e, Or.inl hq⟩
  have hsO : cslotAddrA sl ∈ OS := hsub _ (hAs.isSlot hP)
  have R := UtDecP.of_live D Je.sys.sysl.sys P hcapF Je.sys.sysl.ln Je.sys.sysl.vr Je.sys.sysl.ly
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi false := R.cap
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s = ok true :=
    Je.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hcap]; rfl)
  have hsb : sb.val ≤ 39 := J.utBlk _ hsO p sb fi false hcap
  refine untyped_decode_refinesA ar Z.th s a σ Z.G hR hV hP hO hTr hC hsub hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs sl hAs hsO p sb fi false hcap hrv hsb R.utv.2.2 ex exs hex _ ?_
  intro nt us dest off win t rd reset fiv _ X hU
  have hres : reset = false := by
    rw [X.resetEq]
    exact decide_eq_false (fun h => h hchild)
  subst hres
  generalize (⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ : U64) = aligned at hU ⊢
  -- the caller's restart
  obtain ⟨Rp', Nt', extra', sp', hPpl⟩ := RS.pl
  obtain ⟨xT, hkT, hst, -, J2, Y2, hOS1, -⟩ := J.of_restartCurA hPpl RS.sym RS.run D.nvm RS.cur RS.vs RS.vc
  rw [hst, bind_ok]
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs2
  set σ2 := stUpdA σ σ.curThread xT .restart with hσ2
  have C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi false aligned nt us dest off win :=
    CrtP.of0 R hst hU
  obtain ⟨-, hal8, -, hA0, hAw, -, -, H', -, hHH', hHn, hEx⟩ :
      UtAr H p sb fi false aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := treeA_of_mem hTr hOS1
  have hS2 : StateRelA Z.th (L.mem s2) σ2 := J2.j.1.st
  have hC2 : CdtRelA st Z.th s2 σ2 Z.G := J2.j.1.cdt
  have hks : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have hrev : revA (L.mem s2) (cslotAddrA sl) = true := by
    have e24 := (hOS1 _ hsO).2.2.2
    have h0 := revA_of_revocableA hrv
    unfold revA at h0 ⊢
    rw [e24]; exact h0
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi false := by rw [hOS1.capA hsO]; exact hcap
  obtain ⟨hP', hno⟩ := hnew aligned nt us dest off win hU
  have hb0 : 0 < aligned.val := by
    have hp0 : 0 < p.val := J.sys.sysl.ly.ut0 _ hsO p sb fi hcap
    have g := (CrtA.of_args R hU).pa
    omega
  -- the window is aligned to the object size
  have CA := CrtA.of_args R hU
  have h1 : p.val + fi.val ≤ aligned.val := C.ar.2.2.2.1
  have h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val := C.ar.2.2.2.2.1
  have hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0 := by
    obtain ⟨y, -, -, idx, dep, val, ers, hv64, -, -, -, eal, -, -⟩ := id hU
    obtain ⟨-, -, ev⟩ := untyped.retype_size.okA ers
    rw [ev] at eal hv64
    simp only [Bool.false_eq_true, ↓reduceIte] at eal
    have fw : (core.num.U64.wrapping_add p fi).val = p.val + fi.val := by
      rw [wa_valP]
      refine Nat.mod_eq_of_lt ?_
      have := CA.pf
      have := C.ar.2.2.1
      omega
    have hw1 : 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val :=
      Nat.le_mul_of_pos_left _ (by have := X.window.1; omega)
    have g := align_up_valA hv64 (by rw [fw]; have := CA.pf; omega) eal
    rw [g]
    exact Nat.mul_mod_left _ _
  have hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans h2 CA.pf
  have hks : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have sA : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; exact field_aligned (J.sq.tcbs _ J.sq.curT) (by simp) (by simp)
  have noch : ¬ ∃ v, cdt.ensure_no_children st s (cslotAddrA sl) = ok (.Ok v) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hres, -⟩ := id hU
    exact fun g => absurd (hres.2 g) (by simp)
  -- a new `HighVSpace` window is in the kernel window: its untyped is ([J] `utWin`)
  have hkw : nt.val = 14 → 18446603336221196288 ≤ aligned.val := fun _ => by
    have w := (J.utWin _ hsO p sb fi hcap).1
    have e : layout.PPTR_BASE.val = 18446603336221196288 := by simp [layout.PPTR_BASE]
    omega
  obtain ⟨H', hUe, hJ7⟩ := utRt_j7RetA hA J.sys D P RS.sym hcapF J.j7 J.ko hst a hU
  refine WP.spec_mono (WP.spec_and
    (utCreate_recA hA J J2 C X hcap hsrc hUe hb0 hal8 hpf hal2 (by rw [hks]; exact hP') hno hVP hKt hK0
      hkw noch RS.vs (fun b hb hne => mem_wr_ne' sA hb hne.symm)) hJ7) fun res g => ?_
  obtain ⟨⟨hok, ne, K⟩, Vn, lo, hi, rt, arm, ko', j7at⟩ := g
  refine ⟨_, _, _, _, _, rfl, hok, xT, hkT, aligned, nt, us, dest, off, win, hU, ne, fun r hr => ?_⟩
  obtain ⟨vm, kp, Ac', g⟩ := K r hr H' Vn _ _ lo hi _ rt arm ko' j7at
  exact ⟨vm, kp, _, _, _, _, _, _, _, _, _, _, _, _, _, g, rfl, rfl, rfl⟩

end site2

end

end Fl4ProofsA64.P3
