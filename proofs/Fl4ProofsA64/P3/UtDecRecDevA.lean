/-
P3 (aarch64, Stage 6 `dev`, D1): **the decode-level top theorem of a device Untyped retype with a CDT child (no reset)**:
`untyped::decode` refines the spec's `fl4DecodeUntypedInvocationVirt` and, for every outcome of the spec's
`invoke_untyped` body, the whole record `JStage3A` holds after it, at the sets `utDevZA` (only the CDT ghost grows), the
same heap, slots, user words and multi-core view.

`utDecode_recDevA` is `utDecode_recNoResetA` at `dev = true` (`P3/UtDecRecA`): the decode refinement is `dev`-generic
(`untyped_decode_refinesA`); the creation is `utRt_j7RetDevA` (`P3/UtDevRetA`, P1's creation end) and `utCreate_recDevA`
(`P3/UtDevTopA`, the record after it). A device retype makes frames or Untypeds only, so none of the RAM arguments about
VCPUs, TCBs and `HighVSpace`s (`hVP`, `hKt`, `hK0`, `hkw`) is needed.

Premises: those of `utDecode_recNoResetA` minus the four above ([P] `A64FrameMasks`, virtualization, fan-out 256).
New theorems only.
-/
import Fl4ProofsA64.P3.UtDecRecA
import Fl4ProofsA64.P3.UtDevRetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section site2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The decode-level top on a device Untyped with a CDT child** (module docstring). -/
theorem utDecode_recDevA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true) ex)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi true))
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
    :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi true) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi true)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl false base retypeBase t us slots true ∧ res.1 = .Ok () ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ aligned nt usF dest off win : U64,
              UtArgs st s ex (cslotAddrA sl) p sb fi true false aligned nt usF dest off win ∧
              (∃ r, r ∈ (utRtBodyA sl base retypeBase t us slots true (stUpdA σ σ.curThread xT .restart)).1) ∧
              ∀ r ∈ (utRtBodyA sl base retypeBase t us slots true (stUpdA σ σ.curThread xT .restart)).1,
                UtInvVcA t retypeBase us slots r.2 ∧
                UtKeepA (stUpdA σ σ.curThread xT .restart) (utInvStA t retypeBase us slots r.2) ∧
                ∃ Ac', JStage3A st AR (utDevZA Z (cslotAddrA sl) dest off win) H OS U Ac' Pp Tb Lv ia ie N E Rq Bf
                  stack κ n (J5A st) (J7A st (J7R2A st ar nA)) res.2.1 res.2.2
                  (utInvStA t retypeBase us slots r.2) m) res ⦄ := by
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
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi true := R.cap
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s = ok true :=
    Je.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hcap]; rfl)
  have hsb : sb.val ≤ 39 := J.utBlk _ hsO p sb fi true hcap
  refine untyped_decode_refinesA ar Z.th s a σ Z.G hR hV hP hO hTr hC hsub hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs sl hAs hsO p sb fi true hcap hrv hsb R.utv.2.2 ex exs hex _ ?_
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
  have C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi true aligned nt us dest off win :=
    CrtP.of0 R hst hU
  obtain ⟨-, hal8, -, hA0, hAw, -, -, H', -, hHH', hHn, hEx⟩ :
      UtAr H p sb fi true aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := treeA_of_mem hTr hOS1
  have hS2 : StateRelA Z.th (L.mem s2) σ2 := J2.j.1.st
  have hC2 : CdtRelA st Z.th s2 σ2 Z.G := J2.j.1.cdt
  have hks : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have hrev : revA (L.mem s2) (cslotAddrA sl) = true := by
    have e24 := (hOS1 _ hsO).2.2.2
    have h0 := revA_of_revocableA hrv
    unfold revA at h0 ⊢
    rw [e24]; exact h0
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi true := by rw [hOS1.capA hsO]; exact hcap
  have hw0 := (J.devWin _ hsO).1 p sb fi hcap
  have hb0 : 0 < aligned.val := by
    have hp0 : 0 < p.val := by
      have e : layout.PPTR_BASE.val = 18446603336221196288 := by simp [layout.PPTR_BASE]
      omega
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
  have hno := (utRt_newPlaceGenA J.j.1.place (utDev_winClrA J.devUtOff hsO hcap (by omega) h2) J.sys.ent.ksw hw0
    (utWinZ_decA C.hn X.size.1 C.hz hpf hal2) (by omega) h2 C.hn X.size.1 hb0).2
  obtain ⟨H', hUe, hJ7⟩ := utRt_j7RetDevA hA J.sys D P RS.sym hcapF J.j7 J.ko hst a hU
  refine WP.spec_mono (WP.spec_and
    (utCreate_recDevA hA J2 C X hcap hsrc hUe hb0 hal8 hpf hal2 hno) hJ7) fun res g => ?_
  obtain ⟨⟨hok, ne, K⟩, Vn, lo, hi, rt, arm, ko', j7at⟩ := g
  refine ⟨_, _, _, _, _, rfl, hok, xT, hkT, aligned, nt, us, dest, off, win, hU, ne, fun r hr => ?_⟩
  exact K r hr H' Vn _ _ lo hi _ s rt arm ko' j7at

end site2

end

end Fl4ProofsA64.P3
