/-
P3 (aarch64, A64-P3 Untyped, full-record post): **the creation of a RAM retype without a reset, with the whole record
after it**, relation level, from the creation start (after the caller's restart write).

* **`utCreate_recA`**: from the record at the decode's state and at the creation start, A64 P1's `CrtP` there and the
  decode's context (`UtCtxA`), `retype` succeeds, the spec body has an outcome (`utRt_neA`), and for every outcome of the spec body and every A64 P1 creation end
  at the decode's parameters (`S1aRtIn` with `utRt_j7TopA`'s `ArmQIVAt`, `HeapKsOff` and `J7A` hook) the whole record
  `JStage3A` holds at the grown heap, slots and sets (`utRt_recNoResetA`).

Every creation fact `utRt_recNoResetA` takes is supplied here from the creation's own posts at the same parameters:
the core post (`utCreate_postA`), the write frame (`utRetype_frameA`), the new TCBs' window words (`liveRWH`), their
zero and register words (`utRetype_tcbCarryA`), the new VCPUs' and `HighVSpace`s' words (`utRetype_vcpuWordsA`,
`utRetype_highWordsA`), the new free index (`utRetype_nfiA`) and the MDB loop (`utRt_j5LoopA`); the destination slots,
the window and the size bounds from `CrtP` and `UtCtxA`.

Premises: those of `utCreate_postA` ([P] `hVP`, `hKt` / `hK0`; [J] `hkw`). No new named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtRecA
import Fl4ProofsA64.P3.UtRtCreateA
import Fl4ProofsA64.P3.UtRtExA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s2 : S} {a : A} {σ σ2 : State Unit} {m : McState}

/-- The destination slots of a decode's window: CNode slots of a nonzero radix, one per window index. -/
theorem utCtx_dstLenA {sd : S} {σ0 : State Unit} {sl : CslotPtr} {p sb fi : U64} {dev : Bool}
    {nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    (X : UtCtxA st Z.th sd σ0 sl p sb fi dev nt us dest off win t rd reset fiv) :
    (∀ d ∈ windowSlotsA dest rd off.val win.val,
      ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length) ∧ d.2.length ≠ 0) ∧
    (∀ j < win.val, ∃ d ∈ windowSlotsA dest rd off.val win.val, djA dest off j = cslotAddrA d) := by
  refine ⟨fun d hd => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨-, q, e, hq⟩ := utCtx_dstA X j hj
    refine ⟨q, e, hq, ?_⟩
    have hw : j < win.val := by rwa [utWindow_lengthA] at hj
    have hr : rd < 64 := X.cnode.2.1
    have ew := X.window.2.2
    have es : (windowSlotsA dest rd off.val win.val)[j]'hj = (specPtr dest, natToCref rd (off.val + j)) := by
      simp [windowSlotsA]
    rw [es]
    show (natToCref rd (off.val + j)).length ≠ 0
    rw [natToCref_length_utA rd _ (by omega)]
    exact X.cnode.2.2.1
  · have h : j < (windowSlotsA dest rd off.val win.val).length := by rwa [utWindow_lengthA]
    exact ⟨_, List.getElem_mem h, (utCtx_dstA X j h).1.symm⟩

set_option maxHeartbeats 4000000 in
/-- **The creation with the whole record after it** (module docstring). -/
theorem utCreate_recA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a
      σ2 m)
    {p sb fi : U64} {aligned nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    {sd s0 : S} {σ0 : State Unit} {sl : CslotPtr} {H0 H' : Heap} {OS0 : Set U64}
    (C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi false aligned nt us dest off win)
    (X : UtCtxA st Z.th sd σ0 sl p sb fi false nt us dest off win t rd reset fiv)
    (hcap : capA st sd (cslotAddrA sl) = .Untyped p sb fi false)
    (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (hUe : untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H0 Z.Cs OS0 s0 (cslotAddrA sl) p sb false H H' OS s2 r.2.1 lo hi aligned nt us dest off
        win ⦄)
    (hb0 : 0 < aligned.val) (hal8 : aligned.val % 8 = 0)
    (hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0)
    (hP' : PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s2))
    (hno : ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
    (hkw : nt.val = 14 → 18446603336221196288 ≤ aligned.val)
    -- the decode without a reset and the caller's restart write
    (noch : ¬ ∃ v, cdt.ensure_no_children st s (cslotAddrA sl) = ok (.Ok v))
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hrw : ∀ b, Aligned b → b ≠ stA (L.curW s) → L.mem s2 b = L.mem s b) :
    untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false ⦃ res =>
      res.1 = .Ok () ∧
      (∃ r, r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val)
        false σ2).1) ∧
      ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val) false σ2).1,
        ∀ (H'' : Heap) (Vn U0 Ac0 : Set U64) (lo hi : Nat) (extra : Aeneas.Std.Array obj.Slot 3#usize),
          S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie (cslotAddrA sl) p sb fi false extra H H'' OS s2 res.2.1 lo hi aligned
            nt us dest off win →
          ArmQIVAt st H Z.Cs OS ia ie s H'' (OS ∪ NewSl false nt us aligned win) Vn res.2.1 →
          HeapKsOff H'' (L.ksb s) →
          (∀ (Z'' : XSetsA) (σ'' : State Unit) (m'' : McState),
            UtJ7SplitA st Z Z'' (OS ∪ NewSl false nt us aligned win) s res.2.1 (cslotAddrA sl) p sb nt us aligned
              win.val →
              J7A st (J7R2A st ar nA) Z'' H'' (OS ∪ NewSl false nt us aligned win) res.2.1 σ'' m'') →
          UtInvVcA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2 ∧
          UtKeepA σ2 (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) ∧
          ∃ Ac', JStage3A st AR (utRecZA Z (cslotAddrA sl) nt us aligned dest off win) H''
            (OS ∪ NewSl false nt us aligned win) (utUserA H'' U) Ac' Pp (Tb ∪ UtSchedNewA nt us aligned win.val) Lv
            ia ie (N ∪ UtOfTyA 3 nt us aligned win.val) (Ep ∪ UtOfTyA 2 nt us aligned win.val)
            (Rp ∪ UtOfTyA 6 nt us aligned win.val) Bf
            (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then [] else stack c)
            (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then 0#u64 else κ c) n (J5A st)
            (J7A st (J7R2A st ar nA)) res.2.1 res.2.2
            (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) (utRtMA m (UtOfTyA 1 nt us aligned win.val)) ⦄ := by
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J2.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s2 y = .Null := J2.j5.2.2
  have hsO : cslotAddrA sl ∈ OS := C.src
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi false := C.cap
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := J2.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s2 = ok true :=
    J2.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hc2]; rfl)
  have hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s2 (cslotAddrA sl) = true :=
    okinj ((slot_rev_eqA s2 (cslotAddrA sl)).symm.trans hrv)
  obtain ⟨-, -, -, h1, h2, -⟩ := id C.ar
  have hus : us.val < 64 := X.size.1
  have hn : nt.val < 15 := C.hn
  have hc47 : nt.val = 4 → us.val ≤ 47 := fun h4 => by
    have h := X.size.2.1
    rw [h4] at h
    simp [zOfA] at h
    omega
  have hsc : nt.val = 5 → 7 ≤ us.val := fun h5 => by have := X.size.2.2.2.2; omega
  have us39 : nt.val = 0 → us.val ≤ 39 := fun h0 => by
    have g := X.zle
    have g2 := X.sizeBits
    rw [h0] at g
    simp [zOfA] at g
    omega
  have pos : 0 < win.val := X.window.1
  have W : UtWinZA nt aligned (zA nt.val us) win.val := by
    refine ⟨C.hz, hpf, hal2, fun h => ?_, fun h => ?_⟩
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
  obtain ⟨hdst, hdstA⟩ := utCtx_dstLenA X
  have hlen := utWindow_lengthA dest rd off.val win.val
  -- the new TCBs' zero and register words
  have tcbW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val res.2.1 ∧
        UtTcbRegW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 1
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rwa [h, zA_1 us] at g
      have kv : (L.ksb s2).val + 788736 ≤ 2 ^ 64 := J2.sys.ent.ksw
      refine WP.spec_mono (utRetype_tcbCarryA (ar := ar) hA C hTr2 h al4 hb0 J2.j.1.rest.curDom.2
        (by
          have h := (J2.sq.nodes _ J2.sq.cur).align
          simp only [LawfulStore.nodeBase] at h
          omega) (by omega) ?_ ?_ ?_ a) (fun _ g _ => g)
      · have g := (J2.sys.sysl.sys.stz.2.2 _ hsO p sb fi hc2).2
        rcases g with g | g <;> omega
      · rintro ⟨y, hy, g1, g2⟩
        exact J2.sys.sysl.ly.kslo 8#u64 (by simp) y hy ⟨g1, g2⟩
      · intro y hy
        have g := J2.ko.1 y .tcb hy (fun _ e => by cases e)
        rw [show HKind.tcb.bits = 12 from rfl] at g
        rcases g with g | g <;> omega
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  have vcW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 12
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        have ez : (zA nt.val us).val = 12 := by
          rw [zA_valA nt us hn hus, h]; rfl
        rwa [ez] at g
      exact WP.spec_mono (utRetype_vcpuWordsA (ar := ar) hA C hTr2 h al4 hVP a) (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  have hiW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 14 → UtHighZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 14
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rw [h, zA_14 us] at g
        change aligned.val % 8192 = 0 at g
        omega
      exact WP.spec_mono (utRetype_highWordsA (ar := ar) hA C hTr2 h al4 (hkw h) hKt hK0 a)
        (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  -- the creation
  refine WP.spec_mono (WP.spec_and
    (utCreate_postA hA J2 C X hcap hsrc hUe hb0 hal8 hpf hal2 hP' hno hVP hKt hK0 hkw)
    (WP.spec_and (utRetype_frameA (ar := ar) hA C hTr2 a)
      (WP.spec_and (untyped.retype.liveRWH (ar := ar) hA C hb0 a)
        (WP.spec_and tcbW (WP.spec_and vcW (WP.spec_and hiW (WP.spec_and (utRetype_nfiA (ar := ar) hA C a)
          (utRt_j5LoopA hA C hTr2 J2.j5.1.1 J2.j5.1.2.1 hrev a)))))))) ?_
  rintro res ⟨⟨hok, Kall⟩, w, ⟨-, -, WT, -⟩, TR, VW, HW, ⟨nfi, hnv, cap'⟩, ⟨L5, hrevL⟩⟩
  have ne := utRt_neA J2 hsO hc2 W h1 h2 X.ty hus hsrc hlen
    (fun d hd => let ⟨q, e, hq, _⟩ := hdst d hd; ⟨q, e, hq⟩) (specPtr p)
  refine ⟨hok, ne, fun r hr H'' Vn U0 Ac0 lo hi extra ER arm ko j7at => ?_⟩
  exact utRt_recNoResetA J ER noch arm ko j7at hvs hrw J2 hc2 W h1 h2 pos us39 hb0 hc47 C.dn w WT
    (fun h => (TR h).1) (fun h => (TR h).2) VW HW hnv cap' L5 hrevL X.ty hus hsc rfl hsrc hlen hdst hdstA hr
    (Kall r hr) J2.utWin J2.j.1.irq.nodeHi J2.coresAll

end

end

end Fl4ProofsA64.P3
