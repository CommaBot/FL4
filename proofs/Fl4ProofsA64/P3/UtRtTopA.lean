/-
P3 (aarch64, A64-P3 Untyped W5): **the contract's top post for `untyped::decode` at the relation level**, RAM
untyped, no reset.

* **`utDecode_postA`**: when the untyped has a CDT child (so the decode does not reset), `untyped::decode` refines
  `fl4DecodeUntypedInvocationVirt`, and after it `JAtZAX` holds — at the grown typed heap, CDT ghost, sets and view
  — for every outcome of the spec's `invoke_untyped` body run from the restarted spec state. The new TCBs, SCs and
  VCPUs join `T`, `C`, `V`; new VSpace pages join `S1` / `X` / `Y` by type (`utRtZA`, `UtVsGrowA` inside
  `utRt_postA`).

Premises: the record `JStage3A` (concrete J5, J7); the decode-site facts (`DecPre`, `SysPlace`, `RsSiteA`) and `hnew`
of `utDecode_noResetA`; and of the creation:
* [P] `hAR` (FL4's `retype` keeps the arch relation), `hVP` (the platform's VCPU registers), `hKt` / `hK0` (the
  kernel TTBR1 entries, zero below 256), `A64FrameMasks`, virtualization, fan-out 256.
* [J] `hkw`: a new `HighVSpace` window is in the kernel window.

New theorems only.
-/
import Fl4ProofsA64.P3.UtRtDecSiteA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.UtRtZeroPostA
import Fl4ProofsA64.P3.UtRtTcbPostA
import Fl4ProofsA64.P3.UtRtVcpuPostA
import Fl4ProofsA64.P3.UtRtHighPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section site
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The contract's top post for `decode`, relation level** (module docstring). -/
theorem utDecode_postA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Rp Nt Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false))
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb s)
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
    (hAR : ∀ aligned nt us dest off win : U64, ∀ (s1 : S) (a1 : A), AR a1 Z.hw →
      untyped.retype st ar s1 a1 (cslotAddrA sl) false aligned nt us dest off win false ⦃ r => AR r.2.2 Z.hw ⦄)
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
    (hkw : ∀ aligned nt us dest off win : U64,
      UtArgs st s ex (cslotAddrA sl) p sb fi false false aligned nt us dest off win → nt.val = 14 →
      18446603336221196288 ≤ aligned.val) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl false base retypeBase t us slots false ∧ res.1 = .Ok () ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ aligned nt usF dest off win : U64,
              UtArgs st s ex (cslotAddrA sl) p sb fi false false aligned nt usF dest off win ∧
              ∀ r ∈ (utRtBodyA sl base retypeBase t us slots false (stUpdA σ σ.curThread xT .restart)).1,
                JAtZAX (L := L) AR
                  (utRtZA Z ⟨utGA (cslotAddrA sl) (djA dest off) Z.G.chains win.val,
                      utPA (cslotAddrA sl) (djA dest off) Z.G.par win.val⟩ nt usF aligned win.val
                    {t | nt.val = 1 ∧ t ∈ utBasesA aligned (zA nt.val usF) win.val}
                    (utCNewA nt aligned (zA nt.val usF) win.val)
                    {v | nt.val = 12 ∧ v ∈ utBasesA aligned (zA nt.val usF) win.val})
                  res.2.1 res.2.2 r.2
                  (utRtMA m {t | nt.val = 1 ∧ t ∈ utBasesA aligned (zA nt.val usF) win.val})) res ⦄ := by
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
  obtain ⟨xT, hkT, hst, -, J2, Y2, hOS1, -⟩ := J.of_restartCurA hPpl RS.sym RS.run RS.cur RS.vs RS.vc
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
  -- the new bases are free of the typed heap
  have hbj : ∀ j, j < win.val →
      (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := fun j hj => by
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
    have := (CrtA.of_args R hU).pf
    exact bjA_val (by omega)
  have hfree : ∀ j, j < win.val → Z.th (bjA aligned (zA nt.val us) j) = none :=
    utThFree_ofA hpos (utEnd_thDisjA (Z := Z) J2.objAlloc hsO hc2 hA0 hAw) hbj
  obtain ⟨hP', hno⟩ := hnew aligned nt us dest off win hU
  have hus : us.val < 64 := X.size.1
  have hc47 : nt.val = 4 → us.val ≤ 47 := fun h4 => by
    have h := X.size.2.1
    rw [h4] at h
    simp [zOfA] at h
    omega
  have hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us false)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val false) := fun j hj =>
    utNewCap_relA X.ty _ us false hus hc47 (fun h5 => by have := X.size.2.2.2.2; omega) (hno j hj)
  have horig : ∀ x, ¬ AbsSlotA Z.th x → AbsSlotA (utRtThA Z.th false nt us aligned win.val) x →
      σ2.isOriginalCap x = false := fun x hx _ => by
    show σ.isOriginalCap x = false
    cases h : σ.isOriginalCap x with
    | false => rfl
    | true => exact absurd (J.origLive x h) hx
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
  have hn : nt.val < 15 := CA.hn
  have W : UtWinA nt aligned (zA nt.val us) win.val := by
    refine ⟨C.hz, le_trans h2 CA.pf, hal2, fun h => ?_, fun h => ?_⟩
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
  have kb2 : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have hr4 : nt.val = 4 → us.val ≠ 0 := fun h4 h0 => X.size.2.2.1 ⟨h4, h0⟩
  have hsc : nt.val = 5 → 7 ≤ us.val := fun h5 => by have := X.size.2.2.2.2; omega
  have a2 : AR a Z.hw := J.j.1.ar
  -- the per-type words
  have tcbW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 1
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rwa [h, zA_1 us] at g
      have kv : (L.ksb s2).val + 788736 ≤ 2 ^ 64 := J2.sys.ent.ksw
      refine WP.spec_mono (utRetype_tcbWordsA (ar := ar) hA C hTr2 h al4 hb0 J2.j.1.rest.curDom.2
        J2.sys.ent.ksb8 (by omega) ?_ ?_ ?_ a) (fun _ g _ => g)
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
      exact WP.spec_mono (utRetype_highWordsA (ar := ar) hA C hTr2 h al4 (hkw _ _ _ _ _ _ hU h) hKt hK0 a)
        (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  -- the creation
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (utRetype_nfiA (ar := ar) hA C a)
    (utRetype_treeCrtA (ar := ar) hA C hTr2 a))
    (utEnd_noResetA (ar := ar) hA R J.sys.sysl.ly hst a hU hHH' hEx hHn))
    (WP.spec_and (WP.spec_and (WP.spec_and (untyped.retype.liveRWH (ar := ar) hA C hb0 a)
      (utRetype_frameA (ar := ar) hA C hTr2 a)) (hAR _ _ _ _ _ _ s2 a a2))
      (WP.spec_and tcbW (WP.spec_and vcW hiW)))) ?_
  rintro res ⟨⟨⟨⟨nfi, hnv, hnc⟩, hok, htree, hr1, hr2⟩, lo, hi, Ue⟩, ⟨⟨⟨Ec, Xd, WT, -⟩, wfr⟩, har⟩,
    TW, VW, HW⟩
  refine ⟨_, _, _, _, _, rfl, hok, xT, hkT, aligned, nt, us, dest, off, win, hU, fun r hr => ?_⟩
  have rel := utSite_relsA Ue X hcap hsrc hc2 hnv hnc (ksb := L.ksb s) hP' (kb2 ▸ J2.j.1.place) hsub
    (fun y hy hn => by rw [hOS1.capA hy]; exact hnul y hy hn) hS2 hC2 hr hfree hal8 hc47 hnewRel hrev htree hr1 hr2
    horig
  have P2 : PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s2) := by rw [kb2]; exact hP'
  have hdst : ∀ d ∈ windowSlotsA dest rd off.val win.val,
      ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length) := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact (utCtx_dstA X j hj).2
  have hlen := utWindow_lengthA dest rd off.val win.val
  have noC : nt.val ≠ 5 → utCNewA nt aligned (zA nt.val us) win.val = ∅ := fun h =>
    Set.eq_empty_of_forall_notMem fun _ g => h g.1
  have noS : ∀ k : Nat, nt.val ≠ k →
      {t : U64 | nt.val = k ∧ t ∈ utBasesA aligned (zA nt.val us) win.val} = ∅ := fun k h =>
    Set.eq_empty_of_forall_notMem fun _ g => h g.1
  have yesS : ∀ k : Nat, nt.val = k →
      {t : U64 | nt.val = k ∧ t ∈ utBasesA aligned (zA nt.val us) win.val} =
        utBasesA aligned (zA nt.val us) win.val := fun k h =>
    Set.ext fun _ => ⟨fun g => g.2, fun g => ⟨h, g⟩⟩
  by_cases n1 : nt.val = 1
  · rw [yesS 1 n1, noS 12 (by omega), noC (by omega)]
    exact utRt_tcbPostA J2 hsO hc2 W h1 h2 n1 hsub Ec wfr Xd (WT n1) (TW n1) X.ty hus hlen hsrc hdst hr rel.1 rel.2
      P2 har
  rw [noS 1 n1, utRtMA_empty]
  by_cases n12 : nt.val = 12
  · rw [yesS 12 n12, noC (by omega)]
    exact utRt_vcpuPostA J2 hsO hc2 W h1 h2 n12 hsub Ec wfr (VW n12) X.ty hus hlen hsrc hdst hr rel.1 rel.2 P2 har
  rw [noS 12 n12]
  by_cases n14 : nt.val = 14
  · rw [noC (by omega)]
    exact utRt_highPostA J2 hsO hc2 W h1 h2 n14 hsub Ec wfr (HW n14) X.ty hus hlen hsrc hdst hr rel.1 rel.2 P2 har
  exact utRt_zeroPostA J2 hsO hc2 W h1 h2 n1 n12 n14 hr4 hsc hsub Ec wfr X.ty hus hlen hsrc hdst hr rel.1 rel.2
    P2 har

end site

end

end Fl4ProofsA64.P3
