/-
P3 (aarch64, A64-P3 Untyped W5): **the post-creation relations inside `untyped::decode`, no-reset path** (lead
03:21Z).

* `utEnd_noResetA`: A64 P1's `UtEnd` with the creation's start named — the state after the caller's restart (P1's
  `untyped.retype.live0IBH` builds the same record behind a quantified start).
* `utRetype_treeCrtA`: the FL4 tree and revocable bits after the creation (`utRetype_treeXA`) from P1's `CrtP`.
* `utThFree_ofA`: no new base is in the typed heap (`ObjAllocA`, `thPos`).
* **`utDecode_noResetA`**: when the untyped has a CDT child (so the decode does not reset), `untyped::decode` refines
  `fl4DecodeUntypedInvocationVirt` and at its end `StateRelA` and `CdtRelA` hold, at the new typed heap and CDT
  ghost, for every outcome of the spec's `invoke_untyped` body run from the restarted spec state.

Premises from the unified record `JStage3A` with the concrete J5: the relations, `SlotsValidA`, `hsub` / `hnul` (J5), `thPos`,
`origLive` (hence `is_original_cap` is false at the new objects' slots), `utBlk` (`size_bits ≤ 39`). Case hypotheses:
the decode-site facts of A64 P1 (`DecPre`, `SysPlace`) and of the restart (`RsSiteA`, which includes
`SymL`); the invoked slot is a CNode slot; and, per the arguments the decode accepts, `hnew` (the new typed heap is
placed; a new untyped or frame range does not wrap under `specPtr`). [P]: `A64FrameMasks`, the virtualization
agreement, fan-out 256. No new named premise.
-/
import Fl4ProofsA64.P3.UtRtSiteA
import Fl4ProofsA64.P3.UtRetDecVcpuA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.InsDisA
import Fl4ProofsA64.P1.MdbUZR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **`UtEnd` at the named creation start** (module docstring). -/
theorem utEnd_noResetA (hA : P0.ArchTotal ar) {H H' : Heap} {Cs Rp Nt OS : Set U64} {s0 s2 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H Cs OS s0 slot p sb dev H H' OS s2 r.2.1 lo hi aligned nt us dest off win ⦄ := by
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  have hAr : UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  obtain ⟨hdev, -, -, hA0, hAw, -⟩ := id hAr
  have C : CrtP st H Cs H.frame OS s2 slot p sb fi dev aligned nt us dest off win := CrtP.of0 R e hU
  have hw1 : ∀ lo hi : Nat, WritesIn st s0 s2 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨
      (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b) := fun _ _ => w.mono fun b hb => Or.inl (Or.inr hb)
  have hRT := RTgt.of_inv hb.2.2.1.2.1
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have hKT : KTgt st H Cs s0 := KTgt.of_inv (XInv.dbg hB0.2.2.1) hB0.2.2.1.2.2.yt
  cases dev
  · have hKs := R.stz.2.2 slot R.src p sb fi R.cap
    have hb0 : 0 < aligned.val :=
      lt_of_lt_of_le (LY.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
    refine WP.spec_mono (untyped.retype.liveRWH hA C hb0 a) fun r ⟨E, X, _, _⟩ => ?_
    exact ⟨p.val + fi.val, p.val + 2 ^ sb.val, ⟨CrtA.of_args R hU, fun _ _ h => h,
      R.stz.1.2.2.1 slot R.src p sb fi R.cap,
      ⟨fun c hc => (hKs.1 c hc).imp (fun g => by omega) id, hKs.2.imp (fun g => by omega) id⟩, hRT, hKT,
      fun _ h => h, fun x hx _ => hx, R.src, hw1 (p.val + fi.val) (p.val + 2 ^ sb.val), fun y hy _ => k.capA hy,
      C.dO, E, X, fun _ => ⟨hA0, hAw⟩, hHH', hEx, UtArgs.dcv R.ty R.ext hU,
      fun j hj h4 => ⟨rfl, hHn rfl j hj _ (by rw [h4]; simp [newKind])⟩,
      OSOK.off_hole R.heap R.os (R.stz.1.2.2.1 slot R.src p sb fi R.cap), fun _ _ _ h => h, q.idleT, hHn,
      fun _ => ⟨hA0, hAw⟩, fun _ => C.fr, C.os, C.heap,
      fun x hx _ => hx⟩⟩
  · refine WP.spec_mono (untyped.retype.liveD C a) fun r ⟨E, X⟩ => ?_
    obtain ⟨a1, a2, a3⟩ := hdev rfl
    exact ⟨0, 0, ⟨CrtA.of_args R hU, fun _ _ h => h,
      fun _ _ _ => Or.inr (Nat.zero_le _), ⟨fun _ _ => Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩, hRT, hKT,
      fun _ h => h, fun x hx _ => hx, R.src, hw1 0 0, fun y hy _ => k.capA hy, C.dO, E, X,
      fun h => absurd h (by unfold WKA; omega), hHH', hEx, UtArgs.dcv R.ty R.ext hU,
      fun _ _ h4 => absurd (UtArgs.nt4 hU h4) (by simp), fun _ _ h => by omega, fun _ _ _ h => h, q.idleT,
      fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => C.fr, C.os, C.heap,
      fun x hx _ => hx⟩⟩

/-- **The tree and revocable bits after the creation, from `CrtP`** (module docstring). -/
theorem utRetype_treeCrtA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 dev aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win dev ⦃ r => r.1 = .Ok () ∧
      TreeA st OS1 (utGA slot (djA dest off) G win.val) (utPA slot (djA dest off) par win.val) r.2.1 ∧
      (∀ y ∈ OS1, (∀ j, j < win.val → y ≠ djA dest off j) → revA (L.mem r.2.1) y = revA (L.mem s1) y) ∧
      (∀ j, j < win.val → revA (L.mem r.2.1) (djA dest off j) = true) ⦄ := by
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  cases dev
  · refine WP.spec_mono (utRetype_treeXA C.os hT a1 C.src C.cap nt us dest off win aligned false C.hn C.hz hfi hA0 hAw
      (Zq := fun s' j => ZTc st H1 s1 aligned (zA nt.val us) win.val s' j)
      (fun s' a' j hj hq => create_object.hCOZ hA C.heap C.os hV1 C.src C.cap nt us win aligned false C.hn
        (fun h => by cases h) hal hA0 hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj hq)
      (fun _ _ _ h w => ZTc.capw C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc h w)
      (fun _ w => ZTc.start C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc hUZ1 C.hd w)
      C.dO C.dn C.dc hinj hcan C.hus) fun _ h => h
  · obtain ⟨n1, n12, n14⟩ := hdev rfl
    refine WP.spec_mono (utRetype_treeXA C.os hT a1 C.src C.cap nt us dest off win aligned true C.hn C.hz hfi hA0 hAw
      (Zq := fun _ _ => True)
      (fun s' a' j hj _ => by
        rw [create_object.pureA ar s' a' nt _ us true C.hn n1 n12 n14, WP.spec_ok]
        exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)
      (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) C.dO C.dn C.dc hinj hcan C.hus) fun _ h => h

end run

/-- **No new base is in the typed heap** (module docstring). -/
theorem utThFree_ofA {th : TypedHeapA} (hpos : ∀ p k, th p = some k → 0 < k.size) {aligned z : U64} {win : Nat}
    (hdisj : ∀ q k, th q = some k →
      q.val + k.size ≤ aligned.val ∨ aligned.val + win * 2 ^ z.val ≤ q.val)
    (hbj : ∀ j, j < win → (bjA aligned z j).val = aligned.val + j * 2 ^ z.val) :
    ∀ j, j < win → th (bjA aligned z j) = none := by
  intro j hj
  cases h : th (bjA aligned z j) with
  | none => rfl
  | some k =>
    have h1 : (j + 1) * 2 ^ z.val ≤ win * 2 ^ z.val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hz : 0 < 2 ^ z.val := Nat.two_pow_pos _
    have := hpos _ _ h
    rcases hdisj _ k h with g | g <;> rw [hbj j hj] at g <;> omega

section site
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The no-reset decode, with the relations after all cap writes** (module docstring). -/
theorem utDecode_noResetA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) J7 s a σ m)
    {p sb fi : U64} {dev : Bool} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Rp Nt Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi dev) ex)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi dev))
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
      UtArgs st s ex (cslotAddrA sl) p sb fi dev false aligned nt us dest off win →
      PlaceA (utRtThA Z.th dev nt us aligned win.val) (L.ksb s) ∧
        ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val)) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi dev) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi dev)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl false base retypeBase t us slots dev ∧ res.1 = .Ok () ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ aligned nt usF dest off win : U64,
              UtArgs st s ex (cslotAddrA sl) p sb fi dev false aligned nt usF dest off win ∧
              ∀ r ∈ (utRtBodyA sl base retypeBase t us slots dev (stUpdA σ σ.curThread xT .restart)).1,
                StateRelA (utRtThA Z.th dev nt usF aligned win.val) (L.mem res.2.1) r.2 ∧
                CdtRelA st (utRtThA Z.th dev nt usF aligned win.val) res.2.1 r.2
                  ⟨utGA (cslotAddrA sl) (djA dest off) Z.G.chains win.val,
                    utPA (cslotAddrA sl) (djA dest off) Z.G.par win.val⟩) res ⦄ := by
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
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi dev := R.cap
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s = ok true :=
    Je.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hcap]; rfl)
  have hsb : sb.val ≤ 39 := J.utBlk _ hsO p sb fi dev hcap
  refine untyped_decode_refinesA ar Z.th s a σ Z.G hR hV hP hO hTr hC hsub hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs sl hAs hsO p sb fi dev hcap hrv hsb R.utv.2.2 ex exs hex _ ?_
  intro nt us dest off win t rd reset fiv _ X hU
  have hres : reset = false := by
    rw [X.resetEq]
    exact decide_eq_false (fun h => h hchild)
  subst hres
  generalize (⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ : U64) = aligned at hU ⊢
  -- the caller's restart
  obtain ⟨Rp', Nt', extra', sp', hPpl⟩ := RS.pl
  obtain ⟨xT, hkT, hst, -, E1, -, hOS1, -, -⟩ := Je.restartA hPpl RS.sym RS.run RS.cur RS.vs RS.vc
  rw [hst, bind_ok]
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs2
  set σ2 := stUpdA σ σ.curThread xT .restart with hσ2
  have C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi dev aligned nt us dest off win :=
    CrtP.of0 R hst hU
  obtain ⟨-, hal8, -, hA0, hAw, -, -, H', -, hHH', hHn, hEx⟩ :
      UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := treeA_of_mem hTr hOS1
  have hS2 : StateRelA Z.th (L.mem s2) σ2 := E1.j.1.st
  have hC2 : CdtRelA st Z.th s2 σ2 Z.G := E1.j.1.cdt
  have hks : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have hrev : revA (L.mem s2) (cslotAddrA sl) = true := by
    have e24 := (hOS1 _ hsO).2.2.2
    have h0 := revA_of_revocableA hrv
    unfold revA at h0 ⊢
    rw [e24]; exact h0
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi dev := by rw [hOS1.capA hsO]; exact hcap
  -- the new bases are free of the typed heap
  have hbj : ∀ j, j < win.val →
      (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := fun j hj => by
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
    have := (CrtA.of_args R hU).pf
    exact bjA_val (by omega)
  have hfree : ∀ j, j < win.val → Z.th (bjA aligned (zA nt.val us) j) = none :=
    utThFree_ofA hpos (utEnd_thDisjA (Z := Z) E1.objAlloc hsO hc2 hA0 hAw) hbj
  obtain ⟨hP', hno⟩ := hnew aligned nt us dest off win hU
  have hus : us.val < 64 := X.size.1
  have hc47 : nt.val = 4 → us.val ≤ 47 := fun h4 => by
    have h := X.size.2.1
    rw [h4] at h
    simp [zOfA] at h
    omega
  have hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val dev) := fun j hj =>
    utNewCap_relA X.ty _ us dev hus hc47 (fun h5 => by have := X.size.2.2.2.2; omega) (hno j hj)
  have horig : ∀ x, ¬ AbsSlotA Z.th x → AbsSlotA (utRtThA Z.th dev nt us aligned win.val) x →
      σ2.isOriginalCap x = false := fun x hx _ => by
    show σ.isOriginalCap x = false
    cases h : σ.isOriginalCap x with
    | false => rfl
    | true => exact absurd (J.origLive x h) hx
  -- the creation
  refine WP.spec_mono (WP.spec_and (WP.spec_and (utRetype_nfiA (ar := ar) hA C a)
    (utRetype_treeCrtA (ar := ar) hA C hTr2 a))
    (utEnd_noResetA (ar := ar) hA R Je.sys.sysl.ly hst a hU hHH' hEx hHn)) ?_
  rintro res ⟨⟨⟨nfi, hnv, hnc⟩, hok, htree, hr1, hr2⟩, lo, hi, Ue⟩
  refine ⟨_, _, _, _, _, rfl, hok, xT, hkT, aligned, nt, us, dest, off, win, hU, fun r hr => ?_⟩
  exact utSite_relsA Ue X hcap hsrc hc2 hnv hnc (ksb := L.ksb s) hP' (hks ▸ E1.j.1.place) hsub
    (fun y hy hn => by rw [hOS1.capA hy]; exact hnul y hy hn) hS2 hC2 hr hfree hal8 hc47 hnewRel hrev htree hr1 hr2
    horig

end site

end

end Fl4ProofsA64.P3
