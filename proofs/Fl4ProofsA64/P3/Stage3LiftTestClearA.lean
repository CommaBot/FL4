/-
P3 (aarch64, A64-P3 Lift 1b): **`ARMPageTestAndClearAccessed` at record level** (every frame cap):
`JSyscallA.testClearA`. A rejected invocation keeps the state (`test_clear_accessed_jA`); an accepted one is the
access-flag clear of the leaf (`JSyscallA.clearAFA`) and then the one-word reply (`JStage3A.replyOneA`) on the still
running caller. The spec restarts the caller first; its reply and resume then give the same state.

Named premises: [P] `ArchKeepsA`, `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks` (through `decodeFinA`).
-/
import Fl4ProofsA64.P3.Stage3ClearAfA
import Fl4ProofsA64.P3.Stage3LiftGetAddrA
import Fl4ProofsA64.P3.Stage3LiftMachA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option hygiene false in
local macro "tcaErr" : tactic => `(tactic|
  (simp only [error.illegal, error.invalid_cap, bind_ok] at h
   cases congrArg Prod.fst (ok_inj_ff h)))

/-- **An accepted `decode_test_and_clear_accessed` run** is the walk to a leaf, its access-flag clear, and a one-word
reply `0` or `1`. -/
theorem tca_shapeA {ar : machine.Arch A} {s s' : S} {a a' : A} {fp rt asid va : U64} {sz : capability.FrameSize}
    {dev mp e call : Bool}
    (h : vspace.decode_test_and_clear_accessed st ar s a (frCapA fp sz rt dev mp e asid va) call =
      ok (.Ok (), s', a')) :
    e = false ∧ mp = true ∧ sz ≠ .Huge ∧ asid ≠ 0#u64 ∧ ar.hw_access_flag a = ok true ∧ a' = a ∧
      ∃ (root k : U64) (lu : vspace.PtSlot) (v : U64),
        vspace.frame_root st s asid = ok (.Ok (root, k)) ∧
        vspace.mapped_entry st s (frCapA fp sz rt dev mp e asid va) root = ok (some lu) ∧
        (v = 0#u64 ∨ v = 1#u64) ∧
        vspace.reply1 st (L.wr s lu.slot (L.mem s lu.slot &&& ~~~1024#u64)) (L.curW s) call v = ok s' := by
  unfold vspace.decode_test_and_clear_accessed at h
  cases e with
  | true => unfold frCapA at h; simp only [↓reduceIte] at h; tcaErr
  | false =>
  have hsz : sz ≠ .Huge := by
    rintro rfl; unfold frCapA at h; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h; tcaErr
  have h' : (if mp = true then
      if asid = 0#u64 then do let r ← error.illegal Unit; ok (r, s, a)
      else do
        let b1 ← ar.hw_access_flag a
        if b1 = true then do
          let r ← vspace.frame_root st s asid
          match r with
          | core.result.Result.Ok p =>
            let (r1, _) := p
            let o ← vspace.mapped_entry st s (frCapA fp sz rt dev mp false asid va) r1
            match o with
            | none => do let r2 ← error.invalid_cap Unit 0#u64; ok (r2, s, a)
            | some x => do
              let ct ← sched.cur_thread st s
              let i ← vspace.D_AF
              let i1 ← lift (~~~i)
              let (old, s1) ← st.fetch_and s x.slot i1
              let i2 ← lift (old &&& i)
              if i2 != 0#u64 then do
                let s2 ← vspace.reply1 st s1 ct call 1#u64
                ok (core.result.Result.Ok (), s2, a)
              else do
                let s2 ← vspace.reply1 st s1 ct call 0#u64
                ok (core.result.Result.Ok (), s2, a)
          | core.result.Result.Err _ => do let r1 ← error.invalid_cap Unit 0#u64; ok (r1, s, a)
        else do let r ← error.illegal Unit; ok (r, s, a)
      else do let r ← error.illegal Unit; ok (r, s, a)) = ok (.Ok (), s', a') := by
    cases sz with
    | Huge => exact absurd rfl hsz
    | Small => unfold frCapA at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h; exact h
    | Large => unfold frCapA at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h; exact h
  clear h
  rename' h' => h
  cases mp with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; tcaErr
  | true =>
  simp only [↓reduceIte] at h
  by_cases h0 : asid = 0#u64
  · rw [if_pos h0] at h; tcaErr
  rw [if_neg h0] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; tcaErr
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  rcases r with ⟨root, k⟩ | f
  swap
  · tcaErr
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rcases o with _ | lu
  · tcaErr
  dsimp only at h
  rw [cur_thread_ok, bind_ok, d_af_valA, bind_ok] at h
  simp only [lift, bind_ok, L.fetch_and_eq] at h
  change (if ((L.mem s lu.slot &&& 1024#u64) != 0#u64) = true then do
      let s2 ← vspace.reply1 st (L.wr s lu.slot (L.mem s lu.slot &&& ~~~1024#u64)) (L.curW s) call 1#u64
      ok (core.result.Result.Ok (), s2, a)
    else do
      let s2 ← vspace.reply1 st (L.wr s lu.slot (L.mem s lu.slot &&& ~~~1024#u64)) (L.curW s) call 0#u64
      ok (core.result.Result.Ok (), s2, a)) = ok (.Ok (), s', a') at h
  have fin : ∀ v : U64, (do
      let s2 ← vspace.reply1 st (L.wr s lu.slot (L.mem s lu.slot &&& ~~~1024#u64)) (L.curW s) call v
      ok (core.result.Result.Ok (), s2, a)) = ok ((.Ok () : core.result.Result Unit error.Exc), s', a') →
      a' = a ∧ vspace.reply1 st (L.wr s lu.slot (L.mem s lu.slot &&& ~~~1024#u64)) (L.curW s) call v = ok s' :=
    fun v hv => by
      obtain ⟨s2, e2, hv⟩ := bind_eq_ok hv
      have p := ok_inj_ff hv
      simp only [Prod.mk.injEq, true_and] at p
      exact ⟨p.2.symm, p.1 ▸ e2⟩
  have done : ∃ v : U64, (v = 0#u64 ∨ v = 1#u64) ∧ a' = a ∧
      vspace.reply1 st (L.wr s lu.slot (L.mem s lu.slot &&& ~~~1024#u64)) (L.curW s) call v = ok s' := by
    split at h
    · exact ⟨_, Or.inr rfl, fin _ h⟩
    · exact ⟨_, Or.inl rfl, fin _ h⟩
  obtain ⟨v, vv, ea, hv⟩ := done
  exact ⟨rfl, rfl, hsz, h0, hb1, ea, root, k, lu, v, hr, ho, vv, hv⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- The current thread's register and IPC words (`[256, 3328)`) are no VCPU `TCB` / `RUN_CALLER` word. -/
theorem JStage3A.regsOffVcA {J5 J7 : JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (vh : VcH H Z.V) :
    ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64 := by
  intro v hv K _ hK
  have hH := J.sys.ent.heap
  have ht : H (L.curW s) = some .tcb := J.sq.curT
  have htv : (wa (L.curW s) K).val = (L.curW s).val + K.val :=
    field_val (J.sq.tcbs _ J.sq.curT) (by omega)
  have ne : v ≠ L.curW s := fun e => by
    have := vh v hv
    rw [e, ht] at this
    cases this
  have hd := hH.disj v _ _ _ (vh v hv) ht ne
  simp only [HKind.bits, Nat.reducePow] at hd
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := congrArg UScalar.val e
    rw [htv] at this
    omega
  · have := congrArg UScalar.val e
    rw [htv, vcw_valA hH (vh v hv) (by simp)] at this
    have e24 : (24#u64 : U64).val = 24 := rfl
    omega

/-- **The leaf an accepted walk reaches**, in the relation's sets, with the spec decoder's result there. -/
theorem JEntA.tcaLeafA
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true false asid va)
    (hsz : sz ≠ .Huge) (h0 : asid ≠ 0#u64) (h16 : asid.val < 65536)
    (hhw : Fl4SpecA64.fl4A64Platform.hwAccessFlag = true)
    {root k : U64} {lu : vspace.PtSlot}
    (hfr : vspace.frame_root st s asid = ok (.Ok (root, k)))
    (hme : vspace.mapped_entry st s (frCapA fp sz rt dev true false asid va) root = ok (some lu))
    (call : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    (∃ P j, (P ∈ Z.S1 ∨ ∃ y ∈ Z.Y, P = wa y 4096#u64) ∧ j.val < 512 ∧ lu.slot = peAF P j) ∧
      (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageTestAndClearAccessed) args xSlot cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (asidOfA asid, va.bv))) exs).run σ =
        ({(.ok (.testAndClearAccessed (specPtr fp)), σ)}, False) := by
  have ha0 : asidOfA asid ≠ 0 := asidOf_ne0A h16 h0
  have hcond : ¬ (frameSizeOfA sz = .armHugePage ∨ asidOfA asid = 0 ∨
      Fl4SpecA64.fl4A64Platform.hwAccessFlag = false) := by
    rintro (h | h | h)
    · cases sz <;> first | exact absurd rfl hsz | cases h
    · exact ha0 h
    · rw [hhw] at h; cases h
  obtain ⟨r, hfind, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) E.j.1.vs h16)
  rcases r with w | lf
  swap
  · rw [frame_root_errA hfind] at hfr
    cases ok_inj_ff hfr
  obtain ⟨hv, hkind⟩ := rawKindE E.j.1.vs E.j.2.2.1.obj hrel
  have hv' : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some (specPtr (untagA w)) := hv
  rcases hkind with ⟨-, hk⟩ | ⟨ht1, -, -⟩ | ⟨ht2, hyY, hk⟩
  · have hS1 : ∀ r, Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some r → Fl4SpecA64.rootKindAt σ r = .stage1 :=
      fun r hr => by rw [hv'] at hr; cases hr; exact hk
    obtain ⟨htag, hwS1, hw0, hv1⟩ := raw_s1A E.j.1.vs E.j.2.2.1.obj hS1 hrel
    have er : root = w := by
      rw [frame_root_s1A hfind htag] at hfr
      have p := ok_inj_ff hfr
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at p
      exact p.1.symm
    rw [er] at hme
    have hreachW := vsReachA_of_vspaceForAsid E.j.1.vs E.j.2.2.1.obj hwS1 hv1
    obtain ⟨P, j, hPS1, hj, hsl⟩ := mapped_entry_s1_slotA E.j.1.vs hwS1 hw0 hreachW _ hme
    refine ⟨⟨P, j, Or.inl hPS1, hj, hsl⟩, ?_⟩
    have hmeo := post_of_okA (mapped_entry_s1A E.j.1.vs hwS1 hw0 hreachW (frCapA fp sz rt dev true false asid va)) hme
    obtain ⟨pte, hlf, hbase, -⟩ := hmeo
    have hspecF : (Fl4SpecA64.findVspaceForAsid (Z := Unit) (asidOfA asid)).run σ =
        ({(.ok (specPtr w), σ)}, False) := findVs_runA hv1 (hS1 _ hv1)
    have hkk : Fl4SpecA64.asidRootKind σ (asidOfA asid) = some .stage1 := by
      unfold Fl4SpecA64.asidRootKind; rw [hv']; simp [hk]
    rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inr hkk)]
    refine run_liftME_okA ?_
    unfold Fl4SpecA64.decodeTestAndClearAccessed
    dsimp only
    rw [if_neg hcond, run_bind_okD (run_handleE_okA hspecF),
      run_bind_okD (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl), lookupFrame_of_pteA, hlf]
    dsimp only [Option.map]
    rw [if_pos ⟨rfl, hbase⟩]; rfl
  · rw [frame_root_s2A hfind ht1] at hfr
    cases ok_inj_ff hfr
  · have er : root = untagA w := by
      rw [frame_root_hiA hfind ht2] at hfr
      have p := ok_inj_ff hfr
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at p
      exact p.1.symm
    rw [er] at hme
    have hk0 : Fl4SpecA64.asidRootKind σ (asidOfA asid) = some .high := by
      unfold Fl4SpecA64.asidRootKind; rw [hv']; simp [hk]
    have hva : VaOkE va := E.j.1.vaOkE (hab.isSlot E.j.1.place) hcap
    have hactY := activeHighRootA_of_vspaceForAsid E.j.1.vs E.j.2.2.1.obj hyY hv'
    obtain ⟨P, j, hPY, hj, hsl⟩ := mapped_entry_hi_slotE E.j.1.vs E.j.1.ext hyY hactY _ hva hme
    refine ⟨⟨P, j, hPY, hj, hsl⟩, ?_⟩
    have hmeo := post_of_okA (mapped_entry_hiE E.j.1.vs E.j.1.ext hyY hactY (frCapA fp sz rt dev true false asid va)
      hva) hme
    obtain ⟨pos, pte, hlf, -⟩ := hmeo
    have hspecF : (Fl4SpecA64.findExtRoot (Z := Unit) .high (asidOfA asid)).run σ =
        ({(.ok (specPtr (untagA w)), σ)}, False) := by
      rw [findExtRoot_runX]; simp [extRootResX, hv', hk0, hk]
    rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .high hk0 (by decide)]
    refine run_liftME_okA ?_
    unfold Fl4SpecA64.decodeExtTestAndClearAccessed
    dsimp only
    rw [if_neg hcond, run_bind_okD (run_handleE_okA hspecF),
      run_bind_okD (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl), hlf]
    rfl

set_option maxHeartbeats 2000000 in
/-- **`ARMPageTestAndClearAccessed` at record level** (module docstring). -/
theorem JSyscallA.testClearA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s) (K : ArchKeepsA ar AR)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hcov : SlotCov st OS s (cslotAddrA cte))
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (len buf : U64) (blk call don fpb : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (args : List U64) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTestAndClearAccessed len (cslotAddrA cte)
        (.Frame fp sz rt dev mp e asid va) blk call don fpb buf extra
      ⦃ r =>
        let D := (fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageTestAndClearAccessed)
          (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ
        (r.2 = (s, a) ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ ∃ ex, r.1 = .Err ex ∧ VsErrRelA ex e') ∨
          (D = ({(.ok (.testAndClearAccessed (specPtr fp)), σ)}, False) ∧
            ReplyOutA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa m σ call
              (.testAndClearAccessed (specPtr fp)) r) ⦄ := by
  have J3 := J.toJStage3A
  have hsl : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J3.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have Je := J3.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hprog : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTestAndClearAccessed len (cslotAddrA cte)
      (.Frame fp sz rt dev mp e asid va) blk call don fpb buf extra =
      vspace.decode_test_and_clear_accessed st ar s a (frCapA fp sz rt dev mp e asid va) call := by
    rw [decInv_frameA, decode_frame_testClearA]
  obtain ⟨res, eres, post⟩ := spec_ex_fd (test_clear_accessed_jA K Je RS (J3.regsOffVcA W.col.vh) J3.tabS1 J3.tabExt
    hTr cte hab fp rt asid va sz dev mp e hcap call args xSlot exs)
  rw [hprog, eres, WP.spec_ok]
  obtain ⟨r, s', a'⟩ := res
  cases r with
  | Err err =>
    obtain ⟨es, ea, e', hD, hrel⟩ := post
    exact Or.inl ⟨by rw [es, ea], e', hD, err, rfl, hrel⟩
  | Ok u =>
  clear post
  obtain ⟨rfl, rfl, hsz, h0, hb, ea, root, k, lu, v, hfr, hme, hv01, hrep⟩ := tca_shapeA eres
  have hhw : Fl4SpecA64.fl4A64Platform.hwAccessFlag = true := by
    rw [K.hwAccessFlag a] at hb; exact ok_inj_ff hb
  have h16 : asid.val < 65536 := by
    obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA J.j.1.st hab
    rw [show capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true false asid va from hcap] at hrel0
    obtain ⟨⟨-, -, ⟨h16a, -, -, -⟩, -⟩, -⟩ := hrel0
    exact lt_of_lt_of_eq h16a (by norm_num)
  obtain ⟨⟨P, j, hP, hj, hlu⟩, hD⟩ := Je.tcaLeafA cte hab fp rt asid va sz dev hcap hsz h0 h16 hhw hfr hme call
    (args.map UScalar.bv) xSlot exs
  refine Or.inr ⟨hD, rfl, ?_⟩
  obtain ⟨J1, hcur1, hsc1, hiq1⟩ := J.clearAFA RS hfr hme hP hj hlu
  rw [hlu] at hrep
  set s1 := L.wr s (peAF P j) (L.mem s (peAF P j) &&& ~~~1024#u64) with hs1
  -- the caller's TCB and the spec restart
  obtain ⟨Rq, Nt, extra', sp, Pl⟩ := RS.pl
  obtain ⟨x, hx, -, hset, -, -, -, -⟩ := JStage3A.of_restartCurA J3 Pl RS.sym RS.run
    J.toJStage3EntryA.curNotVmA RS.cur RS.vs RS.vc
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x) := ct ▸ hx
  have hrun : x.tcbState = .restart ∨ x.tcbState = .running := by
    have code : (L.mem s (stA (L.curW s))).val = tsCodeA x.tcbState := (J.ep.at_tcb htZ hk).st
    have hr := (runnable_iffA code).1 J.running
    have nvm := J.toJStage3EntryA.curNotVmA
    have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    cases e : x.tcbState with
    | running => exact Or.inr rfl
    | restart => exact Or.inl rfl
    | ext q =>
      cases q
      rw [e] at code
      exact absurd (UScalar.eq_of_val_eq (code.trans h8.symm)) nvm
    | _ => rw [e] at hr; cases hr
  have hrq : σ.curThread ∉ σ.releaseQueue := by
    rw [ct, J.j.1.rest.rel]; intro hm
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
    have e' : q = L.curW s := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact htZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  have R := J1.replyOneA (ar := ar) (nA := hPl.ipa) hx hrun (by rw [hcur1, hsc1]; exact RS.cur.2.1)
    (by rw [hcur1, hsc1]; exact RS.cur.2.2) (by rw [hcur1, hiq1]; exact RS.cur.1) hrq call v
    (fun s2 h2 σX => by
      rw [hcur1, hrep] at h2
      have e2 := ok_inj_ff h2
      have hd : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTestAndClearAccessed len (cslotAddrA cte)
          (.Frame fp sz rt dev true false asid va) blk call don fpb buf extra = ok (core.result.Result.Ok (), s2, a) := by
        rw [hprog, eres, ea, ← e2]
      obtain ⟨-, Ac', sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hsl hcov hcap hext hSC
        (lbl := fl4_abi.label.ARMPageTestAndClearAccessed) (by simp [DecArmS1aEnt, DecArmQH])
        (fun _ h => by cases h) (fun _ h => by cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  rw [hcur1, hrep] at R
  rw [WP.spec_ok] at R
  obtain ⟨σ3, hrunS, hshape, Q, Rl, J2⟩ := R
  refine ⟨x, stUpdA σ σ.curThread x .restart, σ3, v.bv, hx, hset, ?_, ?_, hshape, Q, Rl, ea ▸ J2⟩
  · refine mem_liftED ?_
    rcases hv01 with rfl | rfl <;> simp [Fl4SpecA64.performTestAndClearAccessed, Fl4Spec.NonDet.select]
  · -- the reply from the restarted caller reaches the same state
    have hscx : x.tcbSchedContext = some (scRenA m (L.mem s (scA (L.curW s)))) := by
      obtain ⟨y, hy, -, hsx⟩ := J.j.1.sch.tcb _ htZ
      rw [hk] at hy; cases hy
      rw [hsx]; unfold optScA; rw [if_neg RS.cur.2.1]
    have hwC : L.mem s (scA (L.curW s)) ∈ Z.C := J.j.1.rest.scMem _ htZ RS.cur.2.1
    obtain ⟨y, k', ey, hpos⟩ : ∃ y k', σ.kheap (scRenA m (L.mem s (scA (L.curW s)))) = some (.schedContext y k') ∧
        0 < y.scRefillMax := by
      obtain ⟨y, k', ey, eyr⟩ := J.j.1.rest.refillMax _ hwC
      refine ⟨y, k', ey, ?_⟩
      have hwH : L.mem s (scA (L.curW s)) ∈ H.scs := by rw [J.scs]; exact hwC
      have hrm : L.rmax s (L.mem s (scA (L.curW s))) ≠ 0#u64 := (J.sys.ent.bxi.2.2.2.2.act _ hwH).1 RS.cur.2.2
      rw [eyr]
      have e3 : L.rmax s (L.mem s (scA (L.curW s))) = L.mem s (wa (L.mem s (scA (L.curW s))) 72#u64) := by
        unfold LawfulStore.rmax; rw [maxA_eqA]
      rw [e3] at hrm
      exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
    have hne : scRenA m (L.mem s (scA (L.curW s))) ≠ σ.curThread := fun e => by
      rw [e, hx] at ey; cases ey
    have h0' := replyRun_oneA hx call v.bv fun uc' _ _ => by
      refine schedulable_ofA (x := { x with tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })
        (n := k') (by simp [setObjA]) rfl hscx (y := y) ?_ hpos hrq
      simpa [setObjA, Function.update_of_ne hne] using ey
    have hx1 : (stUpdA σ σ.curThread x .restart).kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by
      simp [stUpdA, setObjA]
    have h1' := replyRun_oneA hx1 call v.bv fun uc' _ _ => by
      refine schedulable_ofA (x := { { x with tcbState := .restart } with
          tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })
        (n := k') (by simp [setObjA]) rfl hscx (y := y) ?_ hpos (by simpa [stUpdA, setObjA] using hrq)
      simpa [stUpdA, setObjA, Function.update_of_ne hne] using ey
    rw [h0'] at hrunS
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at hrunS
    rw [h1']
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
    rw [hrunS]
    simp only [stUpdA, ctxUpdA, setObjA, Function.update_idem, replyCtxA]

end

end

end Fl4ProofsA64.P3
