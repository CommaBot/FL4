/-
P3 (aarch64): Stage-2 root cache invocations and the HighVSpace cap-kind dispatcher.
Uses the existing ArchKeepsA [P] and S2IpaE [P] for the Stage-2 walk and cache operation.
-/
import Fl4ProofsA64.P3.FrFlushA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {s : S} {a : A}
variable {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A HighVSpace cap is accepted as an extra cap but has no direct invocations. -/
theorem decInv_highVspace_jA (ar : machine.Arch A) (cte : Fl4SpecA64.CslotPtr)
    (ptr asid : U64) (mp : Bool) (lbl length buf : U64) (block call cd fp calling : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List U64) (xSlot : Fl4SpecA64.CapRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.HighVSpace ptr mp asid) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
        (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
        (.ext (.highVSpaceCap (specPtr ptr) (if mp then some (asidOfA asid) else none))) exs).run σ) s a res ⦄ := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok, vspace.decode, error.illegal, WP.spec_ok]
  exact ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

private def s2FlushRunA (ar : machine.Arch A) (s : S) (a : A) (lbl op length : U64)
    (cap : capability.Cap) (buf : U64) : Result (core.result.Result Unit error.Exc × S × A) := do
  let ct ← sched.cur_thread st s
  if length < 2#u64
  then let r ← error.truncated Unit
       ok (r, s, a)
  else
    let start ← msg.syscall_arg st s ct buf 0#u64
    let «end» ← msg.syscall_arg st s ct buf 1#u64
    if «end» <= start
    then let r ← error.invalid_arg Unit 1#u64
         ok (r, s, a)
    else
      let ipa_bits ← ar.s2_ipa_bits a
      let i ← «end» - 1#u64
      let i1 ← ept.ipa_limit ipa_bits
      if i > i1
      then let r ← error.illegal Unit
           ok (r, s, a)
      else
        let r ← ept.root st s cap 0#u64
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, asid) := val
          let lu ← ept.lookup_slot st s r1 start ipa_bits
          let e ← st.read s lu.slot
          let b ← ept.is_leaf e lu.shift
          if b
          then
            let i2 ← lift (lu.shift &&& 63#u64)
            let i3 ← 1#u64 <<< i2
            let m ← lift (core.num.U64.wrapping_sub i3 1#u64)
            let i4 ← lift (~~~ m)
            let i5 ← lift (start &&& i4)
            let i6 ← lift (~~~ m)
            let i7 ← lift (i &&& i6)
            if i5 != i7
            then
              let i8 ← lift (~~~ m)
              let i9 ← lift (start &&& i8)
              let i10 ← lift (core.num.U64.wrapping_add i9 m)
              let r2 ← error.range Unit start i10
              ok (r2, s, a)
            else
              let perform := do
                let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
                let pa ← ept.leaf_base e lu.shift
                let off ← lift (start &&& m)
                let pstart ← lift (core.num.U64.wrapping_add pa off)
                let d ← «end» - start
                let a1 ← ar.cache_op a op 0#u64 asid start d pstart
                ok (core.result.Result.Ok (), s1, a1)
              if lbl = fl4_abi.label.ARMVSpaceInvalidate_Data then
                let rights ← ept.s2_rights_of e
                if rights != capability.VM_READ_WRITE then
                  let r ← error.illegal Unit
                  ok (r, s, a)
                else perform
              else perform
          else
            let s1 ←
              sched.set_thread_state st s ct sched.TS_RESTART
            ok (core.result.Result.Ok (), s1, a)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame error.Exc) residual
          ok (r1, s, a)

set_option maxHeartbeats 4000000 in
private theorem ept_decode_eqA (ar : machine.Arch A) (lbl length : U64) (cap : capability.Cap)
    (slot : obj.Slot) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    ept.decode st ar s a lbl length cap slot buf ex =
      if lbl = fl4_abi.label.ARMVSpaceClean_Data then s2FlushRunA (st := st) ar s a lbl vspace.CACHE_CLEAN length cap buf
      else if lbl = fl4_abi.label.ARMVSpaceInvalidate_Data then s2FlushRunA (st := st) ar s a lbl vspace.CACHE_INVALIDATE length cap buf
      else if lbl = fl4_abi.label.ARMVSpaceCleanInvalidate_Data then s2FlushRunA (st := st) ar s a lbl vspace.CACHE_CLEAN_INVALIDATE length cap buf
      else if lbl = fl4_abi.label.ARMVSpaceUnify_Instruction then s2FlushRunA (st := st) ar s a lbl vspace.CACHE_UNIFY length cap buf
      else ok (.Err (.Sys .IllegalOperation), s, a) := by
  unfold ept.decode
  by_cases hc : lbl = fl4_abi.label.ARMVSpaceClean_Data
  · rw [if_pos hc, if_pos hc]
    rfl
  rw [if_neg hc, if_neg hc]
  by_cases hi : lbl = fl4_abi.label.ARMVSpaceInvalidate_Data
  · rw [if_pos hi, if_pos hi]
    rfl
  rw [if_neg hi, if_neg hi]
  by_cases hci : lbl = fl4_abi.label.ARMVSpaceCleanInvalidate_Data
  · rw [if_pos hci, if_pos hci]
    rfl
  rw [if_neg hci, if_neg hci]
  by_cases hu : lbl = fl4_abi.label.ARMVSpaceUnify_Instruction
  · rw [if_pos hu, if_pos hu]
    rfl
  rw [if_neg hu, if_neg hu]
  exact bind_ok _ _

section spec
open Fl4Spec Fl4SpecA64

private def s2FlushTailA (lab start last : Data) (p : ObjRef) (asid : Asid)
    (pos : ExtPos) (pte : PTE) : SEMonad Unit ExtVSpaceInvocation :=
  if pte.isPagePTE then do
    let mask := extOffsetMask pos.shift
    NonDetE.whenE (start &&& ~~~mask ≠ last &&& ~~~mask) <|
      NonDetE.throwError (.rangeError start ((start &&& ~~~mask) + mask))
    NonDetE.whenE (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite) <|
      NonDetE.throwError .illegalOperation
    NonDetE.returnOk (.flush (.vspaceFlush (labelToFlushType lab) start last
      ((pteBaseAddr pte &&& ~~~mask) + (start &&& mask)) p asid))
  else NonDetE.returnOk (.flush .vspaceNothing)

private theorem s2Flush_truncA (lab : Data) (args : List Data) (cap : Cap)
    (hl : isVSpaceFlushLabel (invocationType lab) = true) (h : args.length < 2) :
    (decodeS2Flush (Z := Unit) lab args cap).run σ = ({(.error .truncatedMessage, σ)}, False) := by
  simp only [decodeS2Flush, NonDetE.unlessE, hl, if_pos (by trivial : (true : Bool) = true), not_true_eq_false, ↓reduceIte,
    NonDetE.whenE, if_pos h, ndE_pure_bindA, NonDetE.throwError, ndE_throw_bindA]
  rfl

private theorem s2Flush_leA (lab start finish : Data) (args : List Data) (cap : Cap)
    (hl : isVSpaceFlushLabel (invocationType lab) = true) (h : finish ≤ start) :
    (decodeS2Flush (Z := Unit) lab (start :: finish :: args) cap).run σ =
      ({(.error (.invalidArgument 1), σ)}, False) := by
  have hlen : ¬ (start :: finish :: args).length < 2 := by simp
  simp only [decodeS2Flush, NonDetE.unlessE, hl, if_pos (by trivial : (true : Bool) = true), not_true_eq_false, ↓reduceIte,
    NonDetE.whenE, if_neg hlen, List.getElem?_cons_zero, List.getElem?_cons_succ, the, gt_iff_lt, h, ↓reduceIte,
    ndE_pure_bindA, NonDetE.throwError, ndE_throw_bindA]
  rfl

private theorem s2Flush_limitA (lab start finish : Data) (args : List Data) (cap : Cap)
    (hl : isVSpaceFlushLabel (invocationType lab) = true) (hle : ¬ finish ≤ start) (h : s2IpaLimit < finish - 1) :
    (decodeS2Flush (Z := Unit) lab (start :: finish :: args) cap).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  have hlen : ¬ (start :: finish :: args).length < 2 := by simp
  simp only [decodeS2Flush, NonDetE.unlessE, hl, if_pos (by trivial : (true : Bool) = true), not_true_eq_false, ↓reduceIte,
    NonDetE.whenE, if_neg hlen, List.getElem?_cons_zero, List.getElem?_cons_succ, the, gt_iff_lt, hle, h, ↓reduceIte,
    ndE_pure_bindA, NonDetE.throwError, ndE_throw_bindA]
  rfl

private theorem s2Flush_prefixA (lab start finish : Data) (args : List Data) (cap : Cap)
    (hl : isVSpaceFlushLabel (invocationType lab) = true) (hle : ¬ finish ≤ start)
    (h : ¬ s2IpaLimit < finish - 1) (r : Except SyscallError (ObjRef × Asid))
    (hc : (checkExtRoot (Z := Unit) .stage2 cap 0).run σ = ({(r, σ)}, False)) :
    (decodeS2Flush (Z := Unit) lab (start :: finish :: args) cap).run σ =
      (match r with
       | .error e => ({(.error e, σ)}, False)
       | .ok (p, asid) =>
         let pos := extLookupSlot σ s2Geom p start
         (s2FlushTailA lab start (finish - 1) p asid pos (pos.slot.read σ)).run σ) := by
  have hlen : ¬ (start :: finish :: args).length < 2 := by simp
  simp only [decodeS2Flush, NonDetE.unlessE, hl, if_pos (by trivial : (true : Bool) = true), not_true_eq_false, ↓reduceIte,
    NonDetE.whenE, if_neg hlen, List.getElem?_cons_zero, List.getElem?_cons_succ, the, gt_iff_lt, hle, h, ↓reduceIte,
    ndE_pure_bindA]
  cases r with
  | error e => exact run_bind_errorA hc _
  | ok val =>
    obtain ⟨p, asid⟩ := val
    rw [run_bind_okA hc]
    dsimp only
    rw [run_bind_okA (liftE_runA (m := NonDet.gets _) rfl)]
    rw [run_bind_okA (liftE_runA (m := NonDet.gets _) rfl)]
    rfl

private theorem s2Root_errA {ptr : ObjRef} {asid : Asid}
    (h : extRootResX σ .stage2 asid = .error .invalidRoot) :
    (checkExtRoot (Z := Unit) .stage2 (.archObjectCap (.ext (.stage2VSpaceCap ptr (some asid)))) 0).run σ =
      ({(.error (.failedLookup false .invalidRoot), σ)}, False) := by
  unfold checkExtRoot
  dsimp only [ExtArchCap.mapData, ExtArchCap.rootKind, if_pos (rfl : ExtRootKind.stage2 = ExtRootKind.stage2)]
  exact run_bind_errorA (lefo_errA (by rw [findExtRoot_runX, h])) _

private theorem s2Root_foundA {ptr p : ObjRef} {asid : Asid}
    (h : extRootResX σ .stage2 asid = .ok p) :
    (checkExtRoot (Z := Unit) .stage2 (.archObjectCap (.ext (.stage2VSpaceCap ptr (some asid)))) 0).run σ =
      if p = ptr then ({(.ok (ptr, asid), σ)}, False) else ({(.error (.invalidCapability 0), σ)}, False) := by
  unfold checkExtRoot
  simp only [ExtArchCap.mapData, ExtArchCap.rootKind, ExtArchCap.objRef, if_true, ↓reduceIte]
  rw [run_bind_okA (lefo_okA (by rw [findExtRoot_runX, h]))]
  by_cases he : p = ptr
  · subst p
    simp only [if_pos rfl, NonDetE.whenE, ne_self_iff_false, ↓reduceIte, ndE_pure_bindA]
    rfl
  · rw [if_neg he]
    simp only [NonDetE.whenE, ne_eq, he, not_false_eq_true, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
    rfl

private theorem s2LimitEqA {n : U64} (h : n.val = fl4A64Platform.s2IpaBits) :
    ept.ipa_limit n = ok (⟨s2IpaLimit⟩ : U64) := by
  unfold ept.ipa_limit ept.geom s2IpaLimit s2IpaBitsOf
  by_cases h42 : n.val ≤ 42
  · have hc : n ≤ 42#u64 := h42
    rw [if_pos hc, bind_ok, ← h, if_pos h42]
    rw [CapRt.shl_u64_eq 1#u64 40#u64 (by decide), bind_ok]
    rfl
  · have hc : ¬ n ≤ 42#u64 := h42
    by_cases h44 : n.val = 44
    · have hn : n = 44#u64 := UScalar.eq_of_val_eq h44
      rw [if_neg hc, if_pos hn, bind_ok, ← h, if_neg h42, if_pos h44]
      rw [CapRt.shl_u64_eq 1#u64 44#u64 (by decide), bind_ok]
      rfl
    · have hn : n ≠ 44#u64 := fun e => h44 (congrArg UScalar.val e)
      rw [if_neg hc, if_neg hn, bind_ok, ← h, if_neg h42, if_neg h44]
      rw [CapRt.shl_u64_eq 1#u64 48#u64 (by decide), bind_ok]
      rfl

private theorem s2LeafA {G : U64 → Nat → Prop} {sh : Nat} {w : U64} {pte : PTE}
    (hd : DescRelE G sh w pte) : isPgE w sh = true ↔ pte.isPagePTE = true := by
  unfold isPgE
  rw [isPageA_iff]
  cases pte with
  | invalidPTE => simp [PTE.isPagePTE, show dBitA w 0 = false from hd]
  | pageTablePTE _ =>
    obtain ⟨hs, h0, h1, _⟩ := hd
    have hn : sh ≠ 12 := by omega
    simp [hn, h0, h1, PTE.isPagePTE]
  | pagePTE _ _ _ _ =>
    obtain ⟨h0, h1, _⟩ := hd
    by_cases hs : sh = 12
    · simp [hs, h0, h1.2 hs, PTE.isPagePTE]
    · have hn : dBitA w 1 = false := by cases e : dBitA w 1; rfl; exact (hs (h1.1 e)).elim
      simp [hs, h0, hn, PTE.isPagePTE]

end spec

section top
open Fl4Spec Fl4SpecA64

variable {H : Heap} {U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
private theorem s2_flushJA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hIpa : S2IpaE ar a) (ptr asid va : U64) (mp : Bool) (h16 : asid.val < 65536)
    (lbl op length buf : U64) (hl : 42 ≤ lbl.val ∧ lbl.val ≤ 45)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) :
    s2FlushRunA (st := st) ar s a lbl op length (.Ept ptr 0#u64 mp asid va) buf
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ
        ((NonDetE.liftME Fl4ArchInvocation.extVSpace (decodeS2Flush (Z := Unit)
          (specLabelWord (labNA lbl.val)) (args.map UScalar.bv)
          (.archObjectCap (.ext (.stage2VSpaceCap (specPtr ptr) (asidDataA mp asid)))))).run σ) s a res ⦄ := by
  let lab := specLabelWord (labNA lbl.val)
  have hLab : isVSpaceFlushLabel (invocationType lab) = true := vsFlush_inNA hl
  unfold s2FlushRunA
  rw [cur_thread_ok, bind_ok]
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2]
    simp only [error.truncated, bind_ok]
    have h : (args.map UScalar.bv).length < 2 := by simp only [List.length_map, ← hlen]; exact hlen2
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage,
      run_liftME_errA (s2Flush_truncA lab _ _ hLab h), Or.inl trivial⟩
  rw [if_neg hlen2]
  have hl2 : 2 ≤ args.length := by rw [← hlen]; exact Nat.le_of_not_gt hlen2
  obtain ⟨start, finish, rest, rfl⟩ : ∃ x y r, args = x :: y :: r := by
    match args, hl2 with
    | x :: y :: r, _ => exact ⟨x, y, r, rfl⟩
  simp only [List.map_cons]
  rw [hargs 0#u64 start (by simp), bind_ok, hargs 1#u64 finish (by simp), bind_ok]
  have hle : finish ≤ start ↔ finish.bv ≤ start.bv := by rw [BitVec.le_def]; rfl
  by_cases hlt : finish ≤ start
  · rw [if_pos hlt]
    simp only [error.invalid_arg, bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 1,
      run_liftME_errA (s2Flush_leA lab _ _ _ _ hLab (hle.1 hlt)), Or.inl rfl⟩
  rw [if_neg hlt]
  obtain ⟨n, hn, hnv⟩ := hIpa
  have hpos : 1 ≤ finish.val := by have h : ¬ finish.val ≤ start.val := hlt; omega
  obtain ⟨last, hlast, hlastVal⟩ := spec_ex_fd (U64.sub_spec (x := finish) (y := 1#u64) (by scalar_tac))
  have hlastBv : finish.bv - 1 = last.bv := by
    apply BitVec.eq_of_toNat_eq
    have he : last.bv.toNat = finish.bv.toNat - 1 := by scalar_tac
    rw [he]
    have h : 1 ≤ finish.bv.toNat := hpos
    bv_omega
  rw [hn, bind_ok, hlast, bind_ok, s2LimitEqA hnv, bind_ok]
  have hlim : ((⟨s2IpaLimit⟩ : U64) < last) ↔ s2IpaLimit < finish.bv - 1 := by
    rw [hlastBv, BitVec.lt_def]; rfl
  by_cases hb : (⟨s2IpaLimit⟩ : U64) < last
  · rw [if_pos hb]
    simp only [error.illegal, bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation,
      run_liftME_errA (s2Flush_limitA lab _ _ _ _ hLab (hle.not.1 hlt) (hlim.1 hb)), Or.inl trivial⟩
  rw [if_neg hb]
  have hD := s2Flush_prefixA (σ := σ) lab start.bv finish.bv (rest.map UScalar.bv)
    (.archObjectCap (.ext (.stage2VSpaceCap (specPtr ptr) (asidDataA mp asid)))) hLab (hle.not.1 hlt) (hlim.not.1 hb)
  cases mp
  · have hc : ept.root st s (.Ept ptr 0#u64 false asid va) 0#u64 = ok (.Err (.Sys (.InvalidCapability 0#u64))) := by rfl
    simp only [hc, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 0, run_liftME_errA (hD (.error _) rfl),
      Or.inr ⟨0#u64, rfl, rfl⟩⟩
  have hept : ept.root st s (.Ept ptr 0#u64 true asid va) 0#u64 = (do
      let r ← ept.find st s asid
      match r with
      | .Ok w => if w != ptr then error.invalid_cap (U64 × U64) 0#u64 else ok (.Ok (w, asid))
      | .Err e => ok (.Err (.Sys (.FailedLookup false e)))) := by
    change (ept.find st s asid >>= _) = (ept.find st s asid >>= _)
    congr 1
    funext r
    cases r <;> simp only [core.result.Result.map_err, bind_ok, bind_tc_ok,
      ept.root.closure.Insts.CoreOpsFunctionFnOnceTupleLookupFaultExc,
      ept.root.closure.Insts.CoreOpsFunctionFnOnceTupleLookupFaultExc.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  rw [hept]
  obtain ⟨r, hr, ⟨hok, herr⟩, herr2⟩ := spec_ex_fd (WP.spec_and
    (ept_findE (st := st) E.j.1.vs E.j.2.2.1.obj h16) (ept_find_errE (st := st) (s := s) h16))
  rw [hr, bind_ok]
  rcases r with p | e
  swap
  · obtain rfl := herr2 e rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .failedLookup false .invalidRoot,
      run_liftME_errA (hD (.error _) (s2Root_errA (herr _ rfl))), Or.inl ⟨rfl, trivial⟩⟩
  obtain ⟨hpX, hfound⟩ := hok p rfl
  by_cases hptr : p = ptr
  swap
  · simp only [bne_iff_ne.2 hptr, ↓reduceIte, error.invalid_cap, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 0,
      run_liftME_errA (hD (.error _) ((s2Root_foundA hfound).trans (if_neg (fun h => hptr (specPtr_inj h))))),
      Or.inr ⟨0#u64, rfl, rfl⟩⟩
  subst ptr
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hTail := hD (.ok (specPtr p, asidOfA asid)) ((s2Root_foundA hfound).trans (if_pos rfl))
  dsimp only at hTail
  rw [hlastBv] at hTail
  let pos := extLookupSlot σ s2Geom (specPtr p) start.bv
  let pte := pos.slot.read σ
  let EX := E.j.1.ext
  obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, htop⟩ := s2StartE hnv
  obtain ⟨hj, hsl⟩ := htop start p
  have hactP := activeS2RootA_of_vspaceForAsid E.j.1.vs hpX (extRootResX_okE hfound).1
  obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) EX.goodE (topOkS2E EX)
    start pos False 0#u64 (fun h => h.elim) g.top_shift (peAF p (idxME start g.top_shift kk))
    (core.num.U64.wrapping_sub g.levels 1#u64)
    (Or.inl ⟨extTopPos s2Geom (specPtr p) start.bv, by rw [hrem]; rfl, hts.symm,
      Or.inr ⟨p, _, hpX, hactP, hj, rfl, hsl, rfl⟩⟩))
  have hlk : ept.lookup_slot st s p start n = ok { slot := lsl, shift := lsh } := by
    unfold ept.lookup_slot
    rw [hg, bind_ok, ept_entry_addrE _ _ _ _ h64 hmk, bind_ok]
    simp only [lift, bind_ok]
    rw [ept_lookup_loopE, hlu, bind_ok]
    all_goals rfl
  simp only [Aeneas.Std.uncurry, hlk, bind_ok, L.read_eq, ept_is_leafE, is_pageE]
  obtain ⟨hs, hsr⟩ := hpost
  dsimp only at hs hsr
  obtain ⟨h12, h39, hd⟩ := descAtE EX.goodE (topOkS2E EX) hsr
  rw [hs] at h12 h39 hd
  have hpg : isPgE (L.mem s lsl) lsh.val = true ↔ pte.isPagePTE = true := s2LeafA hd
  obtain ⟨x, hkx, hst, hset, J1, T1, C1⟩ := restart_onlyJA E RS hTr
  have hCarry : ∀ σ', MsA (stUpdA σ σ.curThread x .restart) σ' → CarryA Z (L.mem s) σ →
      CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ' :=
    fun σ' hms C => (C1 C).of_tyA (TyKeepA.of_kheap (by obtain ⟨ms, rfl⟩ := hms; rfl))
  by_cases hleaf : isPgE (L.mem s lsl) lsh.val = true
  swap
  · rw [if_neg hleaf, hst, bind_ok]
    have hT : (s2FlushTailA lab start.bv last.bv (specPtr p) (asidOfA asid) pos pte).run σ =
        ({(.ok (.flush .vspaceNothing), σ)}, False) := by
      unfold s2FlushTailA
      rw [if_neg (hpg.not.1 hleaf)]
      rfl
    obtain ⟨σ', hp', hms⟩ := perfExtFl_memA .vspaceNothing (stUpdA σ σ.curThread x .restart)
    exact (WP.spec_ok _).2 ⟨_, okD_memA (run_liftME_okA (hTail.trans hT)), _, hset, σ', [],
      mem_archExtA hp', Z, rfl, rfl, J1.of_msA hms, T1, hCarry σ' hms⟩
  rw [if_pos hleaf]
  have hs64 : lsh.val < 64 := by omega
  have h63 : (lsh &&& 63#u64) = lsh := UScalar.eq_of_val_eq (by
    rw [and_maskA lsh 6 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
  simp only [lift, bind_ok]
  rw [h63, CapRt.shl_u64_eq 1#u64 lsh hs64, bind_ok]
  simp only [lift, bind_ok, ws1A lsh hs64]
  let mask : U64 := ⟨BitVec.ofNat 64 (2 ^ lsh.val - 1)⟩
  have hm : extOffsetMask pos.shift = mask.bv := by
    rw [hs]
    change (BitVec.ofNat 64 (1 <<< lsh.val) - 1) = BitVec.ofNat 64 (2 ^ lsh.val - 1)
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ lsh.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs64
    have hpos : 1 ≤ 2 ^ lsh.val := Nat.one_le_two_pow
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_one]
    rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega : 2 ^ lsh.val - 1 < 2 ^ 64)]
    change (2 ^ 64 - 1 + 2 ^ lsh.val) % 2 ^ 64 = 2 ^ lsh.val - 1
    rw [show 2 ^ 64 - 1 + 2 ^ lsh.val = (2 ^ lsh.val - 1) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hc := hTail
  change _ = (s2FlushTailA lab start.bv last.bv (specPtr p) (asidOfA asid) pos pte).run σ at hc
  unfold s2FlushTailA at hc
  rw [if_pos (hpg.1 hleaf)] at hc
  rw [hm] at hc
  simp only [NonDetE.whenE] at hc
  have ho : ((start &&& ~~~mask) = (last &&& ~~~mask)) ↔
      (show BitVec 64 from start.bv) &&& ~~~mask.bv = (show BitVec 64 from last.bv) &&& ~~~mask.bv := UScalar.eq_equiv_bv_eq _ _
  by_cases hsame : (start &&& ~~~mask) = (last &&& ~~~mask)
  swap
  · rw [if_pos (bne_iff_ne.2 hsame)]
    simp only [NonDetE.whenE, if_pos (ho.not.1 hsame), NonDetE.throwError, ndE_throw_bindA] at hc
    simp only [error.range, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, _, run_liftME_errA (hc.trans rfl), Or.inl ⟨rfl, ?_⟩⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    exact (wa_valm _ _).symm
  rw [if_neg (fun h => (bne_iff_ne.1 h) hsame)]
  simp only [NonDetE.whenE, if_neg (not_not_intro (ho.1 hsame)), ndE_pure_bindA] at hc
  have hrw := rightsS2E EX hsr (hpg.1 hleaf)
  have hInv := (labNA_vsFlA lbl.val hl.1 hl.2).2
  have heq : lbl = fl4_abi.label.ARMVSpaceInvalidate_Data ↔ lbl.val = 43 :=
    ⟨fun e => by rw [e]; simp [fl4_abi.label.ARMVSpaceInvalidate_Data],
      fun e => UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMVSpaceInvalidate_Data])⟩
  obtain ⟨d, hd', -⟩ := spec_ex_fd (U64.sub_spec (x := finish) (y := start) (by scalar_tac))
  have hpa : ept.leaf_base (L.mem s lsl) lsh = ok (⟨baseShE (L.mem s lsl) lsh.val⟩ : U64) := by
    rw [ept_leaf_baseE, page_baseE _ _ (by omega)]
  let iv := VSpaceInvocation.vspaceFlush (labelToFlushType lab) start.bv last.bv
    ((pteBaseAddr pte &&& ~~~mask.bv) + (start.bv &&& mask.bv)) (specPtr p) (asidOfA asid)
  obtain ⟨σ', hp', hms⟩ := perfExtFl_memA iv (stUpdA σ σ.curThread x .restart)
  have hGood : ∀ (hR : ¬ (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite)) a',
      AR a' Z.hw →
      VsTopPostA (L := L) AR Z OS m σ
        ((NonDetE.liftME Fl4ArchInvocation.extVSpace (decodeS2Flush (Z := Unit) lab
          (start.bv :: finish.bv :: rest.map UScalar.bv)
          (.archObjectCap (.ext (.stage2VSpaceCap (specPtr p) (some (asidOfA asid))))))).run σ) s a
        (.Ok (), L.wr s (stA (L.curW s)) sched.TS_RESTART, a') := by
    intro hR a' ha'
    have hc' := hc
    rw [if_neg hR, ndE_pure_bindA] at hc'
    exact ⟨_, okD_memA (run_liftME_okA (hc'.trans rfl)), _, hset, σ', [], mem_archExtA hp',
      Z, rfl, rfl, (J1.of_arA ha').of_msA hms, T1, hCarry σ' hms⟩
  by_cases hInv' : lbl = fl4_abi.label.ARMVSpaceInvalidate_Data
  · rw [if_pos hInv']
    obtain ⟨r, hr, hiff⟩ := s2_rights_ofE (L.mem s lsl)
    rw [hr, bind_ok]
    by_cases hpR : r = capability.VM_READ_WRITE
    · simp only [hpR, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hst, bind_ok, lift, hpa, hd']
      exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' =>
        (WP.spec_ok _).2 (hGood (fun h => h.2 (hrw.2 (hiff.1 hpR))) a' ha')
    · simp only [bne_iff_ne.2 hpR, ↓reduceIte, bind_ok, error.illegal]
      have hR : labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite :=
        ⟨hInv.2 (heq.1 hInv'), fun h => hpR (hiff.2 (hrw.1 h))⟩
      simp only [if_pos hR, NonDetE.throwError, ndE_throw_bindA] at hc
      exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, run_liftME_errA (hc.trans rfl), Or.inl trivial⟩
  · simp only [if_neg hInv', hst, bind_ok, lift, hpa, hd']
    exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' =>
      (WP.spec_ok _).2 (hGood (fun h => hInv' (heq.2 (hInv.1 h.1))) a' ha')

end top

section dispatch
open Fl4Spec Fl4SpecA64

variable {H : Heap} {U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 2000000 in
/-- The level-zero Stage-2 root decoder at every label, including the illegal fallback. -/
theorem decInv_s2Vspace_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hIpa : S2IpaE ar a) (cte : CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Ept ptr 0#u64 mp asid va)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (xSlot : CapRef) (exs : List (Cap × CslotPtr)) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Ept ptr 0#u64 mp asid va) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((fl4ArchDecodeInvocation (Z := Unit) calling
        (fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
        (.ext (.stage2VSpaceCap (specPtr ptr) (asidDataA mp asid))) exs).run σ) s a res ⦄ := by
  obtain ⟨c, _, hc⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hc
  have h16 : asid.val < 65536 := hc.1.2
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok, ept_decode_eqA, fl4LabelOf_bvA,
    fl4ArchDecodeInvocation]
  by_cases hi : 42 ≤ lbl.val ∧ lbl.val ≤ 45
  · split <;> try split <;> try split <;> try split
    all_goals
      try exact s2_flushJA K E RS hTr hIpa ptr asid va mp h16 lbl _ length buf hi args hlen hargs
    exfalso
    have h : lbl.val = 42 ∨ lbl.val = 43 ∨ lbl.val = 44 ∨ lbl.val = 45 := by omega
    rcases h with h | h | h | h
    · exact ‹lbl ≠ fl4_abi.label.ARMVSpaceClean_Data› (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMVSpaceClean_Data]))
    · exact ‹lbl ≠ fl4_abi.label.ARMVSpaceInvalidate_Data› (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMVSpaceInvalidate_Data]))
    · exact ‹lbl ≠ fl4_abi.label.ARMVSpaceCleanInvalidate_Data› (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMVSpaceCleanInvalidate_Data]))
    · exact ‹lbl ≠ fl4_abi.label.ARMVSpaceUnify_Instruction› (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMVSpaceUnify_Instruction]))
  · have ho : lbl.val < 42 ∨ 45 < lbl.val := by omega
    have h42 : lbl ≠ fl4_abi.label.ARMVSpaceClean_Data := fun e => by rw [e] at ho; simp [fl4_abi.label.ARMVSpaceClean_Data] at ho
    have h43 : lbl ≠ fl4_abi.label.ARMVSpaceInvalidate_Data := fun e => by rw [e] at ho; simp [fl4_abi.label.ARMVSpaceInvalidate_Data] at ho
    have h44 : lbl ≠ fl4_abi.label.ARMVSpaceCleanInvalidate_Data := fun e => by rw [e] at ho; simp [fl4_abi.label.ARMVSpaceCleanInvalidate_Data] at ho
    have h45 : lbl ≠ fl4_abi.label.ARMVSpaceUnify_Instruction := fun e => by rw [e] at ho; simp [fl4_abi.label.ARMVSpaceUnify_Instruction] at ho
    simp only [h42, h43, h44, h45, ↓reduceIte, WP.spec_ok]
    refine ⟨rfl, rfl, .illegalOperation, run_liftME_errA ?_, Or.inl trivial⟩
    simp only [decodeS2Flush, NonDetE.unlessE, vsFlush_ofNA ho, Bool.false_eq_true, ↓reduceIte,
      NonDetE.throwError, ndE_throw_bindA]
    rfl

end dispatch

end

end Fl4ProofsA64.P3
