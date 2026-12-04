/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **`InvSpecA` of one CNode arm and one VSpace arm** (cost samples):
CNode Copy / Mint (`cnodeCopy`) and a plain Stage-1 frame map (`frameMapS1`).

The arm's spec data (`sd`, `ss`, `anc`, `cte`, `exs`, …) are the front end's own: the invocation's provider
instantiates the scope's constructor with them (the front end's outcomes are singletons), so these theorems take the
front-end values for them. `cnodeCopy_invSpecA` asks `anc = absCapA nc` and a source that is not a mapped page table
(for that cap the spec's representation of the mapped address is the source's, not `absCapA`'s).

Named premises: none beyond the arms'. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecIpcA
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P3.VsTopFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **A plain Stage-1 frame map's `InvSpecA`**, from the arm's outcome (module docstring). -/
theorem frameMapS1_invSpecA {σ σ' : State Unit} {blk call don : Bool} {label : Data} {args : List Data}
    {cptr : CapRef} {cte : CslotPtr} {c : Cap} {exs : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {p : ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool} {mp : Option (Asid × VSpaceRef)}
    (hlab : fl4LabelOf label = archL .armPageMap) (hc : c = .archObjectCap (.frameCap p R sz dev mp))
    (hN : ∀ c0 sl rest, exs = (c0, sl) :: rest → ∀ e, c0 ≠ .archObjectCap (.ext e))
    (hOut : ∃ (x : Fl4SpecA64.Tcb) (ivp : PageInvocation), σ.kheap σ.curThread = some (.tcb x) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (decodeFrameInvocation (Z := Unit) (specLabelWord (archL .armPageMap)) args cte
        (.frameCap p R sz dev mp) exs).run σ = ({(.ok (.invokePage ivp), σ)}, False) ∧
      (([] : List Data), σ') ∈ (performPageInvocation (Z := Unit) ivp (stUpdA σ σ.curThread x .restart)).1) :
    InvSpecA call blk don true label args cptr cte c exs buffer σ σ' := by
  obtain ⟨x, ivp, -, hset, hdec, hperf⟩ := hOut
  refine ⟨.invokeArchObject (.spec (.invokePage ivp)), _, ?_, hset, ?_⟩
  · have e : fl4DecodeInvocation (Z := Unit) call false label args cptr cte c exs buffer =
        Fl4Spec.NonDetE.liftME Fl4Invocation.invokeArchObject
          (fl4ArchDecodeInvocation call (fl4LabelOf label) args cptr cte (.frameCap p R sz dev mp) exs) := by
      rw [hc]; rfl
    rw [e, hlab, dec_pgMap_specA call args cptr cte exs p R sz dev mp hN]
    exact run_liftME_okA (run_liftME_okA hdec)
  · rw [if_pos rfl]
    refine ⟨[], ?_, fun _ _ _ => rfl⟩
    have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject (.spec (.invokePage ivp))) =
        archPerformInvocation (.invokePage ivp) := by
      cases blk <;> cases call <;> cases don <;> rfl
    rw [run]
    exact liftE_memA hperf

set_option maxHeartbeats 4000000 in
/-- **CNode Copy / Mint's `InvSpecA`**, from the arm's decode-site facts and outcome (module docstring). -/
theorem cnodeCopy_invSpecA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
    {nA : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {blk call don : Bool} {label : Data} {cptr : CapRef} {sl sd ss : CslotPtr} {c ac0 : Cap}
    {excaps : List (Cap × CslotPtr)} {exSl : CslotPtr} {buffer : Option ObjRef}
    {p r gs g lbl length buf index depth x0 si sdp : U64} {root nc : capability.Cap} {w : U64}
    (y0 y1 y2 y3 : U64) (rest : List U64)
    (hlbl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) (hlab : label = lbl.bv)
    (hlen : length.val = (y0 :: y1 :: y2 :: y3 :: rest).length)
    (hargs : ∀ (i : U64) x, (y0 :: y1 :: y2 :: y3 :: rest)[i.val]? = some x →
      msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hc : CapRelA (.CNode p r gs g) c) (hcv : CapValidA Z.th (.CNode p r gs g))
    (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    (hexc : excaps = (ac0, exSl) :: []) (hx0s : IsSlotA Z.th x0) (hroot : capA st s x0 = root)
    (hac0 : CapRelA root ac0)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hdn : capA st s (cslotAddrA sd) = .Null) (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hcop : cnode.copied_cap st s lbl length buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, false)))
    (hn : nc ≠ .Null)
    (hpt : ∀ q asid va, capA st s (cslotAddrA ss) ≠ .PageTable q true asid va)
    (hOut : ∃ (x : Fl4SpecA64.Tcb), σ.kheap σ.curThread = some (.tcb x) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      ((), σ') ∈ (capInsert (Z := Unit) (absCapA nc) ss sd (stUpdA σ σ.curThread x .restart)).1) :
    InvSpecA call blk don true label ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) cptr sl c excaps buffer σ σ' := by
  obtain ⟨x, -, hset, hperf⟩ := hOut
  have hR := J.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have hP := J.j.1.place
  have e0 : y0 = index := okinj ((hargs 0#u64 y0 rfl).symm.trans hi)
  have e1 : y1 = depth := okinj ((hargs 1#u64 y1 rfl).symm.trans hd0)
  have e2 : y2 = si := okinj ((hargs 2#u64 y2 rfl).symm.trans h2)
  have e3 : y3 = sdp := okinj ((hargs 3#u64 y3 rfl).symm.trans h3)
  subst e0 e1 e2 e3
  have h24 : 24 ≤ lbl.val ∧ lbl.val ≤ 27 := by
    have := lblA_copy; have := lblA_mint
    rcases hlbl with h | h <;> subst h <;> omega
  -- the label
  set slbl := specLabelWord (fl4LabelOf label) with hslbl
  have hg : genInvocationType slbl = cnodeLabelOfA lbl := by
    have key : ∀ (v : Nat) (g : GenInvocationLabels), lbl.val = v → labNA v = .spec (.genInvocationLabel g) →
        genInvocationType slbl = g := fun v g hv e => by
      rw [hslbl, hlab, fl4LabelOf_bvA, hv, e]
      have e' : invocationType (specLabelWord (.spec (.genInvocationLabel g))) = .genInvocationLabel g :=
        invocationType_fromEnumA _
      unfold genInvocationType
      rw [e']
    rcases hlbl with h | h
    · have hv : lbl.val = 24 := by rw [h]; exact lblA_copy
      rw [key 24 .cnodeCopy hv (by decide)]
      simp [cnodeLabelOfA, hv]
    · have hv : lbl.val = 25 := by rw [h]; exact lblA_mint
      rw [key 25 .cnodeMint hv (by decide)]
      simp [cnodeLabelOfA, hv]
  have hgl : IsCopyLabelA (genInvocationType slbl) := by
    rw [hg]; unfold cnodeLabelOfA IsCopyLabelA
    have : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
    rcases this with h | h | h | h <;> simp [h]
  -- the destination
  obtain ⟨r1, hr1, f1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV false _ c hc hcv y0 y1)
  unfold cspace.lookup_target_slot at hres
  rw [hr1] at hres
  have er1 : r1 = .Ok (cslotAddrA sd) := okinj hres
  subst er1
  cases f1 with
  | error _ => exact hrel1.elim
  | ok dsl =>
  obtain ⟨hd1, pd, hpd1, hpd, -⟩ := hrel1
  have edsl : dsl = sd := cslotAddrA_inj hP ⟨pd, hpd1, Or.inl hpd⟩ hAd hd1.symm
  subst edsl
  have hlt : (lookupTargetSlot (Z := Unit) c (dataToCptr y0.bv) (dataToNat y1.bv)).run σ = ({(.ok dsl, σ)}, False) := he1
  obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA hpd1 hpd
  replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
  have hadn : ad = .nullCap := by
    have h := hcad.2; rw [hdn] at h; exact h.symm
  have hee := ensureEmpty_runA dsl σ hgd
  rw [if_pos hadn] at hee
  -- the source
  obtain ⟨r2, hr2, f2, he2, hrel2⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV true root ac0 hac0 (hroot ▸ hV x0 hx0s) y2 y3)
  rw [show cspace.lookup_source_slot st s root y2 y3 = cspace.lookup_slot_for_cnode_op st s true root y2 y3 from rfl,
    hr2] at hsrc
  have er2 : r2 = .Ok (cslotAddrA ss) := okinj hsrc
  subst er2
  cases f2 with
  | error _ => exact hrel2.elim
  | ok ssl =>
  obtain ⟨hs1, ps, hps1, hps, -⟩ := hrel2
  have essl : ssl = ss := cslotAddrA_inj hP ⟨ps, hps1, Or.inl hps⟩ hAs hs1.symm
  subst essl
  have hls : (lookupSourceSlot (Z := Unit) ac0 (dataToCptr y2.bv) (dataToNat y3.bv)).run σ =
      ({(.ok ssl, σ)}, False) := he2
  have hsO : cslotAddrA ssl ∈ OS := J.j5.2.1 _ (hAs.isSlot hP)
  obtain ⟨srcA, hsca, hgs⟩ := hR.slot_capA hps1 hps
  replace hsca : CapRelA (capA st s (cslotAddrA ssl)) srcA := hsca
  have hsA : absCapA (capA st s (cslotAddrA ssl)) = srcA := hsca.2.eq_abs hpt
  have hsan : srcA ≠ .nullCap := hsca.ne_null hsn
  have hnc0 : isUtA (capA st s (cslotAddrA ssl)) = true → NoChildrenRelA (st := st) s σ (cslotAddrA ssl) ssl := by
    intro hu
    obtain ⟨q, b, i, ee, hcu⟩ := isUtA_ut hu
    exact noChildren_of_adjA hP J.sys.ent.os (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)) J.j.1.cdt hAs hsO hcu (J.sys.sysl.sys.stz.1.2.1 _ hsO hu)
  have hlen' : length.val = rest.length + 4 := by simpa using hlen
  have hargs' : ∀ (i : U64) v, rest[i.val - 4]? = some v → 4 ≤ i.val →
      msg.syscall_arg st s (L.curW s) buf i = ok v := by
    intro i v hv hi4
    apply hargs i v
    have : i.val = (i.val - 4) + 4 := by omega
    rw [this]; simpa using hv
  obtain ⟨r3, hr3, R, hR3, hrel3⟩ := copied_relA s σ lbl slbl hg h24 length buf (L.curW s) (cur_thread_ok s) rest
    hlen' hargs' ssl dsl _ hsca.1 (CapRt.decodeF_encWf _ _) hnc0
  have er3 : r3 = .Ok (nc, false) := okinj (hr3.symm.trans hcop)
  subst er3
  obtain ⟨hReq, hwf, -⟩ := hrel3
  have hnn : absCapA nc ≠ .nullCap := fun e => hn ((absA_null_iff hwf).1 e)
  have hrest : (copyRestA slbl (rest.map UScalar.bv) ssl dsl srcA).run σ =
      ({(.ok (.insertCall (absCapA nc) ssl dsl), σ)}, False) := by
    rw [← hsA, hR3, hReq]
    simp [finishResA, hnn]
  have hdec : (decodeCnodeInvocation (Z := Unit) slbl ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) c
      (excaps.map Prod.fst)).run σ = ({(.ok (.insertCall (absCapA nc) ssl dsl), σ)}, False) := by
    simp only [List.map_cons]
    rw [decode_lookupA slbl c (excaps.map Prod.fst) hgl.facts.1, run_bind_okA hlt]
    rw [hexc]
    simp only [List.map_cons, List.map_nil]
    rw [copyTail_bodyA _ hgl, run_bind_okA hee, run_bind_okA hls, run_bind_okA (run_liftEA hgs)]
    simp only [hsan, Fl4Spec.NonDetE.whenE, ↓reduceIte, ndE_pure_bindA]
    exact hrest
  refine ⟨.invokeCNode (.insertCall (absCapA nc) ssl dsl), _, ?_, hset, ?_⟩
  · have ec : c = .cnodeCap (specPtr p) r.val (bitsOfA g.val gs.val) := by
      have h : absCapA (.CNode p r gs g) = c := hc.2
      exact h.symm
    have e : fl4DecodeInvocation (Z := Unit) call false label ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) cptr sl c
        excaps buffer = Fl4Spec.NonDetE.liftME Fl4Invocation.invokeCNode
          (decodeCnodeInvocation slbl ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) c (excaps.map Prod.fst)) := by
      rw [ec]; rfl
    rw [e]
    exact run_liftME_okA hdec
  · rw [if_pos rfl]
    refine ⟨[], ?_, fun _ _ _ => rfl⟩
    have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeCNode (.insertCall (absCapA nc) ssl dsl)) =
        (do Fl4Spec.NonDetE.liftE <| capInsert (absCapA nc) ssl dsl
            Fl4Spec.NonDetE.returnOk []) := by
      cases blk <;> cases call <;> cases don <;> rfl
    rw [run, ExceptT.run_bind]
    exact mem_bindA.2 ⟨(.ok (), σ'), liftE_memA hperf, Set.mem_singleton _⟩

end

end

end Fl4ProofsA64.P3
