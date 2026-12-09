/-
P3 (aarch64, A64-P4 `tcbcfg`, CP0a): **the delete engine re-entered from a mid-invocation record**.

The syscall-entry lemmas `JSyscallA.delTreeA` / `delSiteA` / `delCanA` / `delHypsBaseA` / `delHypsTopA` read only fields of
`JStage3A` (the entry record's extra facts `act`, `running`, `curSc`, `cur` are not used), so here they are restated at an
arbitrary `JStage3A` state (`…G`), and

* **`TcbMidA.delChainA`**: `cdt::delete` of a TCB slot `slotIdx t i` (`i < 7`) from a chain's mid state `TcbMidA`: the post of
  `JSyscallA.restartDelGA` without the restart, plus P1's `DelR` kept (`cdt.delete.delR`, from the chain's `DelIn` / `DelR`
  at its entry state `s0`). At `Ok` the record `TcbMidA` is re-established at the post state; at `Preempted` the exit facts
  `BodyPreA`, `PreExitA` and `Clock` (the hpre carry) are exported.

Named premises: `DelPlatA` [P], `hCs` [S], `ArchPlat`, `ArchTotal`; the chain's `Clock` / `CounterStepA` come from `TcbMidA.time`
(kept by `WPostA`'s exit), so there is no state-quantified premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbInstallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64}

/-- The CDT tree over the `OS` slots at a record state. -/
theorem JStage3A.delTreeG {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    TreeA st OS Z.G.chains Z.G.par s :=
  J.j.1.cdt.tree.grow J.j5.2.1 fun y hy hn => J.j5.2.2 y hy hn

/-- The deletion's decode-site record at a record state. -/
theorem JStage3A.delSiteG {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    DelSiteA st Z.th OS s σ Z.G.chains :=
  ⟨J.finCov, J.frBase, ⟨J.j5.1.2.1.one, J.j5.1.2.1.chunk⟩, J.zwf⟩

/-- Every `OS` slot is a canonical address, at a record state. -/
theorem JStage3A.delCanG {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    ∀ x ∈ OS, obj.sext48 x = ok x :=
  fun _ hx => OSOK.canon J.sys.ent.os J.winOK hx

/-- **`DelHypsA` at a syscall entry's own state** (no body facts). -/
theorem JStage3A.delHypsBaseG [PlainStore st] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s)
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have hY : PtHA H Z.Y := by
    intro y hy
    obtain ⟨q', z, hq', h1, h2⟩ := J.setsInH.roots y (Or.inr hy)
    obtain ⟨g1, g2, -, -⟩ := root_pageA J.sys.ent.heap hq' h1 h2 (Or.inl rfl)
    exact ⟨q', z, hq', g1, g2⟩
  exact delHypsA_topGA hPl P s (DelFootA.of_entA J.toJEntA) J.offAsE
    (fun y hy j hj => ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw hY hy hj) hCs
    (Vcpu.vcpuHookA s P hCs) (DelS4A.ofHookA (Vcpu.vcpuHookA s P hCs))


/-- **`DelHypsA` with the body facts** (module docstring). -/
theorem JStage3A.delHypsTopG [PlainStore st] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWBodyA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
      (DelWBodyA (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s) σ.curThread m)
      (DelWBodyPA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have H0 := J.delHypsBaseG (Ag := Ag) hPl P hCs
  have step : ∀ {σ0 σ1 : Fl4SpecA64.State Unit}, DelBodyInvA σ.curThread m σ0 ∧ DelOwnA σ0 → DelStepCA σ0 σ1 →
      DelBodyInvA σ.curThread m σ1 ∧ DelOwnA σ1 := fun h k => ⟨BodyOKA.stepA h.1 k, h.2.stepA k⟩
  have sk : ∀ {σ0 σ1 : Fl4SpecA64.State Unit}, CurScA σ0 → DSkA σ0 σ1 → DelStepCA σ0 σ1 :=
    fun h k => DelStepA.ofWk h k.toDWkA (Or.inl k) k.ch
  refine
    { agree := H0.agree
      fin := finHookA_of_kinds fun k => ?_
      triv := fun s1 a1 σ1 G sl c D hW => H0.triv s1 a1 σ1 G sl c D hW.1
      pp := ?_
      post := ?_
      zomb := ?_
      swap := ?_
      empty := ?_
      wx := fun s1 a1 σ1 G hW => ⟨H0.wx s1 a1 σ1 G hW.1, hW.2⟩ }
  · have H1 := H0.fin.kind k
    cases k
    case endpoint =>
      exact H1.bodyCapA finBodySpec_epA fun _ _ _ _ _ D h hsl => delW_epPrA D h hsl
    case notification =>
      exact H1.bodyCapA finBodySpec_ntfnA fun _ _ _ _ _ D h hsl => delW_ntfnPrA D h hsl
    case reply =>
      exact H1.bodyA finBodySpec_replyA fun _ _ _ _ h =>
        ⟨(delW_prA h).1.curSc, (delW_prA h).1.1.rlsRun, (delW_prA h).1.2.1⟩
    case irqHandler =>
      exact H1.bodyCapA finBodySpec_irqA fun _ _ _ _ _ D h hsl => delW_irqPrA D h hsl
    case vcpu =>
      exact H1.bodyA finBodySpec_vcpuA fun _ _ _ _ h => (delW_prA h).1.notRunVm
    case thread =>
      exact H1.bodyA finBodySpec_threadA fun _ _ _ _ h => ⟨(delW_prA h).1.curSc, (delW_prA h).1.notRunVm⟩
    case schedContext => exact H1.bodyCapA finBodySpec_scA fun _ _ _ _ _ D h hsl => delW_scPrA D h hsl
    all_goals
      exact H1.bodyA (Pr := fun _ => True) (finBodySpec_vsA (by simp)) fun _ _ _ _ _ => trivial
  · intro s1 a1 σ1 G D hW
    refine WP.spec_mono (H0.pp s1 a1 σ1 G D hW.1) ?_
    rintro r ⟨hc, σ2, D', hr⟩
    refine ⟨hc, σ2, D', ?_⟩
    have T := (delW_prA hW.1).2
    have mono : σ1.curTime ≤ rawNextA σ1.machineState := BitVec.le_trans T.1 T.2.2.1
    rcases hr with ⟨e, hm, hW'⟩ | ⟨e, hm, hW'⟩
    · refine Or.inl ⟨e, hm, hW', ?_⟩
      rcases preemptionPoint_casesA P.numDomains1 (P.rawNow σ1) hm with ⟨-, rfl⟩ | ⟨t, F⟩
      · exact hW.2
      · have own := hW.2.2.tickA t
        exact ⟨ppBody_okA hW.2.1 t mono P.minAgree (F rfl) (delW_prA hW').2.1 own, own⟩
    · refine Or.inr ⟨e, hm, hW', ?_⟩
      rcases preemptionPoint_casesA P.numDomains1 (P.rawNow σ1) hm with ⟨c, -⟩ | ⟨t, -⟩
      · cases c
      · exact ppBody_preA hW.2.1 t mono (delW_prA hW').2.1 (hW.2.2.tickA t)
  · intro s1 a1 σ1 G cl D hW hcl hne hwf hno
    refine WP.spec_mono (H0.post s1 a1 σ1 G cl D hW.1 hcl hne hwf hno) ?_
    rintro r ⟨hc, σ2, hm, D', hW'⟩
    obtain ⟨i, rfl⟩ : ∃ i, cl = .IrqHandler i := by
      cases cl <;> simp [CleanCapA] at hcl hne
      exact ⟨_, rfl⟩
    exact ⟨hc, σ2, hm, D', hW', step hW.2 (postCapIrq_dlA _ σ1 _ hm).step⟩
  · intro s1 s2 a1 σ1 σ2 G sl p zt k hW hRz hZ hNZ D D' w HS hset hA hne hz hcap M
    refine ⟨H0.zomb s1 s2 a1 σ1 σ2 G sl p zt k hW.1 hRz hZ hNZ D D' w HS hset hA hne hz hcap M, step hW.2 ?_⟩
    refine sk (delW_prA hW.1).1.curSc (setCap_skA (absCapA (.Zombie p zt k)) sl σ1 ((), σ2) ?_)
    rw [hset]; exact rfl
  · intro s1 s2 a1 σ1 σ2 G sl p zt k hW h1 D D' w HS hm hA hz hne hcap M
    exact ⟨H0.swap s1 s2 a1 σ1 σ2 G sl p zt k hW.1 h1 D D' w HS hm hA hz hne hcap M,
      step hW.2 (sk (delW_prA hW.1).1.curSc (capSwapForDelete_skA _ _ σ1 _ hm))⟩
  · intro s1 s2 a1 σ1 σ2 G sl hW hRd D D' w HS hm hA hne h0 hcap M
    exact ⟨H0.empty s1 s2 a1 σ1 σ2 G sl hW.1 hRd D D' w HS hm hA hne h0 hcap M,
      step hW.2 (sk (delWx_prA hW.1).curSc (emptySlot_skA _ σ1 _ hm))⟩

set_option maxHeartbeats 8000000 in
/-- **`cdt::delete` of a TCB slot from a chain's mid state** (module docstring). `s0` is the chain's entry state with its
`DelIn`; `R` is P1's `DelR` from `s0` to the mid state `s`. -/
theorem TcbMidA.delChainA [PlainStore st] {ct : ObjRef} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    (hPl : ArchPlat ar)
    (Md : TcbMidA st AR Clock ct Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa Ag s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    {s0 : S} {Vc Ub Pt Ac1 : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
    (I : DelIn st ar H Z.Cs OS Vc Ub Pt K Ty s0) (R : DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 s)
    (sl : Fl4SpecA64.CslotPtr) (hAd : AbsSlotA Z.th sl) {t i : U64} (ht : t ∈ H.tcbs) (hi : i.val < 7)
    (hsl : cslotAddrA sl = slotIdx t i) :
    cdt.delete st ar s a (cslotAddrA sl) true ⦃ res =>
      DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 res.2.1 ∧
      ∃ σ' G', DStateA st Z.th OS res.2.1 σ' G' ∧
        ((res.1 = .Ok () ∧ capA st res.2.1 (cslotAddrA sl) = .Null ∧
          ((.ok (), σ') ∈ ((capDeleteGA Fl4SpecA64.fl4FinaliseCap sl).run σ).1) ∧
          (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s res.2.1 y) ∧
          ∃ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
            (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
            TcbMidA st AR Clock ct { Z with G := G', Q := Q, R := Rl, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack'
              κ n ar hPl.ipa Ag res.2.1 res.2.2 σ' m) ∨
         (res.1 = .Err .Preempted ∧
          ((.error (), σ') ∈ ((capDeleteGA Fl4SpecA64.fl4FinaliseCap sl).run σ).1) ∧
          BodyPreA σ' m ∧ σ'.curThread = σ.curThread ∧ PreExitA σ' ∧ Clock res.2.2 σ'.machineState ∧
          ∃ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
            (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
            JStage3A st AR { Z with G := G', Q := Q, R := Rl, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
              (J5A st) (J7A st (J7R2A st ar hPl.ipa)) res.2.1 res.2.2 σ' m)) ⦄ := by
  obtain rfl : ct = σ.curThread := Md.body.2.1.symm
  have hT := Md.J.delTreeG
  have D1 : DStateA st Z.th OS s σ Z.G :=
    DStateA.ofEntA Md.J.toJEntA hT Md.J.j5.2.1 Md.J.j5.2.2 Md.J.delSiteG
  have JT := Md.J.toTA Md.sact Md.nsw
  have JL : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      s a σ m := { JT with j7 := J7A.toLA JT.j7 }
  have fx : DelCapFxA st Z H s :=
    { fhSlot := fun t ht => isSlot_fhA ((Md.J.sr.thT t).2 ht)
      tmoSlot := fun t ht => isSlot_tmoA ((Md.J.sr.thT t).2 ht)
      fhOK := Md.J.fhOK
      vfh := Md.J.vfh
      ptCapIn := Md.J.ptCapIn }
  have X : DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa)) s a σ Z.G :=
    ⟨⟨Z.Q, Z.R, Z.hw, Ac, Bf, stack, JL, Std6GA.ofJA Md.J Md.fr⟩, Md.J.j5.1.1.parentAdj, Md.J.zombieNoVcpu,
      Md.J.sys.sysl.bh, Md.J.sys.sysl.ct, fx⟩
  have hW1 : DelWBodyA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m s a σ Z.G :=
    ⟨⟨⟨⟨rfl, rfl⟩, X, Md.J.schedValid⟩, Md.time⟩, Md.body, Md.own⟩
  have hx : slotIdx t i ∈ OSN OS (L.ksb s0) := R.slot I ht hi
  have hdel := delete_exposedGA Md.J.sys.ent.os Md.J.delCanG (Md.J.delHypsTopG (Ag := Ag) hPl P hCs) sl hAd s a σ Z.G D1
    hW1
  have hdR : cdt.delete st ar s a (cslotAddrA sl) true ⦃ r => DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 r.2.1 ⦄ := by
    rw [hsl]; exact cdt.delete.delR I R hx
  refine WP.spec_mono (WP.spec_and hdel hdR) ?_
  rintro ⟨r1, s1, a1⟩ ⟨⟨σ', G', D', -, -, hres, hW'⟩, hR⟩
  refine ⟨hR, σ', G', D', ?_⟩
  rcases hres with ⟨h1, ⟨v, hv⟩, hnul, -, hch⟩ | ⟨h1, hv⟩
  · subst h1
    have Pr := delW_prA hW'.1
    obtain ⟨⟨⟨-, X', sv⟩, tm⟩, Binv, Own⟩ := hW'
    obtain ⟨Q, Rl, hw, Ac', Bf', stack', Jd⟩ := X'.toStage3A hR.sys hR.sym sv
    obtain ⟨⟨Q0, R0, hw0, Ac0, Bf0, stack0, J0, Φ⟩, -⟩ := X'
    exact Or.inl ⟨rfl, hnul, capDeleteGA_ok hv, fun y hy hne => hch y hy hne, Q, Rl, hw, Ac', Bf', stack',
      { J := Jd, sact := Pr.1.2.1, nsw := Binv.2.2.1, body := Binv, own := Own, time := Pr.2, fr := Φ.frAg }⟩
  · subst h1
    obtain ⟨hWt, hpp, hcur, hns, hps, hown⟩ := hW'
    have Pr := delW_prA hWt
    obtain ⟨⟨-, X', sv⟩, tm⟩ := hWt
    obtain ⟨Q, Rl, hw, Ac', Bf', stack', Jd⟩ := X'.toStage3A hR.sys hR.sym sv
    refine Or.inr ⟨rfl, capDeleteGA_err hv, hpp, hcur, ⟨hns, fun d p => ?_, fun x hx => ?_, ?_, fun hr x hx => ?_,
      hown.1, hown.2⟩, Pr.2.2.1, Q, Rl, hw, Ac', Bf', stack', Jd⟩
    · rw [hcur]; exact hps.1 d p
    · exact hps.2.1 x (by rw [← hcur]; exact hx)
    · rw [hcur]; exact hps.2.2.1
    · exact hps.2.2.2 hr x (by rw [← hcur]; exact hx)


set_option maxHeartbeats 16000000 in
/-- **One chain step: `install_tcb_cap` of TCB slot `i ≠ 2, 5` from a mid state** (module docstring): `delChainA`, then
`TcbMidA.installTcbCapA` with the P1 facts from the record (`JStage3A.tcbInsP1A`), and P1's `DelR` kept across the call
(`tcb.install_tcb_cap.delR`). `hS` / `hI` say the source slot and the invoked slot still hold (or lost, by this chain)
the caps the decode read (`c0`, the thread cap). -/
theorem TcbMidA.chainStepA [PlainStore st] {ct : ObjRef} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Md : TcbMidA st AR Clock ct Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa Ag s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    {s0 : S} {Vc Ub Pt Ac1 : Set U64} {K0 : capability.Cap → Prop} {Ty : S → Prop}
    (I : DelIn st ar H Z.Cs OS Vc Ub Pt K0 Ty s0) (R : DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 s)
    {t idx slot src : U64} {i : Nat} (ht : Z.th t = some .tcb) (hidx : idx.val = i) (hi : i < 7) (hi2 : i ≠ 2)
    (hi5 : i ≠ 5) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (hroot : obj.Tcb.slot t idx = ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot) {ps : U64}
    (hCs' : κsrc.1 = specPtr ps ∧ Z.th ps = some (.cnode κsrc.2.length)) (hκsrc : cslotAddrA κsrc = src)
    (hsrc0 : src ≠ 0#u64) (hsrcOS : src ∈ OS) (hslotOS : slot ∈ OS)
    (hneS : src ≠ cslotAddrA (specPtr t, tcbCnodeIndex i)) (hneI : slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex i))
    {nc c0 : capability.Cap} {anc : Fl4SpecA64.Cap}
    (hnn : nc = .Null → anc = .nullCap) (Kn : nc ≠ .Null → TcbInsKA H Z.th m n i nc c0 anc)
    (hder : nc ≠ .Null → ∀ s' : S, objects.derive_cap st s' src c0 = ok (.Ok nc) ∨
      ∃ p r gs g gs' g', c0 = .CNode p r gs g ∧ nc = .CNode p r gs' g')
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hS : capA st s src = c0 ∨ capA st s src = .Null ∨ HomeZA st s src)
    (hI : capA st s slot = .Thread t ∨ capA st s slot = .Null ∨ HomeZA st s slot) :
    ∃ (r : core.result.Result Unit error.Exc) (s2 : S) (a2 : A) (σ' : Fl4SpecA64.State Unit),
      tcb.install_tcb_cap st ar s a t slot idx nc src = ok (r, s2, a2) ∧
      DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 s2 ∧
      ((r = .Ok () ∧ (.ok (), σ') ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs i (some (anc, κsrc))).run σ).1 ∧
        (∀ y ∈ OS, y ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) → ChgZA st s s2 y) ∧
        (capA st s2 (cslotAddrA (specPtr t, tcbCnodeIndex i)) = .Null ∨
          capA st s2 (cslotAddrA (specPtr t, tcbCnodeIndex i)) = nc) ∧
        ∃ (Gi : MdbGhostA) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
          (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
          TcbMidA st AR Clock ct { Z with G := Gi, Q := Q, R := Rl, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack'
            κ n ar hPl.ipa Ag s2 a2 σ' m) ∨
       (r = .Err .Preempted ∧
        (.error (), σ') ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs i (some (anc, κsrc))).run σ).1 ∧
        BodyPreA σ' m ∧ σ'.curThread = σ.curThread ∧ PreExitA σ' ∧ Clock a2 σ'.machineState ∧
        ∃ (Gi : MdbGhostA) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
          (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
          JStage3A st AR { Z with G := Gi, Q := Q, R := Rl, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
            (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a2 σ' m)) := by
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex i) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨ht, i, hi, rfl⟩⟩
  have htT : t ∈ H.tcbs := by rw [Md.J.tcbs]; exact (Md.J.j.1.thT t).1 ht
  have hAs' : AbsSlotA Z.th κsrc := ⟨ps, hCs'.1, Or.inl hCs'.2⟩
  have hi' : idx.val < 7 := by rw [hidx]; exact hi
  have hslotIdx : slotIdx t idx = cslotAddrA sl := okinj ((tcb_slot_val _ _).symm.trans hroot)
  have hdOS : cslotAddrA sl ∈ OS := Md.J.j5.2.1 _ (hAd.isSlot Md.J.j.1.place)
  have hcan : obj.sext48 (cslotAddrA sl) = ok (cslotAddrA sl) := Md.J.delCanG _ hdOS
  have hdelP := Md.delChainA hPl P hCs I R sl hAd htT hi' hslotIdx.symm
  have hdR : tcb.install_tcb_cap st ar s a t slot idx nc src ⦃ r => DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 r.2.1 ⦄ :=
    tcb.install_tcb_cap.delR I R htT hi' (by rw [hidx]; exact hi2) hslotOS (fun h => hsrcOS) hnc (by rw [hidx]; exact hi5)
  obtain ⟨⟨r, sd, ad⟩, hdel0, hRd, σd, Gd, Dd, hres⟩ := spec_existsA hdelP
  rcases hres with ⟨h1, hnull, hspec, hch, Q, Rl, hw, Ac', Bf', stack', Md2⟩ | ⟨h1, hspec, hpp, hcur, hpre, hclk, Q, Rl, hw, Ac', Bf', stack', Jd⟩
  · subst h1
    have hdel1 : cdt.delete st ar s a (cslotAddrA sl) true = ok (.Ok (), sd, ad) := hdel0
    have hkS : capA st sd src = c0 ∨ capA st sd src = .Null ∨ HomeZA st sd src := by
      rcases hch src hsrcOS hneS with h | h | h
      · rcases hS with e | e | e
        · exact Or.inl (h.trans e)
        · exact Or.inr (Or.inl (h.trans e))
        · exact Or.inr (Or.inr (by obtain ⟨zt, k, e'⟩ := e; exact ⟨zt, k, h.trans e'⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hkI : capA st sd slot = .Thread t ∨ capA st sd slot = .Null ∨ HomeZA st sd slot := by
      rcases hch slot hslotOS hneI with h | h | h
      · rcases hI with e | e | e
        · exact Or.inl (h.trans e)
        · exact Or.inr (Or.inl (h.trans e))
        · exact Or.inr (Or.inr (by obtain ⟨zt, k, e'⟩ := e; exact ⟨zt, k, h.trans e'⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hP1 : nc ≠ .Null → capA st sd src = c0 → capA st sd slot = .Thread t →
        TcbInsP1A st ar hPl.ipa { Z with G := Gd, Q := Q, R := Rl, hw := hw } H OS ia ie m sd σd nc anc κsrc sl :=
      fun hn hSd hId => Md2.J.tcbInsP1A hA hPl ht hidx hi hi2 hi5 hroot hslotOS hId hAs' hκsrc hsrcOS hneS hnull hcan
        (Kn hn) hSd (hder hn sd)
    obtain ⟨s2, σ2, Gi, hR, hS2, Md3, hbk, ek, hdd⟩ := Md2.installTcbCapA ht hi hi2 hidles hroot hdel1 hspec hnull hcan
      hAκ hκ hCs' hκsrc hsrc0 hnn Kn hkS hkI hP1
    have hDR := hdR
    rw [hR] at hDR
    refine ⟨.Ok (), s2, ad, σ2, hR, (by have h := (WP.spec_ok _).1 hDR; exact h), Or.inl ⟨rfl, hS2, fun y hy hne => ?_, hdd, ?_⟩⟩
    · exact (hch y hy hne).trans (ChgZA.of_eq (ek y hy hne))
    · exact ⟨Gi, Q, Rl, hw, Ac', Bf', stack', Md3⟩
  · subst h1
    obtain ⟨hR, hS⟩ := tcbInstallCap_preemptedA (target := t) (src := src) (nc := nc) (slot := slot) (κs := κs)
      (κsrc := κsrc) (anc := anc) hroot (hdel0) hspec
    have hDR := hdR
    rw [hR] at hDR
    exact ⟨.Err .Preempted, sd, ad, σd, hR, (by have h := (WP.spec_ok _).1 hDR; exact h),
      Or.inr ⟨rfl, hS, hpp, hcur, hpre, hclk, Gd, Q, Rl, hw, Ac', Bf', stack', Jd⟩⟩

end

end

end Fl4ProofsA64.P3
