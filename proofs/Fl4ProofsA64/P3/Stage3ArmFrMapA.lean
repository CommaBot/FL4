/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms): **`JStage3A` across a successful Stage-1 `ARMPageMap`**
(`JStage3A.frameMapS1A`): the shape lemma (`page_map_shapeA`), the slot-first wrapper `of_capVsFrameA` with the one
descriptor write as its VSpace write set. The final-state facts owed at T3 (`SysL`, `BXI` at some `Ac'`, `UserOK`,
J7) are the arm hypothesis `fin`. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3MapShapeA
import Fl4ProofsA64.P3.Stage3MapUnmA
import Fl4ProofsA64.P3.VsMapJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- `set_cap` has one outcome on the spec side. -/
theorem setCap_detA {cap : Cap} {sl : CslotPtr} {σ a b : State Unit}
    (h1 : ((), a) ∈ (Fl4SpecA64.setCap (Z := Unit) cap sl σ).1)
    (h2 : ((), b) ∈ (Fl4SpecA64.setCap (Z := Unit) cap sl σ).1) : a = b := by
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', k1, c1, e1⟩ := setCap_objA h1
  obtain ⟨q, q', k2, c2, e2⟩ := setCap_objA h2
  rw [k1] at k2
  cases k2
  rw [c1] at c2
  cases c2
  exact e1.trans e2.symm

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across a successful Stage-1 `ARMPageMap`** (module docstring). -/
theorem JStage3A.frameMapS1A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s s3 : S} {a a3 : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    {fp asid0 va0 rt : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0)
    (FP : FrPlA sz fp mp asid0)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) (call : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
      (.Frame fp sz rt dev mp false asid0 va0) call buf extra = ok (core.result.Result.Ok (), s3, a3))
    (fin : ∀ (x : Fl4SpecA64.Tcb) (σ3 : Fl4SpecA64.State Unit) (iv : Fl4SpecA64.ArchInvocation),
      σ.kheap σ.curThread = some (.tcb x) →
      (Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ =
        ({(.ok iv, σ)}, False) →
      ∀ ivp, iv = .invokePage ivp →
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) ivp
        (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (ivp : _) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ =
        ({(.ok (.invokePage ivp), σ)}, False) ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) ivp
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a3 σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hos := hx
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  have hSh := page_map_shapeA (L := L) (extra := extra) ar E0 RS cte hab hos hcap FP slbl hl length buf args hlen hargs
    call x0 hx0 exs hex hS1 hHi s3 a3 hdec
  obtain ⟨hfl, ivp, hD, x', s2, σ2, asid1, va, p, i, e, pte, σp, σ', hk', -, hsc, hσ2, HSs, hEnc, hca, hks2, hcpu2,
    R2, hJ2, hFr2, hva, hp, hreach, hi, hk1, hk3', hwr, ⟨pa, sm, att, rg, hpte⟩, hA, hks3, hcpu3, hm3, ⟨t', hσp, happ⟩, hms,
    hperf, VR, HS2⟩ := hSh
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  obtain rfl : x' = x := by
    rw [hk] at hk'
    injection hk' with h
    injection h with h
    exact h.symm
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  have hs1m : ∀ b, Aligned b → b ≠ stA (L.curW s) → L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) b = L.mem s b :=
    fun b hb hn => by
      have : WritesIn st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) (fun w => w = stA (L.curW s)) := by
        refine writesIn_wr ?_
        have hc := J.sr.core.tcbs _ J.sr.curT
        exact field_aligned hc (by simp) (by simp)
      exact this.mem_eq hb hn
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks hcpu hs1m hsc
  have c0 : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0 := hcap
  have c1 : capA st s1 (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0 := (hOS1.capA hx).trans c0
  have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0 := c1
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hok : CapObjOkA Z (.Frame fp sz rt dev true false asid1 va) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), fun _ _ => hva⟩
  have hM : MapAlikeA (.Frame fp sz rt dev true false asid1 va) (.Frame fp sz rt dev mp false asid0 va0) := .frame ..
  have hirq : CapOkA (stUpdA σ σ.curThread x' .restart).interruptIrqNode cte
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (asidOfA asid1, va.bv)))) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x' .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧ CapRelA (capAtA (L.mem s1) (cslotAddrA cte)) ac := by
      obtain ⟨o, idx⟩ := cte
      obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hab
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk, -, hr⟩ := J1.j.1.st.cnode p _ hc
        obtain ⟨ac, hac, hrel⟩ := hr idx rfl
        exact ⟨_, ac, hk, hac, hrel⟩
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk, hr⟩ := J1.j.1.st.tcb p ht
        obtain ⟨ac, hac, hrel⟩ := hr i hi
        refine ⟨_, ac, hk, hac, ?_⟩
        unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel
    obtain ⟨o, ac, hko, hco, hrel⟩ := obj
    rw [e] at hko
    rw [c1'] at hrel
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco with rfl | ⟨_, _, _, rfl⟩
    · cases hrel.2
    · cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (some (asidOfA asid1, va.bv)))) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  -- the record across the cap write, from the shape lemma
  obtain ⟨J2, hT2⟩ := hJ2 hTr0 hnul0 (fun h => by cases h) (by rw [c0]; exact fun h => by cases h)
    (by rw [c0]; exact hM.ua) hok
  have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
  have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
  have wS := writesIn_setCapA al_x al_x8 hsc
  have hal : Aligned (peAF p i) := peAF_alignedA (J.j.1.vs.al_mod hp) hi
  have wP : WritesIn st s2 s3 (fun b => b = peAF p i) := by
    refine ⟨hks3, hcpu3, fun b hb hn => ?_⟩
    rw [hm3 b hb, L.mem_wr_ne hal hb (fun h => hn (UScalar.eq_of_val_eq h).symm)]
  have hmslot : L.mem s3 (peAF p i) = e := by rw [hm3 _ hal, L.mem_wr_same hal]
  have hk31 : L.ksb s3 = L.ksb s1 := wP.1.trans wS.1
  have hcpu31 : L.cpu s3 = L.cpu s1 := wP.2.1.trans wS.2.1
  have hk30 : L.ksb s3 = L.ksb s := hk31.trans hks
  -- the typing across the leaf write, from `s`
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -, -, -, r2⟩ := J.j7
  obtain ⟨PpJ, TbJ, HrJ, TeJ, KtJ, LvJ, ReJ, bitsJ, R2J, -, -⟩ := r2
  have Psp : ∀ b, b = peAF p i → VsR (L.ksb s) Pt b := fun b hb => by
    rw [hb]; exact vsW_pageA link (Or.inr (Or.inl hp)) hi
  have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s) := J.vsOk
  have hksF : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by
    have := J.sr.ksFit
    unfold ksSizeA at this
    omega
  have hty : VsTyR st (L.ksb s) (PoolSet st Z.Pp s) ∅ Tb Lv s := by rw [J.pp]; exact J.sys.ent.vs
  have R0 := J.j.1.vs
  have hpa : p.val % 4096 = 0 := R0.al_mod hp
  have keep : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → b ≠ peAF p i → L.mem s3 b = L.mem s b := by
    intro b hb hne
    have hbal := vo.al b hb
    have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b hb (slotWord_inOS hO hx h)
    have hnst : b ≠ stA (L.curW s) := (RS.vs b hb).2
    exact ((wP.mem_eq hbal hne).trans (wS.mem_eq hbal hns)).trans (hs1m b hbal hnst)
  have nPool : ∀ q ∈ PoolSet st Z.Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa q o ≠ peAF p i := by
    intro q hq o ho h8
    obtain ⟨j, hj, ej⟩ := peAF_offA q o ho h8
    rw [← ej]
    refine peAF_ne_tabA hpa (Nat.mod_eq_zero_of_dvd (R0.pal q hq.1)) hi (by omega) (fun h => ?_)
    obtain ⟨f, kf, -⟩ := R0.pool q hq.1
    obtain ⟨tp, kp, -⟩ := R0.pt p hp
    rw [h, kp] at kf
    cases kf
  have hb1 : Z.Lv p < 3 → dBitA e 1 = false := fun hlt => by
    rw [hpte] at hwr
    have h := hwr.2.2.2.1
    cases hd : dBitA e 1
    · rfl
    · have := h.1 hd; omega
  have nAs : ¬ AsW (L.ksb s) (peAF p i) := by rw [← hks2]; exact hA
  have vsT := VsTyR.leafWrA (Pp := Z.Pp) (Tr := Tb) (Lv := Lv) (s := s) (s' := s3) (b := peAF p i) (w := e)
    hty hk30 (by rw [J.pp]; exact keep) hmslot nAs nPool
    (leafOkA R0 J.j.1.ext hty hksF hp hreach hi hb1)
  rw [J.pp] at vsT
  -- J7's reach of the written table
  have hrec := recReach_pathA R0 J.j.1.ext hty hksF hreach.choose_spec.choose_spec.2
  have hpools : PoolSet st Z.Pp s ⊆ PoolSet st PpJ s := fun q hq => by
    obtain ⟨-, o, h1, h2, h3, h4, h5⟩ := hq
    rw [← h4]
    exact R2J.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
  have hJR := vsReach_bridgeA hty R2J.core.stage1 hpools hrec.1
  have hJ : ∀ u ∈ OS, ∀ q a' v, capA st s1 u = .PageTable q false a' v → q ≠ p ∧ q.val % 4096 = 0 := by
    intro u hu q a' v hc
    rw [hOS1.capA hu] at hc
    have hunm : UnmCap (capA st s u) q 4096 := Or.inl ⟨rfl, a', v, hc⟩
    refine ⟨fun h => R2J.core.lookup.unmR1 hu hunm (h ▸ ⟨hJR.2.2.1, hJR.1⟩), ?_⟩
    obtain ⟨z, hz, hH⟩ := R2J.core.lookup.vh.1 u hu q 4096 hunm
    have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hz.symm.trans (by norm_num))
    have := J.sys.ent.heap.align q _ hH
    rw [hz12] at this
    exact this
  have main := J1.of_capVsFrameA (hpt := fun _ _ _ h => by cases h)
    (Q := fun s' a' σ'' hw => s' = s3 ∧ a' = a3 ∧ σ'' = σ' ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .Frame fp sz rt dev true false asid1 va) (by rw [c1]; exact hM) hok hirq hsci (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    (fun s2' σ2' hs2 hσ2' HS' w jx hcx => by
      obtain rfl : s2' = s2 := okinj (hs2.symm.trans hsc)
      obtain rfl : σ2' = σ2 := setCap_detA hσ2' hσ2
      have hAR : AR a3 Z.hw := by
        have h0 := FlA.arA K hfl J.j.1.ar
        rw [hdec] at h0
        obtain ⟨a', e', h⟩ := (WP.spec_ok _).1 h0
        simp only [Prod.mk.injEq, true_and] at e'
        rw [e']; exact h
      have J3 : JAtZAX (L := L) AR Z s3 a3 σ' m := by
        have := map_finJA_leaf E0 J2 hT2 hks2 hcpu2 hp (J.tabS1 p hp) hi hks3 hcpu3
          (fun b hb hne => wP.mem_eq hb hne) (hσp ▸ hms) VR
          (fun ppn h => by rw [happ, hpte] at h; cases h) hFr2 hos
        exact this.1.of_arA hAR
      have eσ : σ'.kheap = σp.kheap := by
        obtain ⟨ms, h⟩ := hms
        rw [h]
      have hset' : ∀ q ao, q ≠ specPtr p → (stUpdA σ σ.curThread x' .restart).kheap q = some (.archObj ao) →
          σ'.kheap q = some (.archObj ao) := fun q ao hq h => by
        rw [eσ, hσp, ptSetA_kheap, if_neg hq]
        exact HSs.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
      obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x' σ' _ hk hD ivp rfl hperf
      have osk3 : OSKeep st OS s2' s3 := osKeep_ofA hO fun b hb hin =>
        wP.mem_eq hb (fun h => vr.os b (Psp b h) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have capE3 : ∀ u ∈ OS, capA st s3 u = capA st s2' u := fun u hu => osk3.capA hu
      have hbk : ∀ u ∈ OS, ∀ c, capA st s3 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
          capA st s1 u = c := fun u hu c hc hn => by
        by_cases e : u = cslotAddrA cte
        · subst e
          rw [capE3 _ hx, hcx] at hc
          exact absurd hc.symm (hn _ _ _ _ _ _ _ _)
        · rw [capE3 u hu, hco u hu e] at hc
          exact hc
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2' u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx, c1]; exact hM
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2' (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      obtain ⟨Qb, Rb, q⟩ := J.sys.ent.bxi.1
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem s3 (wa t K) = L.mem s2' (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine wP.mem_eq (field_aligned hta (by omega) h8) (fun h => ?_)
        have hth : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
        have := (q.omega _ (vr.om _ (Psp _ h))).2.1 t hth
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2' s3 t := fun t ht => by
        refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
        · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
        · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
      have hj7' := hj7
      obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
      have hBw : ∀ b, (SlotWordA (cslotAddrA cte) b ∨ b = peAF p i) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hsl' | hb
        · have hal' : Aligned b := by rcases hsl' with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal' (Or.inr ⟨slotWord_inOS hO hx hsl', Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
        · exact Or.inl (Or.inl (vr.om b (Psp b hb)))
      have hsp : ∀ q', SchedPageA st Z OS s3 q' → SchedPageA st Z OS s1 q' := fun q' h => SchedPageA.backA hbk h
      have link1 : ∀ q', SchedPageA st Z OS s1 q' → q' ∈ Pt := fun q' h =>
        link q' (SchedPageA.backA (fun u hu c hc _ => (hOS1.capA hu).symm.trans hc) h)
      have hobj : ∀ u ∈ OS, CapObjOkA Z (capA st s1 u) := fun u hu => by
        by_cases h : IsSlotA Z.th u
        · exact J1.j.capObj h
        · rw [hnul u hu h]; exact CapObjOkA.null Z
      have R1 := J1.j.1.vs
      refine ⟨s3, a3, σ', Z.hw, fun b => b = peAF p i, Ac',
        ⟨wP, fun Pt'' Ub'' vr'' link'' b h => by rw [h]; exact vsW_pageA link'' (Or.inr (Or.inl hp)) hi,
          fun b h hbuf => J1.bufOff.page b hbuf p (Or.inr (Or.inl hp))
            (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi]; omega) (by rw [wm8_valA hi]; omega)
            (by rw [h]; rfl),
          HS2, ?_, ?_, J3, ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk31]; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk30 vsT.2 J.vsOk, bufVs_subA J.bufVs hk30 vsT.2,
          W7.inv_of_capw J1.sq (wS.trans wP) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, hj7, hsy⟩, rfl, rfl, rfl, rfl⟩
      · obtain ⟨ms, h⟩ := hms
        rw [h, hσp]; rfl
      · intro q' dv pg h
        refine (by
          rw [eσ, hσp, ptSetA_kheap, if_neg (fun e => ?_)]
          · exact h
          · obtain ⟨tp, kp, -⟩ := R2.pt p hp
            rw [e, kp] at h
            cases h)
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st J2.1.st (fun t ht => (J1.j.1.thT t).2 ht)
          HSs ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
          by_cases e1 : sbWordA t = cslotAddrA cte
          · rw [e1, capE3 _ hx, hcx] at h; cases h; rfl
          · rw [capE3 _ (sbS t ht), hco _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · refine UnmPtSpecA.ofLeafWrA (Pt := Pt) (p := p) (i := i) hpa hi hp hk1
          (fun h => (J.j.1.ext.pgd p h).1 (Or.inr (Or.inl hp))) R1.ytb R1.yal J1.j.1.ext.xal
          (fun q' hq => R1.al_mod hq) hobj hJ hbk (fun q' hq j hj hne => ?_) link1 hk31 hcpu31 hset'
          (by obtain ⟨tp, kp, -⟩ := R1.pt p hp; exact ⟨tp, kp⟩) J1.unmPt
        have hv : VsR (L.ksb s) Pt (peAF q' j) := Or.inl ⟨q', hq, core.num.U64.wrapping_mul j 8#u64,
          (wm8_offA hj).1, (wm8_offA hj).2, rfl⟩
        have hbal : Aligned (peAF q' j) := vr.al _ hv
        have hns : ¬ SlotWordA (cslotAddrA cte) (peAF q' j) := fun h => vr.os _ hv (slotWord_inOS hO hx h)
        exact (wP.mem_eq hbal hne).trans (wS.mem_eq hbal hns)
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk31]; exact J1.bufOff.vs b hb,
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨_, _, s3', a3', σ3', hw, P, Ac', -, hσk, HSsk, HSvk, -, -, Jf, e1, e2, e3, e4⟩ := main
  subst e1 e2 e3 e4
  exact ⟨x', ivp, σ3', Ac', hk, hset, hD, hperf, Jf, (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩

end

end

end Fl4ProofsA64.P3
