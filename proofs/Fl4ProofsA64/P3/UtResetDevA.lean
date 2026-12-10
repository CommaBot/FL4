/-
P3 (aarch64, A64-P3 Untyped; lead 10:53:55Z item 1): **the reset of a used device untyped.**

FL4 rewrites the cap with free index 0 and nothing else; the spec deletes the region's objects, then writes free index
0.

* `SysL.devRstA`: A64 P1's `SysL ∧ SymL ∧ BlkOK` across the free-index write of a childless device untyped.
* **`utReset_devA`**: FL4's `reset_untyped` succeeds, the spec's `resetUntypedCap` has the matching outcome, and
  `JStage3A` holds on the same `Z`, `H`, `OS`, with `SymL` and the new cap.

Named premises:
* [J] `symL`: A64 P1's `SymL`.
* [S] `othT`, `othC`: another core's current thread and current SC are not in the region.
* [P] `hPost`: the spec's `arch_post_reset_untyped` has the no-change outcome (a theorem for a device untyped:
  `archPostResetUntyped_devA`, `P3/UtRtResetDevA`).
`UtKeepCurA σ σ2`: the reset keeps the current thread and SC (as `utReset_smallA`).
-/
import Fl4ProofsA64.P3.UtDropDevA
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.UtKeepCurA
import Fl4ProofsA64.P3.UtSbufA
import Fl4ProofsA64.P1.MdbRstD
import Fl4ProofsA64.P1.MdbSetCapG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

set_option maxHeartbeats 2000000 in
/-- **The free-index write of a childless device untyped keeps `SysL ∧ SymL` and `BlkOK`** (MdbSetCapG's `sysLG`
with the untyped's own cap facts, and MdbRstD's `StZ.devRst` for the untyped bundle). -/
theorem SysL.devRstA (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) {x p sb fi : U64} (hx : x ∈ OS)
    (hc : capA st s x = .Untyped p sb fi true)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y x) {w0 w1 : U64}
    (hd : capability.Cap.decode w0 w1 = ok (.Untyped p sb 0#u64 true))
    (w : WritesIn st s (L.wr (L.wr s x w0) (wa x 8#u64) w1) (W7.CapW H.tcbs H.omega H.frame)) :
    SysL st H Cs OS ia ie (L.wr (L.wr s x w0) (wa x 8#u64) w1) ∧
      SymL st H Cs (L.wr (L.wr s x w0) (wa x 8#u64) w1) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac
        (L.wr (L.wr s x w0) (wa x 8#u64) w1) := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  generalize hs' : L.wr (L.wr s x w0) (wa x 8#u64) w1 = s' at w ⊢
  have ed : capA st s' x = .Untyped p sb 0#u64 true := by rw [← hs']; exact capA_wr2_self hO hx hd
  have hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := fun y hy e => by
    rw [← hs']; exact capA_wr2_other hO hx hy e
  have u : UBm st OS s s' := fun y hy => by
    by_cases e : y = x
    · subst e; exact ⟨y, hy, by rw [ed]; exact UB.of_not fun _ _ _ h => by cases h⟩
    · exact ⟨y, hy, by rw [hk y hy e]; exact UB.refl _⟩
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w (fun _ _ hb' => Or.inl hb') u
  have ksk : L.ksb s' = L.ksb s := w.1
  obtain ⟨hStZ, hFr, hCz⟩ := StZ.devRst hH hO B.sys.stz B.sys.fr B.sys.cz hx hc hnd hd
  rw [hs'] at hStZ hFr hCz
  have e0 : capA st s' x = .Untyped p sb 0#u64 true ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := ⟨ed, hk⟩
  have hP : ∀ {P : capability.Cap → Prop}, P (.Untyped p sb 0#u64 true) → CapInv st P OS s → CapInv st P OS s' :=
    fun hp h => CapInv.ins h hp e0.1 e0.2
  have hur : UtCP H (.Untyped p sb 0#u64 true) := by
    have h := B.sys.ur x hx
    rw [hc] at h
    intro p' sb' fi' dev' e
    injection e with e1 e2 e3 e4
    subst e1 e2 e4
    exact ⟨(h p sb fi true rfl).1, fun h => by cases h⟩
  have xB : x ∉ BufS H.tcbs := fun h => by
    have := B.bh x hx h
    rw [hc] at this
    rcases this with g | ⟨_, _, _, _, _, _, _, g⟩ <;> cases g
  have bi : BufInv st H OS s' := fun y hy => by
    by_cases e : y = x
    · subst e; rw [ed]; exact ⟨⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩, fun h => absurd h xB⟩
    · rw [hk y hy e]; exact BufInv.of B.cn B.bh y hy
  have ep' : EptSlot st H OS s' := fun y hy hE => by
    by_cases e : y = x
    · subst e
      have h := B.ep y hy hE
      rw [hc] at h
      rcases h with g | ⟨_, _, _, _, _, g⟩ <;> cases g
    · rw [hk y hy e]; exact B.ep y hy hE
  have al : NamesKept st OS s s' := NamesKept.of_alike fun z hzO _ => ⟨z, hzO, by
    by_cases e : z = x
    · subst e; rw [ed, hc]; exact ⟨⟨fun h => h, fun h => h⟩, fun _ => ⟨rfl, rfl⟩⟩
    · rw [hk z hzO e]; exact AlikeA.refl _⟩
  refine ⟨⟨⟨hStZ, hFr, hCz, hP hur B.sys.ur⟩, B.ln.ag g al, vr', ly', bi.cn, bi.bh,
    (hP ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩ B.ci).idleMv g.idle (g.idleSc q.idleT), hP (fun _ _ h => by cases h) B.sc, CtOff.ks ksk (hP (CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) B.ct),
    FrOff.ks ksk (hP (FrOffP.of_nf fun _ _ _ _ _ _ _ h => by cases h) B.fo), ep', B.ipc.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy)⟩, y',
    (blk_of_capw hb.blk w fun _ h => h).1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **The reset of a used childless device untyped** (module docstring). -/
theorem utReset_devA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi x : U64} {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi true))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (hxc : cslotAddrA cte = x)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) true sb.val σ').1)
    (hfi0 : fi ≠ 0#u64) :
    ∃ s2 σ2, untyped.reset_untyped st ar s a x = ok (core.result.Result.Ok (), s2, a) ∧
      (.ok (), σ2) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2
        (dropMA (utDA p sb.val) m) ∧
      SymL st H Z.Cs s2 ∧ capA st s2 x = .Untyped p sb 0#u64 true ∧ UtKeepCurA σ σ2 := by
  have hsal := J.bufAl
  have dO := J.devUtOff
  have hcx : capA st s x = .Untyped p sb fi true := okinj ((capA_eq s x).symm.trans hcap)
  have hx : x ∈ OS := P.src
  have hH := J.sys.ent.heap
  have hO := J.sys.ent.os
  obtain ⟨hpal, h47, -⟩ := J.sys.sysl.sys.ur.utv J.sys.sysl.sys.stz.1.1 hx hcx
  have h4 : 4 ≤ sb.val := J.sys.sysl.sys.ur.ge4 hx hcx
  have hsb : sb.val < 64 := by omega
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) p.bv.isLt
  have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
  have hwf : SpNoOvA p sb.val := by
    obtain ⟨ac, -, hr⟩ := ut_absRelA J.j.1.st hab
    have h := hr.1
    rw [hxc, show capAtA (L.mem s) x = capA st s x from rfl, hcx] at h
    exact h
  have hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64 := ut_spNoOvA hsb hwf
  have hD : ∀ z : U64, specPtr z ∈ utDA p sb.val ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val :=
    utD_memA hsb hpfit hsp
  -- the drop
  obtain ⟨-, -, -, -, eO, -, -, -, -⟩ := utDrop_devIdA J hx hcx hsb hpfit hsp
  have G := utDropG_devA J Dp P hcap he othT othC hn
  obtain ⟨J1, -⟩ := utDrop_devA J Dp P hcap he symL othT othC hn
  have hslots : ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val := by
    intro y hy
    have h : y ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by rw [eO]; exact hy
    exact h.2
  -- spec `delete_objects`
  have eσ : utDelStA (specPtr p) sb.val σ =
      withUmA (detype (utDA p sb.val) σ) (utUm0A (utDA p sb.val) σ) := utDelStA_withUmA hsb hsp σ
  have J2 := utZeroSpec_stageA J1 (utDA p sb.val) (utUm0A (utDA p sb.val) σ) (fun w => rfl)
    (fun t ht y b sbf hk hb => by
      change (if specPtr t ∈ utDA p sb.val then none else σ.kheap (specPtr t)) = some (.tcb y) at hk
      split at hk
      · cases hk
      rename_i kt
      have R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi true :=
        UtDecP.of_live Dp J.sys.sysl.sys P hcap J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
      have hRin : RegionIn H p.val (p.val + 2 ^ sb.val) := fun q k hq hm => by
        refine absurd ?_ (utDev_heapOffA dO hx hcx q (by rw [hq]; simp))
        unfold RegionD
        rw [hq]
        exact hm
      exact utSbufG_keptA J R hcx hRin he hsal t ht kt y b sbf hk hb)
  rw [← eσ] at J2
  generalize hσ1 : utDelStA (specPtr p) sb.val σ = σ1 at J2
  have C : UtClrA st Z H s p.val (p.val + 2 ^ sb.val) :=
    ⟨fun q bytes h => dO.obj x hx p sb fi hcx q bytes h, (dO.ks x hx p sb fi hcx).1, (dO.ks x hx p sb fi hcx).2⟩
  have hheap : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ1.kheap (specPtr q) = none := by
    intro q h1 h2
    rw [← hσ1, eσ]
    show (if specPtr q ∈ utDA p sb.val then none else σ.kheap (specPtr q)) = none
    rw [ite_eq_left ((hD q).2 ⟨h1, h2⟩)]
  have hlink : ∀ a' c', σ1.cdt a' = some c' → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q ∧ c'.1 ≠ specPtr q := by
    intro a' c' h q h1 h2
    rw [← hσ1, eσ] at h
    have g := G.cdt a' c' h
    have mq := (hD q).2 ⟨h1, h2⟩
    exact ⟨fun e => g.1 (e ▸ mq), fun e => g.2 (e ▸ mq)⟩
  have horig : ∀ a', σ1.isOriginalCap a' = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q := by
    intro a' h q h1 h2 e
    obtain ⟨qa, ha, hk⟩ := J2.origLive a' h
    have off : specPtr qa ∉ utDA p sb.val := by
      intro hd
      have h3 := (hD qa).1 hd
      rcases hk with hk | ⟨hk, -⟩
      · have := dO.obj x hx p sb fi hcx qa _ (Or.inr (Or.inr (Or.inl ⟨_, hk, rfl⟩)))
        simp only [ObjKindA.size] at this
        have := Nat.two_pow_pos (a'.2.length + 5)
        omega
      · have := dO.obj x hx p sb fi hcx qa _ (Or.inr (Or.inr (Or.inl ⟨_, hk, rfl⟩)))
        simp only [ObjKindA.size] at this
        omega
    exact off (by rw [← ha, e]; exact (hD q).2 ⟨h1, h2⟩)
  have hz : ∀ w : Word, p.val ≤ (fl4Ptr w).val → (fl4Ptr w).val < p.val + 2 ^ sb.val →
      σ1.machineState.underlyingMemory w = 0 := by
    intro w h1 h2
    rw [← hσ1, eσ]
    show (if w ∈ utDA p sb.val then (0 : Word8) else σ.machineState.underlyingMemory w) = 0
    have mw : specPtr (fl4Ptr w) ∈ utDA p sb.val := (hD _).2 ⟨h1, h2⟩
    rw [specPtr_fl4Ptr] at mw
    rw [ite_eq_left mw]
  -- the FL4 write
  have hEnc : CapRt.EncWf (.Untyped p sb 0#u64 true) := by
    have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
    have e' : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Untyped p sb fi true := hcx
    rw [e'] at w; exact w
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have hset : obj.Slot.set_cap st x s (.Untyped p sb 0#u64 true) = ok (L.wr (L.wr s x w0) (wa x 8#u64) w1) :=
    set_cap_eq hen
  have hcapw : WritesIn st s (L.wr (L.wr s x w0) (wa x 8#u64) w1) (W7.CapW H.tcbs H.omega H.frame) := by
    have := W7.obj.Slot.set_cap.capw (st := st) (s := s) (c := .Untyped p sb 0#u64 true) (hO.slot x hx)
    rw [hset, WP.spec_ok] at this
    exact this
  have hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x := fun G par h y =>
    cdt.ensure_no_children.noDesc hO h hx hcx (J.sys.sysl.sys.stz.1.2.1 x hx (by rw [hcx]; rfl)) he y
  have hsys := SysL.devRstA hH hO J.sys.ent.bxi J.sys.sysl symL hx hcx hnd hd hcapw
  have hcx2 : capA st (L.wr (L.wr s x w0) (wa x 8#u64) w1) x = .Untyped p sb 0#u64 true := capA_wr2_self hO hx hd
  have e0 : (0#u64 : U64).val = 0 := rfl
  have P' : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x := P
  obtain ⟨σ2, hsc, J3, Y3, -, -, -, hc2, -, hstep, -⟩ := utChunk_coreA (c := p) (off := 0#u64) (len := 0#u64) J2 (p := p)
    (sb := sb) (i := fi) (x := x) C P' Dp.run hcx he cte hq hth hxc hslots (by rw [e0]; omega)
    (by rw [e0]; omega) hheap hlink horig hz s (L.wr (L.wr s x w0) (wa x 8#u64) w1) (WritesIn.refl _ _) hset hcapw.1 hcapw.2.1
    (fun y hy ne => capA_wr2_other hO hx hy ne) (set_cap_links hO hx) hcx2 hsys
  have hkeep : UtKeepCurA σ σ2 := by
    have hm : σ2.machineState = σ1.machineState := ut_setCap_msA hsc
    rw [← hσ1] at hstep
    exact UtKeepCurA.ofDelStep (pu := specPtr p) (sz := sb.val) hstep
      (by rw [hm, ← hσ1]; exact utDelStA_lastA _ _ σ) J3.sinv.curTcb J3.sinv.curSc
  refine ⟨_, σ2, ut_reset_devA ar hcx hfi0 hset, ?_, J3, Y3, hc2, hkeep⟩
  -- the spec
  obtain ⟨ac, hg, hr⟩ := J.j.1.st.getAbsA hab
  have eac : ac = .untypedCap true (specPtr p) sb.val fi.val := by
    have h := hr.2
    rw [hxc, show capAtA (L.mem s) x = capA st s x from rfl, hcx] at h
    exact (show absCapA (.Untyped p sb fi true) = ac from h).symm
  rw [eac] at hg
  have hal8 : (specPtr p).toNat % 8 = 0 := by
    have := specPtr_mod p (n := 3) (by omega)
    have h8 : 8 ∣ 2 ^ sb.val := by
      have : 2 ^ 3 ∣ 2 ^ sb.val := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have hp8 : p.val % 8 = 0 := Nat.mod_eq_zero_of_dvd (h8.trans (Nat.dvd_of_mod_eq_zero hpal))
    simpa [show 2 ^ 3 = 8 by decide, hp8] using this
  have hDl := ut_delete_exA (sz := sb.val) hal8 (by omega) hsb hsp σ
  rw [hσ1] at hDl
  refine ut_reset_small_memA (σD := σ1) (σC := σ1) (σS := σ2) (dev := true) (pu := specPtr p) (sz := sb.val)
    (fi := fi.val) hg ?_ (Or.inl rfl) hDl ?_ hsc (hPost σ2)
  · intro h
    exact hfi0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  · unfold Fl4Spec.NonDet.unless
    simp only [↓reduceIte]
    exact rfl

end

end

end Fl4ProofsA64.P3
