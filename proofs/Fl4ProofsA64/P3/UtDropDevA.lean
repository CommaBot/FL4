/-
P3 (aarch64, A64-P3 Untyped; lead 10:53:55Z item 1): **the drop of a childless device untyped.**

A device untyped's reset runs the spec's `delete_objects` over its region while FL4 only zeroes the free index.
By the record's `devUtOff` (D1b-4) nothing the record relates lies in the region, so the record is unchanged on `Z`, `H`
and `OS` and holds after the spec's detype:

* `utDropG_devA`: the generic drop bundle `UtDropG` at a childless device untyped.
* `utDrop_devIdA`: dropping the region changes none of `Z.th`, the object sets, `H` and `OS`.
* **`utDrop_devA`**: `JStage3A` and `SymL` at `(Z, H, OS)` with the spec state `detype D σ`.

Named premises:
* [J] `symL`: A64 P1's `SymL`.
* [S] `othT`, `othC`: another core's current thread and current SC are not in the region. (They also follow from
  `devOff`; kept in the RAM drop's shape.)
-/
import Fl4ProofsA64.P3.UtRec6A
import Fl4ProofsA64.P3.UtDropCA
import Fl4ProofsA64.P1.MdbRtBlk
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {p sb fi : U64}

/-- No heap object meets a childless device untyped's region. -/
theorem utDev_heapOffA (dO : DevUtOffA st Z H OS ia ie s) {x : U64} (hx : x ∈ OS)
    (hcx : capA st s x = .Untyped p sb fi true) :
    ∀ q, H q ≠ none → ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := by
  intro q hq hd
  cases hk : H q with
  | none => exact hq hk
  | some k =>
    have o := dO.obj x hx p sb fi hcx q _ (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))
    have h1 : 0 < 2 ^ k.bits := Nat.two_pow_pos _
    have h2 : 0 < 2 ^ sb.val := Nat.two_pow_pos _
    unfold RegionD MeetsR at hd
    rw [hk] at hd
    simp only [Option.elim] at hd
    omega

/-- **`UtDropG` at a childless device untyped.** -/
theorem utDropG_devA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi true))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) :
    UtDropG st (utDA p sb.val) Z H OS Ac N E Rp Bf stack nA s σ m p sb fi := by
  have dO := J.devUtOff
  have hcx : capA st s x = .Untyped p sb fi true := okinj ((capA_eq s x).symm.trans hcap)
  have R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi true :=
    UtDecP.of_live Dp J.sys.sysl.sys P hcap J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  have off := utDev_heapOffA dO R.src hcx
  have hcpu : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have hcsc : L.cscW s ∈ H.scs := by
    rw [J.scs]
    exact J.j.1.cscC _ hcpu
  have DK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Z.Cs s :=
    DropOK.ofNo R.heap J.sys.sysl.ly.h0 off J.sq.curT hcsc
  have hRin : RegionIn H p.val (p.val + 2 ^ sb.val) := fun q k hq hm => by
    refine absurd ?_ (off q (by rw [hq]; simp))
    unfold RegionD
    rw [hq]
    exact hm
  exact utDropG_of J R hcx he DK hRin (dO.ks x R.src p sb fi hcx).2 (dO.idle x R.src p sb fi hcx) Dp.act
    othT othC hn

/-- **Dropping a childless device untyped's region changes nothing the record keeps**: the typed heap, the object
sets, `H` and `OS`. -/
theorem utDrop_devIdA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {x : U64} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p sb fi true)
    (hsb : sb.val < 64) (hp : p.val + 2 ^ sb.val ≤ 2 ^ 64) (hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64) :
    dropZA (utDA p sb.val) Z = Z ∧ dropHA (utDA p sb.val) H = H ∧ dropSetA (utDA p sb.val) OS = OS ∧
      H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = H ∧ OffR p.val (p.val + 2 ^ sb.val) OS = OS ∧
      dropSetA (utDA p sb.val) N = N ∧ dropSetA (utDA p sb.val) E = E ∧ dropSetA (utDA p sb.val) Rp = Rp ∧
      dropSetA (utDA p sb.val) Pp = Pp := by
  have dO := J.devUtOff
  have joint : ∀ (q : U64) (bytes : Nat), 0 < bytes → JointObjectA Z H q bytes → specPtr q ∉ utDA p sb.val := by
    intro q bytes h0 hj hd
    have h1 := (utD_memA hsb hp hsp q).1 hd
    have o := dO.obj x hx p sb fi hcx q bytes hj
    omega
  have inH : ∀ q k, H q = some k → specPtr q ∉ utDA p sb.val := fun q k h =>
    joint q _ (Nat.two_pow_pos _) (Or.inr (Or.inr (Or.inr ⟨k, h, rfl⟩)))
  have set : ∀ X : Set U64, (∀ q ∈ X, specPtr q ∉ utDA p sb.val) → dropSetA (utDA p sb.val) X = X := fun X h =>
    Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, h q hq⟩⟩
  have fn : ∀ {β : Type} (f : U64 → Option β), (∀ q, f q ≠ none → specPtr q ∉ utDA p sb.val) →
      (fun q => if specPtr q ∈ utDA p sb.val then none else f q) = f := by
    intro β f h
    funext q
    by_cases hd : specPtr q ∈ utDA p sb.val
    · rw [ite_eq_left hd]
      by_contra hne
      exact h q (Ne.symm hne) hd
    · rw [ite_eq_right hd]
  have page : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.S1 ∨ q ∈ Z.T2 ∨ q ∈ Z.V → specPtr q ∉ utDA p sb.val := by
    intro q h
    refine joint q 4096 (by omega) (Or.inl ⟨rfl, ?_⟩)
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have root : ∀ q, q ∈ Z.X ∨ q ∈ Z.Y → specPtr q ∉ utDA p sb.val := fun q h =>
    joint q 8192 (by omega) (Or.inr (Or.inl ⟨rfl, h⟩))
  have eth : dropThA (utDA p sb.val) Z.th = Z.th := fn Z.th fun q h => by
    cases hk : Z.th q with
    | none => exact absurd hk h
    | some k =>
      refine joint q k.size ?_ (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩)))
      cases k with
      | cnode r => exact Nat.two_pow_pos _
      | tcb => exact (by decide : (0 : Nat) < 4096)
      | other z => exact J.thPos q z hk
  have eT : dropSetA (utDA p sb.val) Z.T = Z.T := set _ fun q h => by
    rw [← J.tcbs] at h
    exact inH q _ h
  have eC : dropSetA (utDA p sb.val) Z.C = Z.C := set _ fun q h => by
    rw [← J.scs] at h
    obtain ⟨z, hz⟩ := h
    exact inH q _ hz
  have eH : dropHA (utDA p sb.val) H = H := fn H fun q h => by
    cases hk : H q with
    | none => exact absurd hk h
    | some k => exact inH q k hk
  have off := utDev_heapOffA (H := H) dO hx hcx
  have eHd : H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = H := by
    funext q
    unfold Heap.drop
    cases hq : H q with
    | none => split_ifs <;> rfl
    | some k => rw [ite_eq_right (off q (by rw [hq]; simp))]
  have SP : ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val := by
    intro y hy
    obtain ⟨Pt, Ub7, vr, pool, armc, capc, vcc, frd, hic, sched, apart, frub, alub, vcub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2,
      kt, ktab, hkl⟩ := J.j7
    obtain ⟨-, q, k, hq, h1, h2, -, -⟩ := armc.case.slot y hy
    have o := dO.obj x hx p sb fi hcx q _ (Or.inr (Or.inr (Or.inr ⟨k, hq, rfl⟩)))
    have := Nat.two_pow_pos sb.val
    omega
  have eO : OffR p.val (p.val + 2 ^ sb.val) OS = OS :=
    Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, SP y h⟩⟩
  have eOS : dropSetA (utDA p sb.val) OS = OS := set _ fun y hy hd => by
    have := (utD_memA hsb hp hsp y).1 hd
    rcases SP y hy with g | g <;> omega
  refine ⟨?_, eH, eOS, eHd, eO, set _ fun q h => inH q _ (J.utIpc.ntfn q h), set _ fun q h => inH q _ (J.utIpc.ep q h),
    set _ fun q h => inH q _ (J.utIpc.reply q h), ?_⟩
  · unfold dropZA
    rw [eth, eT, eC, set Z.V fun q h => page q (Or.inr (Or.inr (Or.inr h))), set Z.X fun q h => root q (Or.inl h),
      set Z.Y fun q h => root q (Or.inr h), set Z.Pp fun q h => page q (Or.inl h),
      set Z.S1 fun q h => page q (Or.inr (Or.inl h)), set Z.T2 fun q h => page q (Or.inr (Or.inr (Or.inl h)))]
  · exact set _ fun q h => page q (Or.inl (J.pp ▸ h))

/-- **The drop of a childless device untyped** (module docstring): the record is unchanged on `Z`, `H`, `OS` and
holds after the spec's detype. -/
theorem utDrop_devA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (h6 : UtRec6A st ar nA) (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi true))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp (dropBfA (utDA p sb.val) Bf) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a (detype (utDA p sb.val) σ) (dropMA (utDA p sb.val) m) ∧
      SymL st H Z.Cs s := by
  have dO := J.devUtOff
  have hcx : capA st s x = .Untyped p sb fi true := okinj ((capA_eq s x).symm.trans hcap)
  have C := utDropG_devA J Dp P hcap he othT othC hn
  have R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi true :=
    UtDecP.of_live Dp J.sys.sysl.sys P hcap J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  obtain ⟨hal, h47, -⟩ := R.utv
  have hsb : sb.val < 64 := by omega
  have hp : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hal (by omega) p.bv.isLt
  obtain ⟨sl, habs, esl⟩ := IsSlotA.absA J.j.1.place (show IsSlotA Z.th x by
    by_contra h
    rw [J.j5.2.2 x R.src h] at hcx
    cases hcx)
  have hwf : SpNoOvA p sb.val := by
    obtain ⟨ac, -, hr⟩ := ut_absRelA J.j.1.st habs
    have e : capAtA (L.mem s) (cslotAddrA sl) = capA st s x := by rw [esl]; rfl
    have h1 := hr.1
    rw [e, hcx] at h1
    exact h1
  have hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64 := ut_spNoOvA hsb hwf
  obtain ⟨eZ, eH, eOS, eHd, eO, eN, eE, eRp, ePp⟩ := utDrop_devIdA J R.src hcx hsb hp hsp
  have hsys : SysL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Z.Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s ∧
      SymL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Z.Cs s := by
    rw [eHd, eO]
    exact ⟨J.sys.sysl, symL⟩
  have top := utDrop_genA J C hsys h6
  rw [eZ, eH, eOS, eN, eE, eRp, ePp] at top
  exact top

end

end

end Fl4ProofsA64.P3
