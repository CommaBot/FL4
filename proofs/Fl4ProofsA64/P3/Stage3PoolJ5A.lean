/-
P3 (aarch64, Stage 5, line pool, group J5): **J5's MDB facts across `ARMASIDControlMakePool`** (`Stage3J5A`'s `J5A` at the
grown ghost `insG parent dest G` / `insParA par parent dest true`).

A64 P1 has no `MdbInvA` after MakePool (`J5A.insGenA` needs `Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA src`, false for Untyped→AsidPool). The perform
tail is a single-object Retype of the whole 4 KiB untyped: the parent `Untyped frame 12 4096` is full and childless and the new
`AsidPool frame base` names its region exactly, so the Retype window facts (`UtJ5LoopA`) are replaced by two region lemmas.

* **`poolOvA`**: against the pool cap `c` (same region as the source `u`) an old cap reads as against `u` (`hsr_left`), and `c`
  is in no region of an old cap that is no ancestor of `u` (`hdest_after`, `hdest_ca`); from `UtInvA.drange/inc/anc/reg`
  and `u` childless.
* **`poolJ5_insA`**: `cdt.insert_with_cap (AsidPool ..)` builds P1's `FreshChildCtxA` (`rv = fb = false`) and gives `MdbInvA` and
  `IrqRunA` at the grown ghost.
* **`poolJ5_keepA` / `poolJ5_keepEqA`**: `MdbInvA ∧ IrqRunA` across a step that keeps the chain words (the first lets the source
  untyped's free index change: `set_cap parent` + `clear_free`).
* **`poolJ5_handlersA`**: `HandlersActiveA` at the grown ghost from the old one, the caps and the IRQ state words.
* **`poolJ5_outA`**: `J5A` of the grown record from the three chain facts and the old `J5A`.

Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.UtJ5LoopA
import Fl4ProofsA64.P3.Stage3CnInsA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P1.MdbPoolI
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- A triple and a conditional triple of one program give the first with the conditional postcondition. -/
theorem spec_and_impA {α : Type _} {x : Result α} {A B : α → Prop} {P : Prop} (h : x ⦃ r => A r ⦄)
    (h2 : P → x ⦃ r => B r ⦄) : x ⦃ r => A r ∧ (P → B r) ⦄ := by
  by_cases hp : P
  · exact WP.spec_mono (WP.spec_and h (h2 hp)) fun r ⟨a, b⟩ => ⟨a, fun _ => b⟩
  · exact WP.spec_mono h fun r a => ⟨a, fun hp' => absurd hp' hp⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

/-- **The pool cap's region is its source untyped's.** -/
theorem poolRegA (frame base : U64) :
    baseA (.AsidPool frame base) = baseA (.Untyped frame 12#u64 4096#u64 false) ∧
    topA (.AsidPool frame base) = topA (.Untyped frame 12#u64 4096#u64 false) :=
  ⟨by unfold baseA; rw [ptrA_ap, ptrA_ut],
    by unfold topA; rw [ptrA_ap, ptrA_ut, sizeA_ap, sizeA_ut]; simp [fl4_abi.consts.bits.ASID_POOL]⟩

/-- **An old cap against a cap `c` of the childless source `src`'s region** (module docstring). -/
theorem poolOvA {par : U64 → Option U64} {s : S} (hU : UtInvA st OS par s) {src a : U64} (hsrc : src ∈ OS) (ha : a ∈ OS)
    {p sb fi : U64} {dv : Bool} (hcs : capA st s src = .Untyped p sb fi dv) (hut : ∀ y, ¬ Mdb.Desc par y src)
    (hne : a ≠ src) {c : capability.Cap} (hcp : physA c = true) (hb : baseA c = baseA (capA st s src))
    (ht : topA c = topA (capA st s src)) :
    sraA (capA st s a) c = sraA (capA st s a) (capA st s src) ∧
      (¬ Mdb.Desc par src a → sraA c (capA st s a) = false) := by
  have hps : physA (capA st s src) = true := by rw [hcs]; exact physA_ut _ _ _ _
  have rs := hU.reg src hsrc hps
  refine ⟨?_, fun hnd => ?_⟩
  · by_cases hp : physA (capA st s a) = true
    swap
    · have f : ∀ b, physA b = true → sraA (capA st s a) b = false := fun b hb => by
        cases e : sraA (capA st s a) b
        · rfl
        · exact absurd ((utJ5_sraPhysA e).trans hb) hp
      rw [f c hcp, f _ hps]
    have ra := hU.reg a ha hp
    by_cases dj : DisjA (capA st s a) (capA st s src)
    · have f : ∀ b, physA b = true → baseA b = baseA (capA st s src) → topA b = topA (capA st s src) →
          sraA (capA st s a) b = false := fun b hb hbb htb => by
        cases e : sraA (capA st s a) b
        · rfl
        · exfalso
          have m := utJ5_sraMeetA e hb
          unfold DisjA at dj
          rcases m with m | m <;> omega
      rw [f c hcp hb ht, f _ hps rfl rfl]
    · rcases hU.drange src hsrc p sb fi dv hcs a ha hne hp dj with d | d
      · exact absurd d (hut a)
      · have ut : isUtA (capA st s a) = true := hU.anc a src d (by rw [hcs]; rfl)
        obtain ⟨q, qb, qi, qd, e⟩ : ∃ q qb qi qd, capA st s a = .Untyped q qb qi qd := by
          revert ut; cases capA st s a <;> simp [isUtA]
        obtain ⟨-, i1, i2⟩ := hU.inc a ha q qb qi qd e src d
        have fib := hU.fib a ha q qb qi qd e
        have ra' := ra; rw [e] at ra'
        obtain ⟨r1, r2, -⟩ := ut_rangeA (capA_ut_b e) ra'
        have f1 : sraA (.Untyped q qb qi qd) c = true := utJ5_sraUtOfA hcp (by omega) (by omega) (by omega)
        have f2 : sraA (.Untyped q qb qi qd) (capA st s src) = true :=
          utJ5_sraUtOfA hps (by omega) (by omega) (by omega)
        rw [e, f1, f2]
  · cases e : sraA c (capA st s a)
    · rfl
    · exfalso
      have hpa : physA (capA st s a) = true := (utJ5_sraPhysA e).symm.trans hcp
      have ra := hU.reg a ha hpa
      have m := utJ5_sraMeetA e hpa
      have dj : ¬ DisjA (capA st s a) (capA st s src) := by unfold DisjA; rcases m with m | m <;> omega
      rcases hU.drange src hsrc p sb fi dv hcs a ha hne hpa dj with d | d
      · exact hut a d
      · exact hnd d

set_option maxHeartbeats 4000000 in
/-- **`insert_with_cap` of the pool cap under the full childless source keeps `MdbInvA` and `IrqRunA`** (module docstring). -/
theorem poolJ5_insA (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hT : TreeA st OS G par s) (hI : MdbInvA st G par s) (hR : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s) {src dest frame base : U64}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hcs : capA st s src = .Untyped frame 12#u64 4096#u64 false)
    (hcd : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest) (hw : CapRt.EncWf (.AsidPool frame base))
    (hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s src = true) (hut : ∀ y, ¬ Mdb.Desc par y src) :
    cdt.insert_with_cap st s (.AsidPool frame base) (capA st s src) src dest ⦃ s' =>
      MdbInvA st (insG src dest G) (insParA par src dest true) s' ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (insG src dest G) s' ∧
      (∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y) ∧ capA st s' dest = .AsidPool frame base ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hs0 : capA st s src ≠ .Null := by rw [hcs]; intro h; cases h
  have hsG : src ∈ G.flatten := (hT.lk.members _).2 ⟨hsrc, hs0⟩
  have dG : dest ∉ G.flatten := fun hm => ((hT.lk.members _).1 hm).2 hcd
  have hsd : src ≠ dest := fun e => dG (e ▸ hsG)
  have hN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS := fun h => inOS _ (F.nxm _ hsG h)
  have hnf0 : ¬ FullCondA (capA st s src) (.AsidPool frame base) := by
    rw [hcs]; unfold FullCondA; simp
  have hps : physA (capA st s src) = true := by rw [hcs]; exact physA_ut _ _ _ _
  have rs := hT.ut.reg src hsrc hps
  obtain ⟨rb, rt⟩ := poolRegA frame base
  have rb' : baseA (.AsidPool frame base) = baseA (capA st s src) := by rw [hcs]; exact rb
  have rt' : topA (.AsidPool frame base) = topA (capA st s src) := by rw [hcs]; exact rt
  have rsU : baseA (.Untyped frame 12#u64 4096#u64 false) ≤ topA (.Untyped frame 12#u64 4096#u64 false) := by
    have := rs; rwa [hcs] at this
  have h1 : sraA (.Untyped frame 12#u64 4096#u64 false) (.AsidPool frame base) = true :=
    utJ5_sraUtOfA (physA_ap frame base) (by rw [rb]; unfold baseA; rw [ptrA_ut]) rt.le (by rw [rb, rt]; exact rsU)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.lr hO (LR.self s) hsrc hd hsd hdc rfl hs0 hw hN)
    (insWC_walkA hO hsrc hd hsd rfl hw hN)) (insWC_bitsA hO hsrc hd hsd rfl hw hN)) ?_
  rintro s' ⟨⟨⟨hL, ed, -, -, ek, -⟩, -, -, -, hnf⟩, hbk, hrd, hfd⟩
  have hkAll : ∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y := fun y hy hyd => by
    by_cases hys : y = src
    · subst hys; exact hnf hnf0
    · exact ek y hy hys hyd
  have capK : ∀ a ∈ G.flatten, capA st s' a = capA st s a := fun a ha => hkAll a (inOS a ha) (fun e => dG (e ▸ ha))
  have nm : ∀ ch ∈ G, ∀ A B : List U64, ch = A ++ src :: B → ∀ v ∈ B, srMA st s' dest v = false := by
    intro ch hch A B e v hv
    obtain ⟨vs, va⟩ := utJ5_afterNotAncA hT.tree hch e hv
    have vm : v ∈ G.flatten := List.mem_flatten.2 ⟨ch, hch, by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩
    unfold srMA
    rw [ed, capK v vm]
    exact (poolOvA hT.ut hsrc (inOS v vm) hcs hut vs (physA_ap frame base) rb' rt').2 va
  have C : FreshChildCtxA st OS G par s s' src dest (.AsidPool frame base) (capA st s src) false false :=
    { hM := hT.lk, hOk := hT.tree, hI := hI, hsrc := hsG, hdest := dG, hsrc_rev := hrev
      hsrc_nb := by rw [hcs]; rfl, hsh1 := rfl, hbd1 := rfl, hc_nb := rfl
      hc_ut := fun h => by simp [isUtA] at h
      hc_self := fun _ => by apply sraA_of_eq; simp [objects.same_region_as]
      hc_in_src := by rw [hcs]; exact h1
      hsr_left := fun a ha => by
        unfold srMA
        by_cases e : a = src
        · subst e
          rw [hcs, h1]
          exact (sraA_self h1 4096#u64 false).symm
        · exact (poolOvA hT.ut hsrc (inOS a ha) hcs hut e (physA_ap frame base) rb' rt').1
      hanc_nb := fun a ha d => by
        have ut : isUtA (capA st s a) = true := hT.ut.anc a src d (by rw [hcs]; rfl)
        revert ut; cases capA st s a <;> simp [isUtA, isBadgedA]
      hdest_after := fun _ => by simp [isPFA]
      hdest_ca := fun ch hch A B e => by
        have ca : ∀ l : List U64, (∀ v ∈ l, v ∈ B) → Mdb.CA (srFA st s') dest l := by
          intro l
          induction l with
          | nil => intro _; trivial
          | cons v l ih =>
            intro sub
            refine ⟨fun h0 x hx => ?_, ih fun y hy => sub y (List.mem_cons_of_mem _ hy)⟩
            have n1 := nm ch hch A B e v (sub v List.mem_cons_self)
            have n2 := nm ch hch A B e x (sub x (List.mem_cons_of_mem _ hx))
            unfold srFA at h0 ⊢
            rw [n1] at h0
            rw [n2]
            exact h0
        exact ca B fun _ h => h
      hnext := fun a ha => by
        have aOS : a ∈ OS := ha.elim (fun e => e ▸ hd) (inOS a)
        rw [show NxA st s' a = _ from (hL a aOS).2]
        by_cases ad : a = dest
        · subst ad; simp [hsd.symm]
        · simp [ad]
      hcap := fun a ha => by
        by_cases ad : a = dest
        · subst ad; simp [ed]
        · have am := ha.resolve_left ad
          rw [ite_eq_right ad, capK a am]
          by_cases asr : a = src
          · rw [ite_eq_left asr, asr]
          · rw [ite_eq_right asr]
      hrev := fun a ha => by
        by_cases ad : a = dest
        · subst ad; rw [ite_eq_left rfl, hrd]; rfl
        · rw [ite_eq_right ad, (hbk a (ha.elim (fun e => absurd e ad) (inOS a)) ad).1]
      hfb := fun a ha => by
        by_cases ad : a = dest
        · subst ad; rw [ite_eq_left rfl, hfd]; rfl
        · rw [ite_eq_right ad, (hbk a (ha.elim (fun e => absurd e ad) (inOS a)) ad).2] }
  refine ⟨C.inv, ?_, hkAll, ed⟩
  exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ins hR hT.lk.nodup hsG dG (fun y hy i => by rw [capK y hy])
    (fun i h => by rw [ed] at h; cases h) (fun i h => by rw [hcs] at h; cases h)

/-- **`MdbInvA ∧ IrqRunA` across a step that keeps the chain words** (the cap shapes and badges, the `+24` words (next, flags)
and the IRQ handler caps of every member). -/
theorem poolJ5_keepCoreA {G : List (List U64)} {par : U64 → Option U64} {s s' : S} (hM : MdbLk st OS G s)
    (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s) (hR : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s)
    (hsh : ∀ x ∈ G.flatten, Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s' x) = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s x))
    (hbd : ∀ x ∈ G.flatten, badgeA (capA st s' x) = badgeA (capA st s x))
    (hirq : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i)
    (h24 : ∀ y ∈ G.flatten, L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) :
    MdbInvA st G par s' ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s' :=
  ⟨MdbInvA.recap_alike hM hOk hI hsh hbd (fun y hy => by unfold NxA; rw [h24 y hy])
    (fun y hy => revA_congr (h24 y hy)) (fun y hy => fbA_congr (h24 y hy)), hR.keepIrq hirq⟩

/-- **`MdbInvA ∧ IrqRunA` from `s` to `s3`** (`set_cap parent` + `clear_free`: every member but the source keeps its cap, the
source stays an `Untyped` with a new free index). -/
theorem poolJ5_keepA {G : List (List U64)} {par : U64 → Option U64} {s s' : S} (hM : MdbLk st OS G s)
    (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s) (hR : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s) {src p sb i i' : U64} {d d' : Bool}
    (hcap : ∀ y ∈ G.flatten, y ≠ src → capA st s' y = capA st s y)
    (hs : capA st s src = .Untyped p sb i d) (hs' : capA st s' src = .Untyped p sb i' d')
    (h24 : ∀ y ∈ G.flatten, L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) :
    MdbInvA st G par s' ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s' := by
  refine poolJ5_keepCoreA hM hOk hI hR (fun x hx => ?_) (fun x hx => ?_) (fun y hy k => ?_) h24
  · by_cases e : x = src
    · subst e; rw [hs, hs']; rfl
    · rw [hcap x hx e]
  · by_cases e : x = src
    · subst e; rw [hs, hs']; rfl
    · rw [hcap x hx e]
  · by_cases e : y = src
    · subst e; rw [hs, hs']; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rw [hcap y hy e]

/-- **`MdbInvA ∧ IrqRunA` across a step that keeps every member's cap** (`set_asid_table`). -/
theorem poolJ5_keepEqA {G : List (List U64)} {par : U64 → Option U64} {s s' : S} (hM : MdbLk st OS G s)
    (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s) (hR : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s)
    (hcap : ∀ y ∈ G.flatten, capA st s' y = capA st s y)
    (h24 : ∀ y ∈ G.flatten, L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) :
    MdbInvA st G par s' ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s' :=
  poolJ5_keepCoreA hM hOk hI hR (fun x hx => by rw [hcap x hx]) (fun x hx => by rw [hcap x hx])
    (fun y hy i => by rw [hcap y hy]) h24

/-- **`HandlersActiveA` at the grown chains**: the pool cap is no handler, the old members keep their handler caps and the IRQ
state words of the old state. -/
theorem poolJ5_handlersA {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s) {src dest frame base : U64}
    (hsrc : src ∈ G.flatten) (hk : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i → capA st s y = .IrqHandler i)
    (hd : capA st s' dest = .AsidPool frame base) (hks : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st (insG src dest G) s' :=
  h.ins_derived hsrc hk (fun i e => by rw [hd] at e; cases e) hks hst

end

section out
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`J5A` of the grown record**: the three chain facts at the grown ghost, and the old `J5A`'s slot clauses (the slots of the
spec heap are `OS'` slots, the non-slots of `OS'` hold null caps: the old ones, the parent and destination being slots). -/
theorem poolJ5_outA {Z Zn : XSetsA} {H Hn : Heap} {OS OS' : Set U64} {s s5 : S} {σ σ' : Fl4SpecA64.State Unit}
    {m m' : Fl4SpecA64.McState} (J : J5A st Z H OS s σ m) (hth : Zn.th = Z.th)
    (hc : MdbInvA st Zn.G.chains Zn.G.par s5 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Zn.G.chains s5 ∧ HandlersActiveA st Zn.G.chains s5)
    (hsub : OS' ⊆ OS) (hsl : ∀ y, IsSlotA Z.th y → y ∈ OS')
    (hcap : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s5 y = capA st s y) :
    J5A st Zn Hn OS' s5 σ' m' :=
  ⟨hc, fun y hy => by rw [hth] at hy; exact hsl y hy,
    fun y hy hn => by rw [hth] at hn; rw [hcap y (hsub hy) hn]; exact J.2.2 y (hsub hy) hn⟩

end out

end

end Fl4ProofsA64.P3
