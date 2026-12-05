/-
P3 (aarch64, Stage 5, line pool, group C): **the sys fields of the MakePool record** — the P1 end state, `J7A` over the
pool heap (`P3/Stage3PoolJ7A`) and `J5A`, assembled into `PoolAsmSysInA` and `poolRt_asmSysA`.

* `poolVsTyR`: the narrowed Stage-1 typing after the pool is made (`Tb' = Tb`, `Lv' = Lv`): the new pool is all-zero, so
  it adds no walk (`VsReach.zeroPool`); every old reachable word is kept or zeroed (`VsZ`), the table entry `oi` goes
  `0 → frame`, the others are kept.
* `poolOsok`: `OSOK` over the pool heap and the smaller slot set.
* **`poolSysEndA`**: the group theorem (`PoolSysOutA`).

Named premises: none. Hypotheses are facts the other groups / the assembler produce (`PoolJ7EndA`'s transformer `E`,
`vsz`, `core`, `j5`; `Stage3PoolJ5A` is another executor's).
-/
import Fl4ProofsA64.P3.Stage3PoolJ7A
import Fl4ProofsA64.P3.Stage3D1bA
import Fl4ProofsA64.P1.QueueUnmR
import Fl4ProofsA64.P1.S1aR2AddPool
import Fl4ProofsA64.P1.S1aR2Shrink
import Fl4ProofsA64.P3.UtApA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem poolHE_tcbs {Hd : Heap} {frame : U64}
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val) :
    (PoolH Hd frame 12).tcbs = Hd.tcbs := by
  ext q
  constructor
  · intro h
    rcases poolHE_inv h with ⟨-, e⟩ | e
    · cases e
    · exact e
  · exact fun h => poolHE_old off h

theorem poolHE_ksOff {Hd : Heap} {kb frame : U64} (h : HeapKsOff Hd kb)
    (hks : kb.val + 788736 ≤ frame.val ∨ frame.val + 2 ^ 12 ≤ kb.val) : HeapKsOff (PoolH Hd frame 12) kb := by
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
    · exact absurd rfl (hk 12)
    · exact h.1 q k hq' hk
  · rcases Heap.add_eq_some.1 hq with ⟨e, he⟩ | ⟨-, hq'⟩
    · have e' : q = frame := e
      cases he
      rw [e']
      rcases hks with g | g <;> omega
    · exact h.2 q z hq'

/-- `OSOK` over the pool heap and a smaller slot set. -/
theorem poolOsok {Hd : Heap} {frame : U64} {OS OS' : Set U64}
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val)
    (h : OSOK Hd.tcbs Hd.omega Hd.frame OS) (hs : OS' ⊆ OS) :
    OSOK (PoolH Hd frame 12).tcbs (PoolH Hd frame 12).omega (PoolH Hd frame 12).frame OS' := by
  have h' := h.mono (T' := (PoolH Hd frame 12).tcbs) (Ω' := (PoolH Hd frame 12).omega)
    (Sg' := (PoolH Hd frame 12).frame) (fun b hb => by
      rcases hb with hT | ⟨ho, hf⟩
      · left
        rw [poolHE_tcbs off]
        exact hT
      · exact Or.inr ⟨poolHE_omega ho off, fun hh => hf (poolHE_frame hh)⟩)
  exact ⟨fun x hx => h'.slot x (hs hx), fun x hx => h'.fit x (hs hx), fun x hx y hy => h'.disj x (hs hx) y (hs hy),
    fun x hx => h'.nz x (hs hx)⟩

/-- **Every placed page-table word kept or made `0`** (`VsZ` without the ASID-table words, which MakePool writes). -/
def PtZ (st : machine.Store S) [L : LawfulStore st] (Pt : Set U64) (s s' : S) : Prop :=
  ∀ b, PtW Pt b → L.mem s' b = L.mem s b ∨ L.mem s' b = 0#u64

/-- **Stage-1 reachability only shrinks along a `PtZ` step** (`VsReach.vsz` with the table words left out). -/
theorem VsReach.ptz {kb : U64} {Pp Tb Hr Pt : Set U64} {Lv : U64 → Nat} {s s' : S} (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt)
    (hH : Hr ⊆ Tb) (h : VsTyR st kb Pp Hr Tb Lv s) (z : PtZ st Pt s s') {p : U64}
    (hr : VsReach st Pp Hr Lv s' p) : VsReach st Pp Hr Lv s p := by
  induction hr with
  | hr hR => exact VsReach.hr hR
  | @root0 q o hq ho h8 hne h0 =>
    rcases z _ (ptw_mono hPp ⟨q, hq, o, ho, h8, rfl⟩) with e | e
    · rw [e] at hne h0 ⊢; exact VsReach.root0 hq ho h8 hne h0
    · exact absurd e hne
  | @root2 q o hq ho h8 h2 =>
    rcases z _ (ptw_mono hPp ⟨q, hq, o, ho, h8, rfl⟩) with e | e
    · rw [e] at h2 ⊢; exact VsReach.root2 hq ho h8 h2
    · rw [e] at h2; exact absurd h2 (by decide)
  | @step q o _ hl ho h8 h3 ih =>
    have hq : q ∈ Tb := (h.sub.reach (hr_rt hH) ih).1
    rcases z _ (ptw_mono hTb ⟨q, hq, o, ho, h8, rfl⟩) with e | e
    · rw [e] at h3 ⊢; exact VsReach.step ih hl ho h8 h3
    · rw [e] at h3; exact absurd h3 (by decide)

/-- **The narrowed Stage-1 typing after the pool is made** (module docstring). -/
theorem poolVsTyR {Pp Tb : Set U64} {Lv : U64 → Nat} {s s5 : S} {frame oi : U64}
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (ksb : L.ksb s5 = L.ksb s)
    (vsz : PtZ st (utVsPtA st Pp Tb Lv s) s s5)
    (hoi : 772352 ≤ oi.val ∧ oi.val < 773376 ∧ oi.val % 8 = 0)
    (hfree : L.mem s (wa (L.ksb s) oi) = 0#u64) (htab : L.mem s5 (wa (L.ksb s) oi) = frame) (hfz : frame ≠ 0#u64)
    (hother : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → o ≠ oi →
      L.mem s5 (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o))
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s5 (wa frame o) = 0#u64)
    (hfrPp : frame ∉ Pp) :
    VsTyR st (L.ksb s5) (PoolSet st (insert frame Pp) s5) ∅ Tb Lv s5 := by
  have pset5 : ∀ p, p ∈ PoolSet st (insert frame Pp) s5 → p ∈ insert frame Pp ∧ ∃ o : U64, 772352 ≤ o.val ∧
      o.val < 773376 ∧ o.val % 8 = 0 ∧ L.mem s5 (wa (L.ksb s) o) = p ∧ p ≠ 0#u64 := by
    intro p hp
    obtain ⟨a, o, b, c, d, e, f⟩ := hp
    rw [ksb] at e
    exact ⟨a, o, b, c, d, e, f⟩
  have toOld : ∀ p, p ∈ PoolSet st (insert frame Pp) s5 → p ≠ frame → p ∈ PoolSet st Pp s := by
    intro p hp hne
    obtain ⟨a, o, b, c, d, e, f⟩ := pset5 p hp
    have hoo : o ≠ oi := fun eq => by
      rw [eq, htab] at e
      exact hne e.symm
    exact ⟨a.resolve_left hne, o, b, c, d, by rw [← hother o b c d hoo]; exact e, f⟩
  -- the typing over the reachable tables
  have h' : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) Lv s :=
    h.sub.toRsub (Set.Subset.refl _) (Set.empty_subset _)
  have reach : ∀ t, VsReach st (PoolSet st (insert frame Pp) s5) ∅ Lv s5 t →
      VsReach st (PoolSet st Pp s) ∅ Lv s t := by
    intro t hr
    have sub : PoolSet st (insert frame Pp) s5 ⊆ insert frame (PoolSet st Pp s) := fun p hp => by
      by_cases e : p = frame
      · exact Or.inl e
      · exact Or.inr (toOld p hp e)
    have r2 : VsReach st (PoolSet st Pp s) ∅ Lv s5 t := (VsReach.zeroPool hz).1 (hr.poolMono sub)
    exact VsReach.ptz (Pt := utVsPtA st Pp Tb Lv s) (fun p hp => Or.inl hp) (fun p hp => Or.inr hp)
      (Set.empty_subset _) h' vsz r2
  rw [ksb]
  refine ⟨fun o h1 h2 h8 hne => ?_, fun p hp o ho h8 hne => ?_, fun p hp hr hl o ho h8 h3 => ?_⟩
  · -- the ASID table
    by_cases e : o = oi
    · subst e
      rw [htab] at hne ⊢
      exact ⟨Or.inl rfl, o, h1, h2, h8, by rw [ksb, htab], hne⟩
    · rw [hother o h1 h2 h8 e] at hne ⊢
      have hp := h.tbl o h1 h2 h8 hne
      obtain ⟨hpP, o', b1, b2, b3, e', hn0⟩ := hp
      have hoo : o' ≠ oi := fun eq => by
        rw [eq, hfree] at e'
        exact hn0 e'.symm
      exact ⟨Or.inr hpP, o', b1, b2, b3, by rw [ksb, hother o' b1 b2 b3 hoo]; exact e', hn0⟩
  · -- the pools
    by_cases e : p = frame
    · subst e
      exact absurd (hz o ho h8) hne
    · have hpo := toOld p hp e
      rcases vsz _ ⟨p, Or.inl hpo, o, ho, h8, rfl⟩ with e1 | e1
      · rw [e1] at hne ⊢
        exact h.pool p hpo o ho h8 hne
      · exact absurd e1 hne
  · -- the descriptors
    have r := reach p hr
    have hmem : p ∈ utVsPtA st Pp Tb Lv s := Or.inr ⟨hp, r⟩
    rcases vsz _ ⟨p, hmem, o, ho, h8, rfl⟩ with e1 | e1
    · rw [e1] at h3 ⊢
      exact h.desc p hp r hl o ho h8 h3
    · rw [e1] at h3
      exact absurd h3 (by decide)

end

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop}

/-- **The sys fields of the MakePool record** (module docstring): `PoolAsmSysInA` assembled from A64 P1's end state
(`hsys hsym hblk hpo hHE`, `E`), the dropped record `J` (post-restart) and the undropped `J7A` `J0`, then
`poolRt_asmSysA`; `j5` (`Stage3PoolJ5A`) rides along. The user words are `utUserA HE U0`. -/
theorem poolSysEndA {Z Z0 : XSetsA} {Hd H0 : Heap} {OSd OS0 OS' U0 Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {nA : U64} {s s0 s5 : S} {a : A} {σ σ0 σ' : Fl4SpecA64.State Unit} {m m0 : Fl4SpecA64.McState}
    {G' : MdbGhostA} {frame : U64} {i : U64} {D : Set Fl4SpecA64.ObjRef}
    (J : JStage3A st AR Z Hd OSd U0 Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (J0 : J7A st (J7R2A st ar nA) Z0 H0 OS0 s0 σ0 m0) (hZ : Z = dropZA D Z0)
    (Ee : ∀ Pt Ub, J7BodyA st (J7R2A st ar nA) Z0 H0 OS0 s0 σ0 m0 Pt Ub →
      PoolJ7EndA st ar nA Z0 { Z with Pp := insert frame Z.Pp, G := G' } Hd frame OS' s5 σ' m Pt Ub)
    (hdrop : Hd = H0.drop (RegionD H0 frame.val (frame.val + 4096)))
    (hOS' : OS' = OffR frame.val (frame.val + 4096) OS0) (hsub : OS' ⊆ OSd)
    (hHE : HeapOK (PoolH Hd frame 12))
    (hks0 : L.ksb s = L.ksb s0) (ksb5 : L.ksb s5 = L.ksb s)
    (hks : (L.ksb s).val + 788736 ≤ frame.val ∨ frame.val + 4096 ≤ (L.ksb s).val)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hsys : SysL st (PoolH Hd frame 12) Z.Cs OS' ia ie s5) (hsym : SymL st (PoolH Hd frame 12) Z.Cs s5)
    (hblk : ∃ Ac', BlkOK st (PoolH Hd frame 12).tcbs Z.Cs (PoolH Hd frame 12).omega (PoolH Hd frame 12)
      (PoolH Hd frame 12).frame (PoolH Hd frame 12).replies (PoolH Hd frame 12).scs (PoolH Hd frame 12).ntfns
      (PoolH Hd frame 12).scBits Ac' s5)
    (hpo : PoolOff st (PoolH Hd frame 12) Z.Cs OS' s5)
    -- the ASID-table entry `i` and the pool page
    (hoi : 772352 ≤ (AtOff i).val ∧ (AtOff i).val < 773376 ∧ (AtOff i).val % 8 = 0)
    (hfree : L.mem s (wa (L.ksb s) (AtOff i)) = 0#u64) (htab : L.mem s5 (wa (L.ksb s5) (AtOff i)) = frame)
    (hfz : frame ≠ 0#u64)
    (hother : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → o ≠ AtOff i →
      L.mem s5 (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o))
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s5 (wa frame o) = 0#u64)
    (vsz : PtZ st (utVsPtA st Pp Tb Lv s) s s5)
    (core : SchedCoreA st (PoolH Hd frame 12).tcbs Z.Cs s5 Z.Q Z.R)
    (j5 : J5A st { Z with Pp := insert frame Z.Pp, G := G' } (PoolH Hd frame 12) OS' s5 σ' m) :
    (∃ Ac', UtAsmSysOutA st ar nA { Z with Pp := insert frame Z.Pp, G := G' } (PoolH Hd frame 12) OS'
      (utUserA (PoolH Hd frame 12) U0) Ac' (insert frame Pp) Tb Lv ia ie s5 σ' m) ∧
    J5A st { Z with Pp := insert frame Z.Pp, G := G' } (PoolH Hd frame 12) OS' s5 σ' m := by
  subst hdrop
  subst hOS'
  have off : ∀ q k, (H0.drop (RegionD H0 frame.val (frame.val + 4096))) q = some k →
      q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val := fun q k h => by
    obtain ⟨away, found⟩ := Heap.drop_eq_some.1 h
    by_contra overlap
    apply away
    unfold RegionD MeetsR
    rw [found]
    exact overlap
  have hdr : ∀ q k, (H0.drop (RegionD H0 frame.val (frame.val + 4096))) q = some k → H0 q = some k :=
    fun q k h => (Heap.drop_eq_some.1 h).2
  have hHd := J.sys.ent.heap
  have hfrPp : frame ∉ Pp := fun hf => by
    rw [← J.pp] at hf
    obtain ⟨q, z, hq, h1, h2⟩ := J.ptH frame (Or.inl hf)
    rcases off q _ hq with g | g <;> (try simp only [HKind.bits] at g) <;> omega
  have hCs : Z.Cs = Z0.Cs := by rw [hZ]; rfl
  have hsub0 : OffR frame.val (frame.val + 4096) OS0 ⊆ OS0 := fun y hy => hy.1
  have j7 : J7A st (J7R2A st ar nA) { Z with Pp := insert frame Z.Pp, G := G' }
      (PoolH (H0.drop (RegionD H0 frame.val (frame.val + 4096))) frame 12) (OffR frame.val (frame.val + 4096) OS0)
      s5 σ' m :=
    poolJ7A (Zd := Z) J0 Ee hHd hHE J.setsInH hdr off (fun y hy => hy.2) hsub0 hCs
      (fun v hv => by
        have hv' : v ∈ Z.V := hv
        rw [hZ] at hv'
        exact hv'.1) rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun p hp => by rw [hZ] at hp; exact hp.1) (fun p hp => by rw [hZ] at hp; exact hp.1)
      (fun p hp => by rw [hZ] at hp; exact hp.1) (fun p hp => by rw [hZ] at hp; exact hp.1)
      (fun p hp => by rw [hZ] at hp; exact hp.1)
      (by rw [hks0] at hks; exact hks) (by rw [hks0] at hkw; exact hkw) (by rw [ksb5, hks0])
      (hCs ▸ hsys) ⟨i, htab⟩ hfz
  have vs := poolVsTyR J.sys.ent.vs ksb5 vsz hoi hfree (by rw [ksb5] at htab; exact htab) hfz
    (fun o h1 h2 h8 hne => hother o h1 h2 h8 hne) hz hfrPp
  have K : PoolAsmSysInA st ar nA Z (H0.drop (RegionD H0 frame.val (frame.val + 4096))) OSd
      (OffR frame.val (frame.val + 4096) OS0) (utUserA (PoolH (H0.drop (RegionD H0 frame.val (frame.val + 4096))) frame 12) U0)
      Pp Tb Tb Lv ia ie s s5 σ' m G' frame :=
    { off := off
      osOff := fun y hy => hy.2
      sub := hsub
      ksb := ksb5
      sysl := hsys
      symL := hsym
      blk := hblk
      poolOff := hpo
      heapOK := hHE
      os := poolOsok off J.sys.ent.os hsub
      user := by
        have := utRt_userA (H' := PoolH (H0.drop (RegionD H0 frame.val (frame.val + 4096))) frame 12) (Cs := Z.Cs)
          J.sys.ent.user ksb5
        exact this
      ko := by
        rw [ksb5]
        exact poolHE_ksOff J.ko (by omega)
      vs := vs
      tb := Set.Subset.rfl
      j7 := j7
      core := core }
  exact ⟨poolRt_asmSysA J K, j5⟩

end top

end

end Fl4ProofsA64.P3
