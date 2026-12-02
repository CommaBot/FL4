/-
P1 (aarch64, A64-S1A): The table capability image across slot operations.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Caps
import Fl4ProofsA64.P1.S1aR2Frame

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {OS : Set U64} {s s' : S}

/-- Each table capability retains an exact witness in the slot set, in both directions. -/
def R2CapImage (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) : Prop :=
  ∀ c, R2TableCap c →
    ((∃ x ∈ OS, capA st s' x = c) ↔ (∃ x ∈ OS, capA st s x = c))

theorem R2CapImage.ofSlots
    (forward : ∀ x ∈ OS, R2TableCap (capA st s x) → ∃ y ∈ OS, capA st s' y = capA st s x)
    (backward : ∀ x ∈ OS, R2TableCap (capA st s' x) → ∃ y ∈ OS, capA st s y = capA st s' x) :
    R2CapImage st OS s s' := by
  intro c hc
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact backward x hx hc
  · rintro ⟨x, hx, rfl⟩
    exact forward x hx hc

theorem R2CapImage.keep (eq : ∀ x ∈ OS, capA st s' x = capA st s x) : R2CapImage st OS s s' :=
  .ofSlots (fun x hx _ => ⟨x, hx, eq x hx⟩) (fun x hx _ => ⟨x, hx, (eq x hx).symm⟩)

theorem R2CapImage.trans {s₀ : S} (h : R2CapImage st OS s₀ s) (h' : R2CapImage st OS s s') :
    R2CapImage st OS s₀ s' := fun c hc => (h' c hc).trans (h c hc)

/-- Insertion and move differ at the source only. In both operations the destination
receives the source's exact table metadata and the source retains its old cap or a non-table cap. -/
theorem R2CapImage.writeDest {src dest : U64} {c : capability.Cap}
    (hs : src ∈ OS) (hd : dest ∈ OS)
    (empty : capA st s dest = .Null)
    (write : capA st s' dest = c)
    (source : capA st s' src = capA st s src ∨ ¬ R2TableCap (capA st s' src))
    (keep : ∀ x ∈ OS, x ≠ src → x ≠ dest → capA st s' x = capA st s x)
    (fields : ∀ k, R2TableCap k → (c = k ↔ capA st s src = k)) :
    R2CapImage st OS s s' := by
  apply R2CapImage.ofSlots
  · intro x hx h
    by_cases e : x = src
    · subst x
      exact ⟨dest, hd, write.trans ((fields _ h).2 rfl)⟩
    have ne : x ≠ dest := fun q => by subst x; rw [empty] at h; exact h
    exact ⟨x, hx, keep x hx e ne⟩
  · intro x hx h
    by_cases e : x = dest
    · subst x
      exact ⟨src, hs, (fields _ h).1 write.symm⟩
    by_cases ne : x = src
    · subst x
      exact ⟨src, hs, (source.resolve_right (fun f => f h)).symm⟩
    exact ⟨x, hx, (keep x hx ne e).symm⟩

theorem R2CapImage.swap {x y : U64} {c d : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS)
    (ex : capA st s' x = d) (ey : capA st s' y = c)
    (keep : ∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st s z)
    (cx : ∀ k, R2TableCap k → (c = k ↔ capA st s x = k))
    (cy : ∀ k, R2TableCap k → (d = k ↔ capA st s y = k)) :
    R2CapImage st OS s s' := by
  apply R2CapImage.ofSlots
  · intro z hz h
    by_cases h1 : z = x
    · subst z; exact ⟨y, hy, ey.trans ((cx _ h).2 rfl)⟩
    by_cases h2 : z = y
    · subst z; exact ⟨x, hx, ex.trans ((cy _ h).2 rfl)⟩
    exact ⟨z, hz, keep z hz h1 h2⟩
  · intro z hz h
    by_cases h1 : z = x
    · subst z; exact ⟨y, hy, (cy _ h).1 ex.symm⟩
    by_cases h2 : z = y
    · subst z; exact ⟨x, hx, (cx _ h).1 ey.symm⟩
    exact ⟨z, hz, (keep z hz h1 h2).symm⟩

namespace R2TableCap

theorem names {c : capability.Cap} {p : U64} (h : NamesV c p) : R2TableCap c := by
  rcases h with ⟨m, a, v, rfl⟩ | ⟨m, a, rfl⟩ | ⟨m, a, rfl⟩ |
    ⟨r, m, a, rfl, _⟩ | ⟨l, m, a, v, rfl⟩ <;> trivial

theorem root {c : capability.Cap} {p a tag : U64} (h : MappedAsidRoot c p a tag) :
    R2TableCap c := by
  rcases h with ⟨_, rfl⟩ | ⟨_, v, rfl⟩ | ⟨_, rfl⟩ <;> trivial

end R2TableCap

theorem R2CapImage.back {x : U64} (h : R2CapImage st OS s s') (hx : x ∈ OS)
    (kind : R2TableCap (capA st s' x)) : ∃ y ∈ OS, capA st s y = capA st s' x :=
  (h _ kind).1 ⟨x, hx, rfl⟩

theorem R2CapImage.forward {x : U64} (h : R2CapImage st OS s s') (hx : x ∈ OS)
    (kind : R2TableCap (capA st s x)) : ∃ y ∈ OS, capA st s' y = capA st s x :=
  (h _ kind).2 ⟨x, hx, rfl⟩

local notation "wa" => core.num.U64.wrapping_add

/-- Root agreement survives exact table-cap moves and copies when the active entries
are kept or cleared. -/
theorem RootAgreement.keepImage {Pp : Set U64} (h : RootAgreement st OS Pp s)
    (table : TabKeepOrZero st s s') (caps : R2CapImage st OS s s')
    (pool : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o) ∨ L.mem s' (wa p o) = 0#u64) :
    RootAgreement st OS Pp s' where
  backed a raw hr := by
    obtain ⟨x, hx, old⟩ := h.backed a raw (hr.back table pool)
    obtain ⟨y, hy, eq⟩ := caps.forward hx (R2TableCap.root old)
    exact ⟨y, hy, eq.symm ▸ old⟩
  agree x hx y hy p a b tag tag' cx cy := by
    obtain ⟨u, hu, eqx⟩ := caps.back hx (R2TableCap.root cx)
    obtain ⟨v, hv, eqy⟩ := caps.back hy (R2TableCap.root cy)
    exact h.agree u hu v hv p a b tag tag' (eqx.symm ▸ cx) (eqy.symm ▸ cy)

section frame

variable {H : Heap} {Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}

/-- A frame on memory and the exact table-cap image preserve lookup and zeroing. -/
theorem VsLk.keepImageOfReach (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (caps : R2CapImage st OS s s')
    (r1 : ∀ p, VsReach st (PoolSet st Pp s') ∅ Lv s' p → VsReach st (PoolSet st Pp s) ∅ Lv s p)
    (r2 : ∀ p, S2Reach st (PoolSet st Pp s') Re bits s' p → S2Reach st (PoolSet st Pp s) Re bits s p)
    (zero : ∀ x ∈ OS, ∀ p size, UnmCap (capA st s x) p size → ∀ o : U64, o.val < size → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) : VsLk st H OS Pp Tb Te Kt Lv Re bits s' := by
  have unm : ∀ x ∈ OS, ∀ p size, UnmCap (capA st s' x) p size →
      ∃ y ∈ OS, UnmCap (capA st s y) p size :=
    fun x hx p size hm => by
      obtain ⟨y, hy, eq⟩ := caps.back hx (R2TableCap.names hm.names)
      exact ⟨y, hy, eq.symm ▸ hm⟩
  have backMap : ∀ p, (∃ x ∈ OS, MapV (capA st s x) p) → ∃ y ∈ OS, MapV (capA st s' y) p :=
    fun p ⟨x, hx, hm⟩ => by
      obtain ⟨y, hy, eq⟩ := caps.forward hx (R2TableCap.names hm.names)
      exact ⟨y, hy, eq.symm ▸ hm⟩
  refine ⟨fun p hr ht hk => backMap p (h.bk1 p (r1 p hr) ht hk),
    fun p hr ht => backMap p (h.bk2 p (r2 p hr) ht), ?_, ?_, ?_, ?_⟩
  · intro p hp x hx named
    obtain ⟨y, hy, eq⟩ := caps.back hx (R2TableCap.names named)
    exact h.kt p hp y hy (eq.symm ▸ named)
  · intro x hx y hy p size hm mapped
    obtain ⟨a, ha, old⟩ := unm x hx p size hm
    obtain ⟨b, hb, eq⟩ := caps.back hy (R2TableCap.names mapped.names)
    exact h.ex a ha b hb p size old (eq.symm ▸ mapped)
  · intro x hx p size hm o ho h8
    obtain ⟨y, hy, old⟩ := unm x hx p size hm
    exact (zero y hy p size old o ho h8).trans (h.zr y hy p size old o ho h8)
  · refine ⟨?_, ?_, fun p hr ht => h.vh.2.2 p (r2 p hr) ht⟩
    · intro x hx p size hm
      obtain ⟨y, hy, old⟩ := unm x hx p size hm
      exact h.vh.1 y hy p size old
    · intro p reach ht hk
      rcases h.vh.2.1 p (r1 p reach) ht hk with exact4 | ⟨r, heap, granule, x, hx, a, cap⟩
      · exact Or.inl exact4
      have kind : R2TableCap (capA st s x) := by rw [cap]; trivial
      obtain ⟨y, hy, eq⟩ := caps.forward hx kind
      exact Or.inr ⟨r, heap, granule, y, hy, a, eq.trans cap⟩

/-- Exact table-cap moves and keeping writes preserve lookup and zeroing. -/
theorem VsLk.keepImage (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (caps : R2CapImage st OS s s')
    (table : TabKeepOrZero st s s')
    (hp : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (h1 : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (h2 : ∀ p, S2Reach st (PoolSet st Pp s) Re bits s p → ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (zero : ∀ x ∈ OS, ∀ p size, UnmCap (capA st s x) p size → ∀ o : U64, o.val < size → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) : VsLk st H OS Pp Tb Te Kt Lv Re bits s' := by
  have r1 : ∀ p, VsReach st (PoolSet st Pp s') ∅ Lv s' p → VsReach st (PoolSet st Pp s) ∅ Lv s p :=
    fun _ => VsReach.backOf table.poolSet hp h1
  have r2 : ∀ p, S2Reach st (PoolSet st Pp s') Re bits s' p → S2Reach st (PoolSet st Pp s) Re bits s p :=
    fun _ => S2Reach.backOf table.poolSet hp h2
  exact h.keepImageOfReach caps r1 r2 zero

/-- `keepImage` from the placement of the active pools only (the form R2 itself carries). -/
theorem S1aR2Core.keepImageActive (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt (PoolSet st Pp s) Tb Hr Te Lv bits (L.ksb s))
    (base : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s')
    (caps : R2CapImage st OS s s')
    (zero : ∀ x ∈ OS, ∀ p size, UnmCap (capA st s x) p size → ∀ o : U64, o.val < size → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' := by
  have table : TabKeep st s s' := ⟨base, fun i => by rw [base]; exact mem _ (Or.inr (asW_at _ i))⟩
  have includePool : PoolSet st Pp s ⊆ Pt := fun _ hp => place.pools hp
  have keepPool p (hp : p ∈ PoolSet st Pp s) o (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
      L.mem s' (wa p o) = L.mem s (wa p o) :=
    mem _ (Or.inl ⟨p, includePool hp, o, ho, h8, rfl⟩)
  have keep1 p (hp : VsReach st (PoolSet st Pp s) ∅ Lv s p) o (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
      L.mem s' (wa p o) = L.mem s (wa p o) :=
    mem _ (Or.inl ⟨p, place.tables (h.stage1.sub.reach (hr_rt (by simp)) hp).1, o, ho, h8, rfl⟩)
  have keep2 p (hp : S2Reach st (PoolSet st Pp s) Re bits s p) o
      (ho : o.val < 2 ^ bits p) (h8 : o.val % 8 = 0) : L.mem s' (wa p o) = L.mem s (wa p o) :=
    mem _ (Or.inl (ptw_mono place.granules (ptwb_gran place.stage2.sz
      ⟨p, (h.stage2.sub.reach hp).1, o, ho, h8, rfl⟩)))
  have keepHeader : HrW st Hr s s' := fun r hr =>
    mem _ (Or.inl ⟨r, place.tables (place.high.sub hr), 4088#u64, by simp, by simp, rfl⟩)
  have placeHigh : HrOK (L.ksb s) (PoolSet st Pp s) Tb Lv Hr := place.high
  refine ⟨h.lookup.keepImage caps table.toDel keepPool keep1 keep2 zero, ?_,
    h.root.keepImage table.toDel caps (fun p hp o ho h8 => Or.inl (keepPool p hp o ho h8)), ?_, ?_, h.heap⟩
  · intro x hx p a va hm
    have kind : R2TableCap (capA st s' x) := by rw [hm]; trivial
    obtain ⟨y, hy, eq⟩ := caps.back hx kind
    rw [table.poolSet_eq (Pp := Pp)]
    exact (h.walk y hy p a va (eq.trans hm)).vkSeed (by simp) includePool place.tables place.granules
      place.stage2 placeHigh h.stage1 h.stage2 rfl base mem
  · rw [base, table.poolSet_eq (Pp := Pp)]
    exact h.stage1.keepZ includePool place.tables (by simp) mem.vsz
  · rw [table.poolSet_eq (Pp := Pp)]
    exact h.stage2.keep includePool place.granules place.stage2 mem.vsz keepHeader

/-- A fixed VSpace layout and the same table caps, possibly in different slots,
preserve the entire R2 bundle. -/
theorem S1aR2Core.keepImage (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (base : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s')
    (caps : R2CapImage st OS s s')
    (zero : ∀ x ∈ OS, ∀ p size, UnmCap (capA st s x) p size → ∀ o : U64, o.val < size → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' :=
  h.keepImageActive ⟨fun _ hp => place.pools hp.1, place.tables, place.granules,
    { place.high with pp := fun p hp => place.high.pp p hp.1 }, place.stage2⟩ base mem caps zero

end frame

section cnode

variable {H : Heap} {Cs : Set U64}
  (place : OSOK H.tcbs H.omega H.frame OS) (win : WinOK H.tcbs H.omega)
  (mdb : MdbST st OS s)

include place win

private theorem cdt.move_cap.r2Image (hma : MdbS st OS s) {src dest : U64} {c : capability.Cap}
    (hs : src ∈ OS) (hd : dest ∈ OS) (ne : src ≠ dest)
    (encoding : CapRt.EncWf c) (empty : capA st s dest = .Null)
    (fields : ∀ k, R2TableCap k → (c = k ↔ capA st s src = k)) :
    cdt.move_cap st s c src dest ⦃ s' => R2CapImage st OS s s' ∧ capA st s' src = .Null ∧
      ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st s' z = capA st s z ⦄ := by
  obtain ⟨prev, next⟩ := hma.lnk place hs
  refine WP.spec_mono (cdt.move_cap.lrF place (LR.self s) hs hd ne (place.canon win hd) encoding prev next) ?_
  rintro s' ⟨_, _, write, clear, keep⟩
  have clean : ¬ R2TableCap (capA st s' src) := by simp [clear, R2TableCap]
  exact ⟨R2CapImage.writeDest hs hd empty write (Or.inr clean) keep fields, clear, keep⟩

include mdb

private theorem copyMoveImage {lbl len buf dest : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    CpMv st OS s lbl len buf dest (R2CapImage st OS s) := by
  intro s2 src c keep _ hs full empty eq _
  have enc : CapRt.EncWf (capA st s src) := CapRt.decodeF_encWf _ _
  have hm := cnode.copied_cap.lblT hl enc eq
  have wf := cnode.copied_cap.mv (st := st) s lbl len buf src (capA st s src) hm enc
  have fields := cnode.copied_cap.r2TableFieldsMove (st := st) s lbl len buf src (capA st s src) hm
  have fe := cnode.copied_cap.feM (st := st) s lbl len buf src (capA st s src) hm
  rw [eq, WP.spec_ok] at wf fields fe
  have ne : src ≠ dest := fun e => full (by rwa [e])
  refine WP.spec_mono (cdt.move_cap.r2Image place win (mdb.mdbS.keep keep) hs hd ne
    (wf c true rfl).2.2 (by rwa [keep.capA hd]) (fun k hk => ?_)) ?_
  · rw [keep.capA hs]
    exact (fields c true rfl).iff_eq (fe c true rfl) hk
  · exact fun _ post => (R2CapImage.keep (fun _ hx => keep.capA hx)).trans post.1

private theorem copyInsertImage {lbl len buf dest : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    CpIns st OS s lbl len buf dest (R2CapImage st OS s) := by
  intro s2 src c keep _ hs full empty eq _
  have enc : CapRt.EncWf (capA st s src) := CapRt.decodeF_encWf _ _
  have hc := cnode.copied_cap.lblF hl enc eq
  have wf := cnode.copied_cap.wf (st := st) s lbl len buf src (capA st s src) hc enc
  have fields := cnode.copied_cap.r2TableFields (st := st) s lbl len buf src (capA st s src)
  have fe := cnode.copied_cap.fe (st := st) s lbl len buf src (capA st s src)
  rw [eq, WP.spec_ok] at wf fields fe
  have ne : src ≠ dest := fun e => full (by rwa [e])
  obtain ⟨_, next⟩ := (mdb.mdbS.keep keep).lnk place hs
  refine WP.spec_mono (cdt.insert_with_cap.lrF place (LR.self s2) hs hd ne (place.canon win hd)
    (keep.capA hs) full (wf c false rfl).2 next) ?_
  rintro s' ⟨_, _, write, _, _, stay, source⟩
  have keepSrc : capA st s' src = capA st s2 src ∨ ¬ R2TableCap (capA st s' src) := by
    rcases source with eq | ⟨p, b, i, d, eq⟩
    · exact Or.inl eq
    · exact Or.inr (by simp [eq, R2TableCap])
  refine (R2CapImage.keep (fun _ hx => keep.capA hx)).trans
    (R2CapImage.writeDest hs hd (by rwa [keep.capA hd]) write keepSrc stay fun k hk => ?_)
  rw [keep.capA hs]
  exact (fields c rfl).iff_eq (fe c rfl) hk

omit place win mdb in
private theorem rotateFields {c nc : capability.Cap} {data : U64}
    (eq : objects.update_cap_data true data c = ok nc) (enc : CapRt.EncWf c) :
    CapRt.EncWf nc ∧ (∀ k, R2TableCap k → (nc = k ↔ c = k)) := by
  have wf := objects.update_cap_data.wf true data c enc
  have fields := objects.update_cap_data.r2TableFields true data c
  have fe := objects.update_cap_data.fe true data c
  rw [eq, WP.spec_ok] at wf fields fe
  exact ⟨wf, fun _ hc => fields.iff_eq fe hc⟩

private theorem rotateSwapImage {dest : U64} :
    RtSw st OS s dest (R2CapImage st OS s) := by
  intro s3 src pivot sd pd c d keep _ hs hp ne _ _ _ _ ec ed _ _
  obtain ⟨fc, mc⟩ := rotateFields ec (CapRt.decodeF_encWf _ _)
  obtain ⟨fd, md⟩ := rotateFields ed (CapRt.decodeF_encWf _ _)
  have h := mdb.mdbS.keep keep
  obtain ⟨prev1, next1⟩ := h.lnk place hs
  obtain ⟨prev2, next2⟩ := h.lnk place hp
  refine WP.spec_mono (cdt.swap.lrWF place (LR.self s3) hs hp ne.symm (place.canon win hs)
    (place.canon win hp) fc fd prev1 next1 prev2 next2) ?_
  rintro s' ⟨_, _, es, ep, stay⟩
  exact (R2CapImage.keep (fun _ hx => keep.capA hx)).trans (R2CapImage.swap hs hp es ep stay
    (fun k hk => by rw [keep.capA hs]; exact mc k hk) (fun k hk => by rw [keep.capA hp]; exact md k hk))

private theorem rotateMoveImage {dest : U64} (hd : dest ∈ OS) :
    RtMv st OS s dest (R2CapImage st OS s) := by
  intro s3 src pivot sd pd c d keep _ hs hp ne npd _ full nsd empty ec ed _ nonnull
  obtain ⟨fc, mc⟩ := rotateFields ec (CapRt.decodeF_encWf _ _)
  obtain ⟨fd, md⟩ := rotateFields ed (CapRt.decodeF_encWf _ _)
  have same := keep.capA hp
  have empty3 : capA st s3 dest = .Null := by rwa [keep.capA hd]
  have m3 := mdb.mdbS.keep keep
  have alike := objects.update_cap_data.al true pd (capA st s pivot)
  rw [ed, WP.spec_ok] at alike
  refine WP.spec_mono (WP.spec_and
    (cdt.move_cap.mdbS place m3 hp (by rwa [same]) hd empty3 (place.canon win hd) fd nonnull
      (by rw [same]; exact alike.ne nonnull))
    (cdt.move_cap.r2Image place win m3 hp hd npd fd empty3 (fun k hk => by rw [same]; exact md k hk))) ?_
  rintro s4 ⟨m4, i4, clear, stay⟩
  have original : capA st s4 src = capA st s src := (stay src hs ne.symm nsd).trans (keep.capA hs)
  refine WP.spec_mono (cdt.move_cap.r2Image place win m4 hs hp ne.symm fc clear
    (fun k hk => by rw [original]; exact mc k hk)) fun _ post => ?_
  exact ((R2CapImage.keep (fun _ hx => keep.capA hx)).trans i4).trans post.1

variable {A : Type _} {ar : machine.Arch A} {Rp Nt X : Set U64}
  {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  (queues : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
  (slots : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s)
  (extras : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
include queues slots extras

private theorem cnode.decode_copy.r2Image {lbl len buf dest : U64} (hd : dest ∈ OS)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r => R2CapImage st OS s r.2 ⦄ :=
  cnode.decode_copy.genR place queues (R2CapImage.keep fun _ _ => rfl)
    (fun sl hsl hn i d => lookup_src_in slots _ (RootOK.of_slot slots (extras sl hsl hn) (capA_eq s sl)) i d)
    ((copyMoveImage place win mdb hl hd).toR _) ((copyInsertImage place win mdb hl hd).toR _)

private theorem cnode.decode_rotate.r2Image {len buf dest : U64} (hd : dest ∈ OS) :
    cnode.decode_rotate st s len buf extra dest ⦃ r => R2CapImage st OS s r.2 ⦄ :=
  cnode.decode_rotate.genPR (Pv := fun _ => True) place queues slots (R2CapImage.keep fun _ _ => rfl) extras
    (fun sl hsl hn i d => WP.spec_mono
      (lookup_piv_in slots _ (RootOK.of_slot slots (extras sl hsl hn) (capA_eq s sl)) i d)
      fun _ h x e => ⟨h x e, trivial⟩)
    (((rotateSwapImage place win mdb).toP _).toR _) (((rotateMoveImage place win mdb hd).toP _).toR _)

/-- Copy, mint, move, mutate and rotate preserve the exact live table capability image. -/
theorem cnode.decode.r2Image (a : A) {lbl len buf : U64} (c : capability.Cap) (root : RootOK OS c)
    (labels : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate) :
    cnode.decode st ar s a lbl len c buf extra ⦃ _ s' _ => R2CapImage st OS s s' ⦄ :=
  cnode.decode.cnodeG (R2CapImage.keep fun _ _ => rfl) a labels c (lookup_tgt_in slots c root)
    (fun hl _ hd => cnode.decode_copy.r2Image place win mdb queues slots extras hd hl)
    fun _ hd => cnode.decode_rotate.r2Image place win mdb queues slots extras hd

end cnode

/-- The CNode arm of the syscall dispatcher preserves every table cap's exact metadata. -/
theorem syscall.decode_invocation.cnode_r2Image
    {H : Heap} {Cs U Ac Rp Nt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
    {c : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot lbl : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hc : obj.Slot.cap st slot s = ok c) (family : capFam c = .cnode)
    (labels : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot c blk call don fp buf extra ⦃ _ s' _ =>
      R2CapImage st OS s s' ⦄ := by
  obtain ⟨_, _, queues⟩ := D.bxi.1
  exact syscall.decode_invocation.cnodeG (R2CapImage.keep fun _ _ => rfl) a len slot c blk call don fp buf extra
    family (cnode.decode.r2Image P.os P.win B.sys.stz.1.1 queues P.ty P.ext a c
      (RootOK.of_slot P.ty P.src hc) labels)

end Fl4ProofsA64.P1.W7.R.ST
