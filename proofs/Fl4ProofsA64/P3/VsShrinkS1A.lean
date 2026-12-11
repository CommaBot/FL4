/-
P3 (aarch64, A64 Stage 7, line S1-A, E1): **the Stage-1 shrink, generic part** — the S1 twin of `Stage3ArmPtUnmT2A`'s
T2 lemmas, for dropping a Stage-1 table `p` from the ghost `S1` after `ARMPageTableUnmap` of its (final) mapped
page-table cap (the arm itself is S1-C's).

* `VsPathA.monoS1` / `VsReachA.monoS1` / `S1TabA.monoS1` / `S1EntryA.monoS1` / `VsPtA.monoS1` / `VsFootA.monoS1`:
  reachability, footprints and pages at `S1' ⊆ S1` are those at `S1`.
* **`PteRelA.shrinkS1`**, **`VsRelA.shrinkS1`**: `VsRelA` at `S1 \ {p}` from `VsRelA` at `S1`, when `p` is not a root
  (`Lv p ≠ 0`) and no reachable valid table descriptor (a `S1'`-entry of the walk) names `p`. The spec side is
  untouched: the `PageTable` object of `p` stays in the heap, `VsRelA.pt` reads only reachable tables.
* **`ExtVsRelA.shrinkS1E`** (`monoTb`): `ExtVsRelA` at a smaller `Tb` (only `pgd` / `ypg` read it, antitone).
* Monotonicity of the `S1`-reading records under `S1' ⊆ Z.S1` (`{ Z with S1 := S1' }`): `FootNA` / `FootA` / `RelPA` /
  `SchedPageA` / `JointObjectA` (primed → unprimed), `SetsInHA` / `BufOffA` / `UnmPtSpecA` (unprimed → primed);
  `TabOffA` / `ExtTabOffA` read `{ Z with S1 := ∅ }` / `extZA Z` and so are S1-independent (`shrinkS1A` = reshape).

The module has no named premise (frame / monotonicity lemmas). The next module `VsUniqShrinkS1A` (E2) has
`VsUniqA.shrinkS1` and `JAtZAX.shrinkS1A`. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `RelPA.monoA2` of `Stage3ArmPtUnmT2A`, copied here to keep this module below `Stage3ArmPtUnmMA`. -/
theorem RelPA.monoS1A2 {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {p : Fl4SpecA64.ObjRef} (hth : Z'.th = Z.th)
    (hT : Z'.T ⊆ Z.T) (hC : Z'.C ⊆ Z.C) (hV : Z'.V ⊆ Z.V) (hX : Z'.X ⊆ Z.X) (hY : Z'.Y ⊆ Z.Y)
    (hP : Z'.Pp ⊆ Z.Pp) (hS : Z'.S1 ⊆ Z.S1) (h2 : Z'.T2 ⊆ Z.T2) (h : RelPA Z' m p) : RelPA Z m p := by
  rcases h with ⟨q, hq, e⟩ | ⟨t, ht, e⟩ | ⟨c, hc, e⟩ | ⟨v, hv, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨q, hq, e⟩ |
    ⟨q, hq, e⟩ | ⟨q, hq, e⟩
  · exact Or.inl ⟨q, by rw [← hth]; exact hq, e⟩
  · exact Or.inr (Or.inl ⟨t, hT ht, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hC hc, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hV hv, e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hX hr, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hY hr, e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hP hq, e⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hS hq, e⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, h2 hq, e⟩)))))))

/-! ## Reachability, footprint and pages at a smaller `S1` -/

section mono
variable {Pp Tb Tb' Y : Set U64} {mem : U64 → U64} {ksb : U64}

theorem VsPathA.monoS1 (hT : Tb' ⊆ Tb) {tag : U64} {sh : Nat} {q : U64}
    (h : VsPathA Pp Tb' Y mem ksb tag sh q) : VsPathA Pp Tb Y mem ksb tag sh q := by
  induction h with
  | native hact htag htb => exact .native hact htag (hT htb)
  | high hact htag hy => exact .high hact htag hy
  | child _ htY h12 hi h3 ih =>
    refine .child ih ?_ h12 hi h3
    rcases htY with h | h
    · exact Or.inl (hT h)
    · exact Or.inr h

theorem VsReachA.monoS1 (hT : Tb' ⊆ Tb) {q : U64} (h : VsReachA Pp Tb' Y mem ksb q) : VsReachA Pp Tb Y mem ksb q :=
  let ⟨tag, sh, ht, hp⟩ := h
  ⟨tag, sh, ht, hp.monoS1 hT⟩

theorem S1TabA.monoS1 (hT : Tb' ⊆ Tb) {t : U64} (h : S1TabA Tb' Y t) : S1TabA Tb Y t := by
  rcases h with h | h
  · exact Or.inl (hT h)
  · exact Or.inr h

theorem S1EntryA.monoS1 (hT : Tb' ⊆ Tb) {w : U64} (h : S1EntryA Pp Tb' Y mem ksb w) : S1EntryA Pp Tb Y mem ksb w :=
  let ⟨tag, sh, t, i, hp, htb, h12, hi, e⟩ := h
  ⟨tag, sh, t, i, hp.monoS1 hT, htb.monoS1 hT, h12, hi, e⟩

theorem VsPtA.monoS1 (hT : Tb' ⊆ Tb) {q : U64} (h : q ∈ VsPtA Pp Tb' Y) : q ∈ VsPtA Pp Tb Y := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hT h))
  · exact Or.inr (Or.inr h)

theorem VsFootA.monoS1 (hT : Tb' ⊆ Tb) {b : U64} (h : VsFootA Pp Tb' Y ksb b) : VsFootA Pp Tb Y ksb b := by
  cases h with
  | asid hi h => exact .asid hi h
  | pool p lo hp h => exact .pool p lo hp h
  | pt p i hp h => exact .pt p i (hT hp) h
  | high y i hy h => exact .high y i hy h

end mono

/-! ## `VsRelA` at `S1 \ {p}` -/

/-- **A descriptor relation at the shrunk `Tb`**: the table descriptor of `PageTablePTE` must not name `p`. -/
theorem PteRelA.shrinkS1 {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE} {p : U64}
    (h : PteRelA Tb Lv k w pte) (hno : k < 3 → dBitA w 0 = true → dBitA w 1 = true → dTabA w ≠ p) :
    PteRelA (Tb \ {p}) Lv k w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn =>
    obtain ⟨hk, h0, h1, h44, hp, hT, hL⟩ := h
    exact ⟨hk, h0, h1, h44, hp, ⟨hT, fun e => hno hk h0 h1 (Set.mem_singleton_iff.1 e)⟩, hL⟩
  | pagePTE a sm at' rt => exact h

/-- **`VsRelA` at `S1 \ {p}`** (module docstring). `hlv`: `p` is not a root table (no pool entry names it);
`hno`: no reachable valid table descriptor of the shrunk walk names `p`. -/
theorem VsRelA.shrinkS1 {Pp S1 : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp S1 Lv X Y mem ksb σ) {p : U64} (hlv : Lv p ≠ 0)
    (hno : ∀ w, S1EntryA Pp (S1 \ {p}) Y mem ksb w → (mem w &&& 3#u64) = 3#u64 → dTabA (mem w) ≠ p) :
    VsRelA Pp (S1 \ {p}) Lv X Y mem ksb σ := by
  have hT : S1 \ {p} ⊆ S1 := fun _ h => h.1
  refine
    { table := R.table
      tmem := R.tmem
      pool := R.pool
      kind := ?_
      asid0 := R.asid0
      pt := ?_
      high := ?_
      lv := fun q hq => R.lv q hq.1
      al := fun q hq => R.al q hq.1
      pal := R.pal
      yal := R.yal
      ytb := fun y hy hq => R.ytb y hy hq.1 }
  · intro q hq hact lo hlo
    have h := R.kind q hq hact lo hlo
    rcases h with h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨h.1, ⟨h.2.1, fun e => hlv ?_⟩, h.2.2⟩)
      have e' : untagA (mem (peAF q lo)) = p := e
      rw [← e']; exact h.2.2
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro q hq
    obtain ⟨t, hk, hty, he⟩ := R.pt q hq.1
    refine ⟨t, hk, hty, fun hreach i hi => ?_⟩
    have hreach0 := hreach.monoS1 hT
    refine PteRelA.shrinkS1 (he hreach0 i hi) (fun hk3 hb0 hb1 => ?_)
    obtain ⟨tag, sh, htag, hpath⟩ := hreach
    obtain ⟨-, hcase⟩ := R.path_props (hpath.monoS1 hT)
    have hsh : sh = 39 - 9 * Lv q := by
      rcases hcase with ⟨-, -, hsh⟩ | ⟨-, -, y, hy, -, hq'⟩
      · exact hsh
      · exact absurd (hq' ▸ hq.1) (R.ytb y hy)
    exact hno (peAF q i) ⟨tag, sh, q, i, hpath, Or.inl hq, by omega, hi, rfl⟩
      ((and3_bits_sh _).2 ⟨hb0, hb1⟩)
  · intro y hy
    obtain ⟨l1, hk, hl1⟩ := R.high y hy
    refine ⟨l1, hk, fun hact i hi => ?_⟩
    refine PteRelA.shrinkS1 (hl1 hact i hi) (fun _ hb0 hb1 => ?_)
    obtain ⟨asid, raw, hA, htag, hu⟩ := hact
    have hpath : VsPathA Pp (S1 \ {p}) Y mem ksb 2#u64 30 (wa (untagA raw) 4096#u64) :=
      .high hA htag (by rw [hu]; exact hy)
    rw [hu] at hpath
    exact hno (peAF (wa y 4096#u64) i) ⟨2#u64, 30, wa y 4096#u64, i, hpath, Or.inr ⟨y, hy, rfl⟩, by omega, hi, rfl⟩
      ((and3_bits_sh _).2 ⟨hb0, hb1⟩)

/-! ## `ExtVsRelA` at a smaller `Tb` -/

/-- **`ExtVsRelA` at `S1' ⊆ S1`** (only `pgd` / `ypg` read `Tb`, through `VsPtA`, which is monotone). -/
theorem ExtVsRelA.shrinkS1E {Pp Tb Tb' X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (hT : Tb' ⊆ Tb) :
    ExtVsRelA Pp Tb' X Y T2 Sh2 mem σ :=
  { E with
    pgd := fun q hq => ⟨fun hv => (E.pgd q hq).1 (VsPtA.monoS1 hT hv), (E.pgd q hq).2⟩
    ypg := fun y hy hv => E.ypg y hy (VsPtA.monoS1 hT hv) }

/-! ## Monotonicity of the `S1`-reading records under `S1' ⊆ Z.S1` -/

section recs
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {S1' : Set U64}

theorem FootNA.shrinkS1A {s : S} {w : U64} (hS : S1' ⊆ Z.S1) (h : FootNA (L := L) { Z with S1 := S1' } s w) :
    FootNA (L := L) Z s w := by
  cases h with
  | node c w hc hw => exact .node c w hc hw
  | cur w h => exact .cur w h
  | tcb t w ht hw => exact .tcb t w ht hw
  | sc c hc => exact .sc c hc
  | vcpu v w hv hw => exact .vcpu v w hv hw
  | irq i hi => exact .irq i hi
  | cur2 w h => exact .cur2 w h
  | glob w h => exact .glob w h
  | tcb2 t w ht hw => exact .tcb2 t w ht hw
  | sc2 c hc => exact .sc2 c hc
  | vs w h => exact .vs w (VsFootA.monoS1 hS h)
  | ext w h => exact .ext w h

theorem FootA.shrinkS1A {s : S} {w : U64} (hS : S1' ⊆ Z.S1) (h : FootA (L := L) { Z with S1 := S1' } s w) :
    FootA (L := L) Z s w :=
  FootA.monoA (Z := { Z with S1 := S1' }) rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) hS
    (fun _ h => h) (fun _ h => h) (fun _ h => h) h

theorem RelPA.shrinkS1A {m : Fl4SpecA64.McState} {p : Fl4SpecA64.ObjRef} (hS : S1' ⊆ Z.S1)
    (h : RelPA { Z with S1 := S1' } m p) : RelPA Z m p :=
  RelPA.monoS1A2 (Z := Z) (Z' := { Z with S1 := S1' }) rfl (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) hS (fun _ h => h) h

/-- `TabOffA` reads `{ Z with S1 := ∅ }`: it does not depend on `S1`. -/
theorem TabOffA.shrinkS1A {m : Fl4SpecA64.McState} {s : S} {q : U64} (h : TabOffA (L := L) Z m s q) :
    TabOffA (L := L) { Z with S1 := S1' } m s q :=
  ⟨h.mem, h.obj⟩

/-- `ExtTabOffA` reads `extZA Z` (`S1 := ∅`): it does not depend on `S1`. -/
theorem ExtTabOffA.shrinkS1A {m : Fl4SpecA64.McState} {s : S} (h : ExtTabOffA (L := L) Z m s) :
    ExtTabOffA (L := L) { Z with S1 := S1' } m s :=
  ⟨h.mem, h.obj⟩

variable (st) in
theorem SchedPageA.shrinkS1A {OS : Set U64} {s : S} {q : U64} (hS : S1' ⊆ Z.S1)
    (h : SchedPageA st { Z with S1 := S1' } OS s q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hS h))
  · exact Or.inr (Or.inr h)

theorem JointObjectA.monoS1A {H : Heap} {p : U64} {bytes : Nat} (hS : S1' ⊆ Z.S1)
    (h : JointObjectA { Z with S1 := S1' } H p bytes) : JointObjectA Z H p bytes := by
  rcases h with ⟨hb, h⟩ | h | h | h
  · rcases h with h | h | h | h | h
    · exact Or.inl ⟨hb, Or.inl h⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inl (hS h))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem SetsInHA.shrinkS1A {H : Heap} (hS : S1' ⊆ Z.S1) (h : SetsInHA Z H) : SetsInHA { Z with S1 := S1' } H :=
  ⟨fun p hp => h.pages p (by
      rcases hp with ((hp | hp) | hp) | hp
      · exact Or.inl (Or.inl (Or.inl hp))
      · exact Or.inl (Or.inl (Or.inr (hS hp)))
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hp), h.roots⟩

theorem UnmPtSpecA.shrinkS1A {m : Fl4SpecA64.McState} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st { Z with S1 := S1' } m OS s σ :=
  ⟨fun u hu p asid va hc => let t := h.pt u hu p asid va hc; ⟨t.inv, t.spec, t.off.shrinkS1A⟩,
    fun u hu p asid hc => let t := h.vs u hu p asid hc; ⟨t.inv, t.spec, t.off.shrinkS1A⟩, h.s2, h.hv⟩

theorem BufOffA.shrinkS1A {OS : Set U64} {s : S} {Bf : Set (U64 × Fl4SpecA64.Word)} (hS : S1' ⊆ Z.S1)
    (h : BufOffA st Z OS s Bf) : BufOffA st { Z with S1 := S1' } OS s Bf :=
  ⟨h.os, fun b hb hv => h.vs b hb (VsFootA.monoS1 hS hv),
    fun b hb p hp => h.page b hb p (SchedPageA.shrinkS1A st hS hp), h.vcw, h.pin⟩

end recs

end

end Fl4ProofsA64.P3
