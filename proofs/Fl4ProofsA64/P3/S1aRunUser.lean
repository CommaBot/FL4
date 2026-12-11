import Fl4ProofsA64.P3.S1aRunStab
import Fl4ProofsA64.P1.S1aActUserR
import Fl4ProofsA64.P3.UtTcbCreateA

/-!
P3 (aarch64, W36 slot 4): **the user step between two entries, for any list of writes** (`usrBuf`, `usrReg`, `userStep`) — one lemma set for every step of the main line.

`userStep s c bl rl` writes the words `bl : List (addr × value)` (IPC-buffer or other user-frame words) and then the saved registers `rl : List (index × value)` of thread `c`.
* `usrBuf_writes` / `usrReg_writes`: the write sets (`WritesIn`); `usrReg_userRegs`: the register part is a `UserRegs` step (the `u` of `S1aRunG.next`);
* `usrBuf_mem_in` / `usrBuf_mem_out`, `usrReg_mem_in` / `usrReg_mem_out`: the written words read back their values (distinct addresses / register indices); any other aligned word is unchanged;
* `RunCtx.usrBuf` / `RunCtx.usrReg`: `RunCtx` is kept (the buffer words are no footprint word; registers never are).
Premises: hypotheses only (alignment, `TcbAddr`, distinct indices, `¬ RcFoot` of the buffer words). No [S]/[J]/[W]/[V?]; the user-frame facts `hW` of `S1aRunG.next` are the caller's.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Write the words `bl`** (address, value), in order. -/
def usrBuf (st : machine.Store S) [L : LawfulStore st] : S → List (U64 × U64) → S
  | s, [] => s
  | s, (b, v) :: l => usrBuf st (L.wr s b v) l

/-- **Write the saved registers `rl`** (register index, value) of thread `c`, in order. -/
def usrReg (st : machine.Store S) [L : LawfulStore st] (c : U64) : S → List (U64 × U64) → S
  | s, [] => s
  | s, (r, v) :: l => usrReg st c (L.wr s (Endp.regA c r) v) l

theorem usrBuf_writes {bl : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1) (s : S) :
    WritesIn st s (usrBuf st s bl) (fun b => ∃ p ∈ bl, p.1 = b) := by
  induction bl generalizing s with
  | nil => exact WritesIn.refl _ _
  | cons p l ih =>
    obtain ⟨b, v⟩ := p
    have w1 : WritesIn st s (L.wr s b v) (fun x => ∃ q ∈ (b, v) :: l, q.1 = x) :=
      (writesIn_wr (hal (b, v) (List.mem_cons_self))).mono fun x e => ⟨(b, v), List.mem_cons_self, e.symm⟩
    have w2 := (ih (fun q hq => hal q (List.mem_cons_of_mem _ hq)) (L.wr s b v)).mono
      (fun x ⟨q, hq, e⟩ => (⟨q, List.mem_cons_of_mem _ hq, e⟩ : ∃ q ∈ (b, v) :: l, q.1 = x))
    exact w1.trans1 w2

theorem usrReg_writes {c : U64} (hc : TcbAddr c) {rl : List (U64 × U64)} (hr : ∀ p ∈ rl, p.1.val < 37) (s : S) :
    WritesIn st s (usrReg st c s rl) (fun b => ∃ p ∈ rl, b = Endp.regA c p.1) := by
  induction rl generalizing s with
  | nil => exact WritesIn.refl _ _
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    have hal : Aligned (Endp.regA c r) := by
      have := Endp.regA_val hc (i := r) (hr (r, v) List.mem_cons_self)
      have := hc.align
      unfold Aligned; omega
    have w1 : WritesIn st s (L.wr s (Endp.regA c r) v) (fun x => ∃ q ∈ (r, v) :: l, x = Endp.regA c q.1) :=
      (writesIn_wr hal).mono fun x e => ⟨(r, v), List.mem_cons_self, e⟩
    have w2 := (ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) (L.wr s (Endp.regA c r) v)).mono
      (fun x ⟨q, hq, e⟩ => (⟨q, List.mem_cons_of_mem _ hq, e⟩ : ∃ q ∈ (r, v) :: l, x = Endp.regA c q.1))
    exact w1.trans1 w2

theorem userRegs_trans {T : Set U64} {a b d : S} (h1 : UserRegs st T a b) (h2 : UserRegs st T b d) : UserRegs st T a d := by
  induction h2 with
  | refl => exact h1
  | step _ ht hr e ih => exact UserRegs.step ih ht hr e

/-- **The register part of the user step is a `UserRegs` step** (the `u` of `S1aRunG.next`). -/
theorem usrReg_userRegs {T : Set U64} {c : U64} (hT : c ∈ T) {rl : List (U64 × U64)} (hr : ∀ p ∈ rl, p.1.val < 37) (s : S) :
    UserRegs st T s (usrReg st c s rl) := by
  induction rl generalizing s with
  | nil => exact UserRegs.refl s
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    have h1 : UserRegs st T s (L.wr s (Endp.regA c r) v) :=
      UserRegs.step (UserRegs.refl s) hT (r := r) (hr (r, v) List.mem_cons_self) (ut_set_regA s c r v)
    exact userRegs_trans h1 (ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) _)

/-- A word off the written addresses is unchanged (aligned). -/
theorem usrBuf_mem_out {bl : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1) (s : S) {b : U64} (hb : Aligned b)
    (hn : ∀ p ∈ bl, p.1 ≠ b) : L.mem (usrBuf st s bl) b = L.mem s b :=
  (usrBuf_writes hal s).mem_eq hb (fun ⟨p, hp, e⟩ => hn p hp e)

/-- A written word reads its value (the addresses are distinct, aligned). -/
theorem usrBuf_mem_in {bl : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1) (hnd : (bl.map Prod.fst).Nodup) (s : S) {p : U64 × U64}
    (hp : p ∈ bl) : L.mem (usrBuf st s bl) p.1 = p.2 := by
  induction bl generalizing s with
  | nil => exact absurd hp List.not_mem_nil
  | cons q l ih =>
    obtain ⟨b, v⟩ := q
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp only [usrBuf]
      rw [usrBuf_mem_out (fun q hq => hal q (List.mem_cons_of_mem _ hq)) (L.wr s b v) (hal (b, v) List.mem_cons_self)
        (fun q hq e => hnd.1 (List.mem_map.2 ⟨q, hq, e⟩))]
      exact L.mem_wr_same (hal (b, v) List.mem_cons_self)
    · simp only [usrBuf]
      exact ih (fun q hq => hal q (List.mem_cons_of_mem _ hq)) hnd.2 _ hp'

/-- **`RunCtx` survives the buffer writes** (no written word is a footprint word). -/
theorem RunCtx.usrBuf {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s) {bl : List (U64 × U64)}
    (hal : ∀ p ∈ bl, Aligned p.1) (hF : ∀ p ∈ bl, ¬ RcFoot st c s p.1) : RunCtx st T c sc cn ib (usrBuf st s bl) :=
  R.of_writes (usrBuf_writes hal s) (fun b ⟨p, hp, e⟩ => Or.inl (e ▸ hF p hp))

/-- **`RunCtx` survives the saved-register writes** (`RunCtx` names no saved register). -/
theorem RunCtx.usrReg {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s) (hTP : TcbPlaced T)
    {rl : List (U64 × U64)} (hr : ∀ p ∈ rl, p.1.val < 37) : RunCtx st T c sc cn ib (usrReg st c s rl) :=
  R.userRegs hTP ((usrReg_writes R.taddr hr s).mono fun b ⟨p, hp, e⟩ => ⟨c, R.inT, p.1, hr p hp, e⟩)  -- audit:anon-ok existential witness of `UserRegs`

/-- A word off the written registers is unchanged (aligned). -/
theorem usrReg_mem_out {c : U64} (hc : TcbAddr c) {rl : List (U64 × U64)} (hr : ∀ p ∈ rl, p.1.val < 37) (s : S) {b : U64}
    (hb : Aligned b) (hn : ∀ p ∈ rl, Endp.regA c p.1 ≠ b) : L.mem (usrReg st c s rl) b = L.mem s b :=
  (usrReg_writes hc hr s).mem_eq hb (fun ⟨p, hp, e⟩ => hn p hp e.symm)

/-- A written register reads its value (the indices are distinct and `< 37`). -/
theorem usrReg_mem_in {c : U64} (hc : TcbAddr c) {rl : List (U64 × U64)} (hr : ∀ p ∈ rl, p.1.val < 37)
    (hnd : (rl.map Prod.fst).Nodup) (s : S) {p : U64 × U64} (hp : p ∈ rl) : L.mem (usrReg st c s rl) (Endp.regA c p.1) = p.2 := by
  have hal : ∀ r : U64, r.val < 37 → Aligned (Endp.regA c r) := fun r hr' => by
    have := Endp.regA_val hc (i := r) hr'
    have := hc.align
    unfold Aligned; omega
  have inj : ∀ r r' : U64, r.val < 37 → r'.val < 37 → Endp.regA c r = Endp.regA c r' → r = r' := fun r r' h1 h2 e => by
    have a := Endp.regA_val hc (i := r) h1
    have b := Endp.regA_val hc (i := r') h2
    have := congrArg UScalar.val e
    exact UScalar.eq_of_val_eq (by omega)
  induction rl generalizing s with
  | nil => exact absurd hp List.not_mem_nil
  | cons q l ih =>
    obtain ⟨r, v⟩ := q
    rw [List.map_cons, List.nodup_cons] at hnd
    have hr' : ∀ x ∈ l, x.1.val < 37 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp only [usrReg]
      rw [usrReg_mem_out hc hr' (L.wr s (Endp.regA c r) v) (hal _ (hr _ List.mem_cons_self))
        (fun x hx e => hnd.1 (List.mem_map.2 ⟨x, hx, inj _ _ (hr' x hx) (hr _ List.mem_cons_self) e⟩))]
      exact L.mem_wr_same (hal _ (hr _ List.mem_cons_self))
    · simp only [usrReg]
      exact ih hr' hnd.2 _ hp'

/-- **Writes that touch no `OS` slot word keep every `OS` slot word** (the words of a page the user step writes). -/
theorem OSKeep.ofApart {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s s' : S} {F : U64 → Prop} (w : WritesIn st s s' F)
    (hF : ∀ b, F b → ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32)) : OSKeep st OS s s' := by
  intro y hy
  have hf := hO.fit y hy
  have v : ∀ o : U64, o.val < 32 → (core.num.U64.wrapping_add y o).val = y.val + o.val := fun o ho => wadd_val (by omega)
  refine ⟨w.mem_eq (hO.al0 hy) (fun h => hF _ h y hy ⟨le_refl _, by omega⟩), ?_, ?_, ?_⟩
  · exact w.mem_eq (hO.al hy (by simp) (by simp)) (fun h => hF _ h y hy ⟨by rw [v 8#u64 (by simp)]; simp <;> omega, by rw [v 8#u64 (by simp)]; simp <;> omega⟩)
  · exact w.mem_eq (hO.al hy (by simp) (by simp)) (fun h => hF _ h y hy ⟨by rw [v 16#u64 (by simp)]; simp <;> omega, by rw [v 16#u64 (by simp)]; simp <;> omega⟩)
  · exact w.mem_eq (hO.al hy (by simp) (by simp)) (fun h => hF _ h y hy ⟨by rw [v 24#u64 (by simp)]; simp <;> omega, by rw [v 24#u64 (by simp)]; simp <;> omega⟩)

end

end Fl4ProofsA64.P3
