-- GENERATED from Fl4Proofs/P2/AccessNbwLP.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the NBWait local path as an `E2E.LocalPath` value (line P2-NBW)

`nbw_localPathG` (`syscall.handle_nbwait_local`, syscall number `number`, notification `n`), assembled as the I/O
port path's `io_localPathG` / `io_localPathG2` (`P2/ProgGenIoLP.lean`, `P2/IoOnce.lean`) from the per-path
obligations: `obl` = `nbw_pathObl`, `side` = `nbw_pathSide`, `once` = `nbw_readOnce`, `total` = `nbw_total`, with
`Pre` any `P` giving `NbwPre`, the I/O port path's sets `IoRS` / `IoWS` / `IoDS`, and the generated tree
`R.syscall.handle_nbwait_local number n` (`P2/ProgGenNbLP.lean`: `isProg` by `IsProg.on (nbw_isProg …)`,
`NoZero` by `nbw_noZero`).

* `nbw_total`: P0's totality of the body;
* `nbw_dec_guardRS`: a run declining at `s` runs at every alternative `s'` on the store guarded to `IoRS s`
  (reads; writes unguarded) as on `st`, as InvOnce's `inv_dec_guardRS`: `guardD` with `NbwMidD` from `IoOnceB`'s
  `IoMidR` (`io_alt_midR`), the found slot by `IoPre.lookup_alt` (the walk at the alternative ends where the
  entry's ends) and `NbwPre.found_lk` (fl4-sync locked it), `n`'s `SC` once `n` is unbound or bound to the caller
  (`BOUND_TCB` is gate-owned, so the alternative reads the entry's value);
* `nbw_readOnce`: **`ReadOnce`**: an accepting entry runs on `guard st (IoRS s) (IoWS s)` (`nbw_acc`), so does every
  alternative (`interp_agree`); a declining entry's alternatives run on the store guarded to `IoRS s`
  (`nbw_dec_guardRS`); a guarded run reads no racy word (`once_of_guardG`: `IoRS` holds no user word). Unlike the
  I/O port path (`IoOnce`), no tree walk is needed: the slot the walk ends on is one fl4-sync locked;
* `nbw_pathSide`: `PathSide` (`read_aligned`: accepting entries by `nbw_acc` and `interp_agree`, declining ones
  `nbw_ra_dec`);
* **`nbw_localPathG`**: the `E2E.LocalPath` value.

Premises: `hA` (Arch totality), `hK` [J] (`RegionOK`), `hU` [J] (`UserOK`), `hLA` [J] (`IoLayA`), `hm` [P]
(`MasksWr`), `hPE` (`Pre` gives `NbwPre`, whose fields are the entry facts), `hmA` [J] (`ko`'s memory `m0` agrees
with the entry on every TCB's `AFFINITY`), `huf` [J] (`PathSide.user_free`).

AArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the value is `nbw_localPathG`; the prefix
writes `NEXT_IP - 4`; the program premise is `P2/NbwProg.lean` (line P2-A64T).
-/
import Fl4ProofsA64.P2.AccessNbwMv
import Fl4ProofsA64.P2.OnceGuard
import Fl4ProofsA64.P2.PathAgree
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW own RegionOK fld oAFFINITY GateField TimerField)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64}
variable {A : Type} {ar : machine.Arch A} {number : I64}

/-- P0's totality of the body. -/
theorem nbw_total (hA : P0.ArchTotal ar) (number : I64) (n : U64) (s : S) (a : A) :
    ∃ r, syscall.handle_nbwait_local st ar s a number n = ok r := by
  obtain ⟨r, e, -⟩ := spec_ex_fd (P0.syscall.handle_nbwait_local.p0 st ar s a number n L.total hA)
  exact ⟨r, e⟩

set_option maxHeartbeats 1000000 in
/-- **A run declining at `s` runs at every alternative on the store guarded to `IoRS s`** (module docstring). -/
theorem nbw_dec_guardRS (hA : P0.ArchTotal ar) {s s' : S} (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {r0 r : Bool × S × A} (h0 : syscall.handle_nbwait_local st ar s a number n = ok r0)
    (hr0 : r0.1 ≠ true) (h : syscall.handle_nbwait_local st ar s' a number n = ok r) :
    syscall.handle_nbwait_local (guard st (IoRS (st := st) K Locks s) (fun _ => True)) ar s' a number n = ok r := by
  have hr : r.1 ≠ true := fun e => by
    obtain ⟨b1, z, c⟩ := r
    change b1 = true at e
    subst e
    exact nbw_alt_not_acc hA P Al h0 hr0 h
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]
    exact G.m _ (P.io.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])).1
  have hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      IoRS (st := st) K Locks s (L.nodeAt s' (L.cpu s') o) ∧ True := fun o h1 h2 =>
    ⟨by rw [G.node]; exact (P.io.nd (Locks := Locks) o h1 h2).1, trivial⟩
  have rnx := (P.io.reg (Locks := Locks) (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])).1
  refine syscall.handle_nbwait_local.guardD (gS := guard st (IoRS (st := st) K Locks s) (fun _ => True)) ar hNd
    ?_ (by rw [hcur]; exact rnx) trivial (fun nx s1 s2' a1 e0 e1 e2 => ?_) hr h
  · rw [hcur]
    exact (P.io.home (Locks := Locks) (off := 3456#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField])).1
  -- the alternative's post-prefix facts
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [Al.cpu]; exact P.io.np.ksb Al.ksb
  have hcT' : L.curW s' ∈ T := by rw [hcur]; exact P.io.cT
  have w' := prefix_writes ar hA P.io.tp hN' hcT' e1 e2
  rw [hcur] at e0 e1 ⊢
  obtain ⟨C, sl, M⟩ := io_alt_midR hA P.io Al e1 e2
  -- the entry's prefix, with the same values
  rw [reg_ok, G.m _ rnx] at e0
  obtain rfl := ok_inj_ff e0
  rw [set_reg_ok'] at e1
  obtain rfl := ok_inj_ff e1
  have es1 := set_reg_ok' (L := L) s (L.curW s) layout.reg.FAULT_IP
    (core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 4#u64)  -- a64: 2#u64->4#u64
  obtain ⟨⟨s2, a2⟩, eu, -⟩ := spec_ex_fd (P0.sched.update_timestamp.p0 st ar
    (L.wr s (regA (L.curW s) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a L.total hA)  -- a64: 2#u64->4#u64
  obtain ⟨-, G2⟩ := P.io.ag_prefix G eu e2
  have w := prefix_writes ar hA P.io.tp P.io.np P.io.cT es1 eu
  have keep' := P.io.keep_alt G hcur w'
  -- `n`'s `BOUND_TCB` at the alternative is the entry's
  obtain ⟨⟨Q, Rq, hq⟩, -, -, -, -⟩ := P.io.bxi
  obtain ⟨n64, nf⟩ := P.nfit
  have hbt : InW n 64 (ntfnBtA n) := by
    unfold ntfnBtA; rw [InW, wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have abt : Aligned (ntfnBtA n) := by
    unfold Aligned ntfnBtA; rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have ebt : L.mem s2' (ntfnBtA n) = L.mem s (ntfnBtA n) :=
    (G2.m _ P.nbt).trans (pre_out w P.io.np hq.cur P.io.cT P.io.tp (P.nout _ hbt abt))
  refine ⟨C, sl, NbwMidD.ofR M (fun y hy => ?_) P.nbt (fun hb => (P.nw (by rw [← ebt]; exact hb)).1)⟩
  rw [G2.m _ (P.io.reg (Locks := Locks) (by simp [layout.reg.CAP])).1] at hy
  exact P.found_lk w (P.io.lookup_alt Al G2 w keep' hy)

/-- **`ReadOnce` for the NBWait path** (module docstring). -/
theorem nbw_readOnce (hA : P0.ArchTotal ar) {p : SProg Bool} {P : S → Prop}
    (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hp : IsProgOn (fun m s a => syscall.handle_nbwait_local m ar s a number n) ar st
      (AltOf st P (IoRS (st := st) K Locks) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user)) p) (hz : NoZero p)
    (hm : ∀ s a v, st.frame_masks (L.wr s a v) = st.frame_masks s) :
    ReadOnce st ar p (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) P (IoRS (st := st) K Locks) := by
  have hpb : ∀ (m : machine.Store S), Narrow st m → ∀ x, AltOf st P (IoRS (st := st) K Locks) (OwnMap.cls K)
      (OwnMap.ko K m0) (· ∈ K.user) x → ∀ a, syscall.handle_nbwait_local m ar x a number n = interp m ar p x a :=
    fun m N x hG a => hp m N x hG a
  intro s s' a r hE Al h
  by_cases hac : ∃ s1 a1, syscall.handle_nbwait_local st ar s a number n = ok (true, s1, a1)
  · obtain ⟨s1, a1, h0⟩ := hac
    have hg := nbw_acc (Locks := Locks) hA (hPE s hE) h0
    rw [hpb _ (Narrow.guard _ _ _) s (AltOf.pre hE) a] at hg
    obtain ⟨s1', hg'⟩ := interp_agree hm (fun w hw => hw.1) (fun w hw => hw.1) p hz s s' a true s1 a1
      Al.ksb Al.cpu Al.masks Al.read hg
    exact once_of_guardG (fun q hq => hq.2.1) p hz ∅ ∅ s' a _ hg'
  · obtain ⟨⟨b0, z0, c0⟩, h0⟩ := nbw_total (st := st) hA number n s a
    have hr0 : b0 ≠ true := fun e => hac ⟨z0, c0, by rw [h0, e]⟩
    have hg := nbw_dec_guardRS hA (hPE s hE) Al h0 hr0 ((hpb _ (Narrow.self st) s' ⟨s, hE, Al⟩ a).trans h)
    rw [hpb _ (Narrow.guard _ _ _) s' ⟨s, hE, Al⟩ a] at hg
    exact once_of_guardG (fun q hq => hq.2.1) p hz ∅ ∅ s' a _ hg

/-- **`PathSide` for the NBWait path** (module docstring). -/
theorem nbw_pathSide (hA : P0.ArchTotal ar) (hK : RegionOK K) (hLA : IoLayA K)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {p : SProg Bool}
    (hp : IsProgOn (fun m s a => syscall.handle_nbwait_local m ar s a number n) ar st
      (AltOf st P (IoRS (st := st) K Locks) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user)) p) (hz : NoZero p)
    (hm : ∀ s a v, st.frame_masks (L.wr s a v) = st.frame_masks s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    PathSide st (fun m s a => syscall.handle_nbwait_local m ar s a number n)
      (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) Locks P
      (IoRS (st := st) K Locks) (IoWS (st := st) K Locks) (IoDS (st := st)) := by
  have hpb : ∀ (m : machine.Store S), Narrow st m → ∀ x, AltOf st P (IoRS (st := st) K Locks) (OwnMap.cls K)
      (OwnMap.ko K m0) (· ∈ K.user) x → ∀ a, syscall.handle_nbwait_local m ar x a number n = interp m ar p x a :=
    fun m N x hG a => hp m N x hG a
  refine ⟨fun s s' a r hE Al h => ?_, fun s x _ hx => hx.1, fun x hx => ?_, huf⟩
  · by_cases hac : ∃ s1 a1, syscall.handle_nbwait_local st ar s a number n = ok (true, s1, a1)
    · obtain ⟨s1, a1, h0⟩ := hac
      have hg := nbw_acc (Locks := Locks) hA (hPE s hE) h0
      rw [hpb _ (Narrow.guard _ _ _) s (AltOf.pre hE) a] at hg
      obtain ⟨s1', hg'⟩ := interp_agree hm (fun w hw => hw.1) (fun w hw => hw.1) p hz s s' a true s1 a1
        Al.ksb Al.cpu Al.masks Al.read hg
      have hs := interp_to (st := st) (st' := st) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl rfl rfl p hz s' a _ hg'
      show syscall.handle_nbwait_local _ ar s' a number n = ok r
      rw [hpb _ (Narrow.self st) s' ⟨s, hE, Al⟩ a, hs] at h
      rw [hpb _ (Narrow.guard _ _ _) s' ⟨s, hE, Al⟩ a, ← h]
      exact interp_mono (fun _ hw => hw.1) (fun _ _ => trivial) p hz s' a _ hg'
    · obtain ⟨⟨b0, z0, c0⟩, h0⟩ := nbw_total (st := st) hA number n s a
      have hr0 : b0 ≠ true := fun e => hac ⟨z0, c0, by rw [h0, e]⟩
      exact nbw_ra_dec hA (hPE s hE) Al h0 hr0 h
  · by_contra hn
    exact hx (ko_unaligned hK hLA hn)

/-- **The NBWait local path** (module docstring). -/
noncomputable def nbw_localPathG (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOK K)
    (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64) (n : U64) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := nbwBody S number n
  p := R.syscall.handle_nbwait_local number n
  Acc := fun b => b = true
  Locks := Locks
  Pre := P
  RS := IoRS (st := st) K Locks
  WS := IoWS (st := st) K Locks
  DS := IoDS (st := st)
  isProg := IsProg.on (nbw_isProg S number n) ar st _
  obl := nbw_pathObl hA hK hU hLA hPE hmA
  side := nbw_pathSide hA hK hLA hPE (IsProg.on (nbw_isProg S number n) ar st _) (nbw_noZero number n) hm huf
  once := nbw_readOnce hA hPE (IsProg.on (nbw_isProg S number n) ar st _) (nbw_noZero number n) hm
  total := fun s a => nbw_total hA number n s a
  masks := hm

end

end Fl4ProofsA64.P2.PathObl
