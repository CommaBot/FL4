/-
# P2 (P2-A64S gen 6, AArch64): `hRR` discharged — `sl_localPathG2`

* **`sl_rr_once`**: `SlRROnce` (P2/SlOnceT.lean) at the `Pre` states of `sl_localPathG` (x86_64 `SlOnceR3`'s): the
  prefix by `sl_pre_once` at the entry state itself (`Alt.refl`), the accepted ReplyRecv fast path by `rr_acc_once`
  (P2/SlOnceR2.lean) on `SlRS s ∧ NU K` / `SlWS s ∧ NU K`, its facts the meet of `SlPre`'s `RrAcc` (`toNB`) and
  `rrAccNB_nu`, the receiver running no VCPU by `RunVcpuInv` (`rr_rv0`).
* **`sl_localPathG2`**: `sl_localPathG` (P2/ProgGenSyLP.lean) without `hro` [W]: `ReadOnce` by `sl_hro` with
  `hRR := sl_rr_once`. Premises: `sl_localPathG`'s others (`hSt` [P], `hA`, `hK` [J], `hX` [J], `hU` [J], `hm` [P],
  `hSe` [J], `hUu` [J], `a0`, `hPE` (`SlPreB`), `hEj` (`SlEntJ`), `hHj` (`SlHereJ`), `hAk` (`SlAccK`), `huf` [J]) and
  the new **`hNk` [J]** (`SlNUK` at every `Pre` state, P2/SlNUA.lean). No [W].
-/
import Fl4ProofsA64.P2.SlOnceR2
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **`hRR` holds** at the `Pre` states of `sl_localPathG` (module docstring). Premises: as `sl_hro`'s, but `hRR`. -/
theorem sl_rr_once (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) :
    SlRROnce st ar P Locks n found K := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hSe
  subst e0; subst e1; subst e2; subst e3; subst e4; subst e5
  intro s a s1 a1 hP hS h0
  have F := slOF_of ar hSt hA hK hX hUu a0 (hPE s hP) (hEj s hP) (hHj s hP) (hAk s hP) (hNk s hP)
  have E := F.E
  have hp : ∀ (mm : machine.Store S) (x : S) (a : A),
      syscall.handle_syscall_local mm ar x a n found = interp mm ar (R.syscall.handle_syscall_local n found) x a :=
    fun mm x a => congrFun (congrFun (sl_isProg S n found A ar mm) x) a
  have h := h0
  rw [hp] at h
  obtain ⟨rp, ep⟩ := found
  refine sl_pre_once (R0 := SlRN (st := st) K Locks s) (W0 := NU K) (fun q hq => ⟨hq.1, hq.2.2⟩)
    (fun q hq => hq.2) hA E.hT E.hN E.hcT (sl_alt_preDec ar F (Alt.refl s)) (sl_alt_hhd ar hA F (Alt.refl s)) h
    (fun hS' => absurd hS' hS) ?_
  intro _ X a1' LP h' Wd
  have hf : fastpath.reply_recv_found st ar X a1' (L.curW s) rp ep = ok (true, s1, a1) := by
    have h'' := h'
    rw [R.fastpath.reply_recv_found_eq] at h''
    obtain ⟨⟨b', s', a'⟩, hv, e⟩ := bind_shape h''
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact hv
  have hX' := F.B.rx
  have hc0 := E.hSt.1
  refine rr_acc_once ar (R := SlRN (st := st) K Locks s) (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q)
    (fun q hq => ⟨hq.1, hq.2.2⟩) (fun q hq => hq.2.2) hA (E.hI a X a1' LP) (E.hPl hS a X a1' LP)
    (E.hrz hS a X a1' LP) (E.hy0r hS a X a1' LP)
    (fun u usc C => rr_rv0 ar (E.hRV a X a1' LP) (E.hPl hS a X a1' LP u usc C).hu C) (E.hAs a X a1' LP)
    (fun u usc C => (F.P.hRWrG hS a X a1' LP u usc C).toNB.meet (rrAccNB_nu ar hA F hS LP C))
    (fun u usc C => ?_) hf h' Wd
  have hw := E.hSu hS a X a1' LP u usc C
  have nSt : NU K (stA (L.curW s)) := by
    rw [stA_eq]; exact nu_tcb hX' hc0 (o := 3328#u64) (by simp) (by simp) (by simp)
  have nBl : NU K (blockA (L.curW s)) := nu_tcb hX' hc0 (o := 3336#u64) (by simp) (by simp) (by simp)
  have nSu : NU K (stA u) := by rw [stA_eq]; exact nu_tcb hX' hw.1 (o := 3328#u64) (by simp) (by simp) (by simp)
  exact
    { tR := SWr.of_W (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.1, nSt⟩
      tN := SWr.of_W (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.1, nSt⟩
      tB := fun _ _ => gst_write (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.1, nSt⟩
      bl := fun _ => gst_write (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.2.1, nBl⟩
      uI := SWr.of_W (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.2.2, nSu⟩
      uR := SWr.of_W (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.2.2, nSu⟩
      uN := SWr.of_W (W := fun q => SlWS (st := st) K Locks s q ∧ NU K q) ⟨hw.2.2.2.2, nSu⟩ }

/-- **The syscall entry beside the gate as a local path, `IsProg` / `NoZero` / `ReadOnce` discharged**
(`sl_localPathG` with `hro := sl_hro … (sl_rr_once …)`; module docstring). New premise: `hNk` [J]. -/
noncomputable def sl_localPathG2 (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (hK : RegionOK K) (hX : RegionOKX K) (hU : Fl4ProofsA64.P2.E2E.UserOK K) (hm : Fl4ProofsA64.P2.E2E.MasksWr st)
    (hSe : SlSets K T Rp Scs Nt H Z) (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A)
    {P : S → Prop} (hPE : ∀ s, P s → SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hEj : ∀ s, P s → SlEntJ (st := st) K Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) K Z Scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar K Locks found s)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) K Locks (L.wr s b v) = SlRS (st := st) K Locks s ∧
        SlWS (st := st) K Locks (L.wr s b v) = SlWS (st := st) K Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hNk : ∀ s, P s → SlNUK (L := L) K s) :
    Fl4ProofsA64.P2.E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  sl_localPathG ar hSt hA hK hX hU hm hSe hUu a0 hPE hEj hHj hAk huf
    (sl_hro ar hSt hA hK hX hm hSe hUu a0 hPE hEj hHj hAk hNk
      (sl_rr_once ar hSt hA hK hX hSe hUu a0 hPE hEj hHj hAk hNk))

end

end Fl4ProofsA64.P2.PathObl
