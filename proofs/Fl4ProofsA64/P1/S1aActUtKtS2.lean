import Fl4ProofsA64.P1.S1aActUtKtAdd
import Fl4ProofsA64.P1.S1aStepR2KBoot

/-!
P1 (aarch64, Wave 33 slot 4, kernel-table chain 2): **the Retype state's chain over the heap with `S2`'s own kernel table, and `growChain` at `AR1`.**

`S2`'s arch `AR1` has the table descriptor `L0[256]`, so a decode over `AR1` needs the chain with `Kt = {KTb}` (`ut_growChain` of W32 ran over `witArA` for want of it).

* **`ut_chainK1`**: the chain with `DelIn` at `w1`, over `KtH w1H {KTb}`.
* **`ut_chainK`**: the same at the Retype state `witSuN mn mu …` (`S1aChainD.ofDFB` over the nine message words).
* **`ut_growChainK`**: every premise of `untyped.decode.growChain` at the Retype state over `AR1`. **Conditional** like `ut_growChain` (`new_type` is not pinned here); `S1aActUtClosed` closes it.

Premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {mn mu r mt sl : U64} {uw : U64 → U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "S1" => w1S KB IB 1 r wNow mt sl uw
local notation "SU" => witSuN mn mu r wNow mt sl uw
local notation "SLU" => (bwv (RRb + 32 * 53))

/-- The typing predicate of the chain at `S2` (as in `s2_s1aChainD`). -/
abbrev utTyK (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) : BS → Prop := fun q =>
  VsTyR bst KB (PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)) ∅ w1Tb w1Lv q ∧
    S2TyR bst Wit2.ar1_plat.ipa (PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)) ∅ ∅ Re bits q

/-- The kernel table lies in the kernel window. -/
theorem ut_ktWin : ∀ q ∈ ({bwv KTb} : Set U64),
    layout.PPTR_BASE.val ≤ q.val ∧ q.val + 4096 ≤ layout.PPTR_TOP.val := by
  intro q hq
  rw [ktv hq]
  have e1 := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  have e2 := Fl4ProofsA64.P0.Consts.layout.PPTR_TOP.val_eq
  rw [e1, e2]
  norm_num

/-- **The chain at `w1` with the kernel table.** -/
theorem ut_chainK1_pp (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64, Pp = PoolSet bst Set.univ S1 ∧
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) S1 := by
  obtain ⟨Pp, hPp, R, sep, hik⟩ := w1K_s1aStepEntryK_pp lay1 Re bits (fun _ => 1) n (r := r) (now := wNow) (mt := mt)
    (sl := sl) (uw := uw)
  have X := w1K_out (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have Bd := w1K_bundleU lay1 Wit2.ar1_total Wit2.ar1_plat canon1.1 Re bits (r := r) (now := wNow) (mt := mt)
    (sl := sl) (uw := uw)
  have col := w1_column lay1 Set.univ (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have C0 : S1aArmCol bst H1 (bootCs 1) (w1OS KB IB 1) ∅ w1Ub S1 :=
    { «case» := col.1.1, kb := col.2.1, nt := col.2.2.2.2, pool := col.2.2.1, vh := fun _ h => h.elim }
  have K0 : S1aCapCol bst H1 (w1OS KB IB 1) w1Ub S1 :=
    ⟨w1_ubFr lay1, w1_userOffFr lay1, w1_frameOK lay1⟩
  have blk := BlkOK.addOther X.addOKP (w1H_ok lay1)
    (w1_bxi (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1).blk
  have ts : TcbSlotsOS (HK).tcbs (w1OS KB IB 1) := by
    rw [X.addOKP.tcbs_eq (by simp)]; exact w1_tcbSlots lay1
  exact ⟨Pp, hPp,
    { ch := S1aChain.ofParts Bd.del.del (w1_frUb lay1) (VcCap.bootG (w1_caps lay1)) Bd.sys Bd.sym blk lay1.w0.nc0 ts
        Bd.hks (S1aArmCol.addKt X C0) (S1aCapCol.addKt X K0) (w1_devFrAl lay1) R sep hik
      I := Bd.del }⟩

/-- `ut_chainK1_pp` without the value of the pool pages. -/
theorem ut_chainK1 (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) S1 := by
  obtain ⟨Pp, -, h⟩ := ut_chainK1_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  exact ⟨Pp, h⟩

/-- **The kernel table's placement at the Retype state.** -/
theorem ut_ktOut : KtOut bst H1 (bootCs 1) (w1OS KB IB 1) ∅ w1Ub {bwv KTb} SU := by
  have X := w1K_out (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have ek : bL.ksb SU = bL.ksb S1 := (s2_dfb_lv (c0 := WitMsg.retypeN mn mu)).2.ksb
  refine
    { al := X.al, fits := X.fits, nz := X.nz, fresh := X.fresh, disj := X.disj
      nodes := fun q hq c hc => ?_, ks := fun q hq => by rw [ek]; exact X.ks q hq
      ut := fun q hq u hu p b i d e => X.ut q hq u hu p b i d (by rw [← ut_osKeep hu]; exact e)
      os := X.os, vc := X.vc, ub := X.ub }
  have en : bL.nodeBase SU c = bL.nodeBase S1 c := by simp only [LawfulStore.nodeBase, ek]
  rw [en]; exact X.nodes q hq c hc

/-- **The chain with `DelIn` at the Retype state over the heap with `S2`'s kernel table.** -/
theorem ut_chainK_pp (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp Ub' : Set U64, Ub' ⊆ w1Ub ∧
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) SU ∧ Pp = PoolSet bst Set.univ S1 := by
  obtain ⟨Pp, hPp, D⟩ := ut_chainK1_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have X := w1K_out (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have X2 := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have P := SysPlace.addKt X (w1_sysPlace0 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 canon1.1
    canon1.2.1 canon1.2.2) ut_ktWin
  have sys := s2_sys (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have blk := BlkOK.addOther X2.addOKP (w1H_ok lay1)
    (s2_bxi (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).blk
  obtain ⟨Ub', hUb, D'⟩ := S1aChainD.ofDFB D P (DFB.addKt X (s2_dfb_lv (c0 := WitMsg.retypeN mn mu)).1)
    ⟨SysL.addKt X2 sys.1, SymL.addKt X2 sys.2⟩ blk
  exact ⟨Pp, Ub', hUb, D', hPp⟩

/-- `ut_chainK_pp` without the value of the pool pages. -/
theorem ut_chainK (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp Ub' : Set U64, Ub' ⊆ w1Ub ∧
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) SU := by
  obtain ⟨Pp, Ub', hUb, D, -⟩ := ut_chainK_pp (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  exact ⟨Pp, Ub', hUb, D⟩

/-- **`DecPre` at the Retype state over the heap with the kernel table.** -/
theorem ut_decPreK : DecPre bst (HK).tcbs (bootCs 1) (HK).omega (HK) (HK).frame (HK).replies (HK).scs (HK).ntfns
    (HK).scBits w1U (H1).scs SU (.Untyped (bwv UTb) 20#u64 0#u64 false) witExtra := by
  have X := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have A := X.addOKP
  have D := ut_decPre (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have blk := BlkOK.addOther A (w1H_ok lay1)
    (s2_bxi (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).blk
  have eT : (HK).tcbs = (H1).tcbs := A.tcbs_eq (by simp)
  refine
    { bxi := blk.bxi, csc := D.csc, cap := CapOK.addKt X D.cap
      extra := fun s' w x hx hne => WP.spec_mono (D.extra s' w x hx hne) fun c h => CapOK.addKt X h
      run := D.run, act := D.act, hcsc := D.hcsc, cb := by rw [eT]; exact D.cb
      user := fun b hb => ?_, rv := by rw [eT]; exact D.rv, nvm := D.nvm }
  obtain ⟨h1, h2, h3⟩ := D.user b hb
  refine ⟨by rw [eT]; exact h1, fun hΩ => ?_, fun e he => h3 e (he.imp (fun h => (A.some_ne (by simp)).1 h)
    fun h => (A.some_ne (by simp)).1 h)⟩
  rcases A.omega_other hΩ with g | ⟨-, q, hq, g1, g2⟩
  · exact h2 g
  · have off := X.ut q hq SLU slu_mem (bwv UTb) 20#u64 0#u64 false wit_capU
    have v : (bwv UTb).val = UTb := bwv_val (by norm_num)
    have z : (20#u64 : U64).val = 20 := rfl
    rw [v, z] at off
    have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
    have e20 : (2 : Nat) ^ 20 = 1048576 := by norm_num
    obtain ⟨-, u1, u2⟩ := hb
    omega

/-- **`SysPlace` at the Retype state over the heap with the kernel table.** -/
theorem ut_sysPlaceK :
    SysPlace bst HK (bootCs 1) (HK).frame (HK).replies (HK).ntfns (w1OS KB IB 1) SU witExtra SLU :=
  SysPlace.addKt ut_ktOut ut_sysPlace ut_ktWin

/-- **Every table word is owned**: the boot tables as before, the kernel table as a kernel table. -/
theorem ut_hownK : ∀ b, PtW (w1Pt ∪ {bwv KTb}) b → S1aRetypeWordOwner bst HK (w1OS KB IB 1) {bwv KTb} SU b := by
  have X := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  rintro b ⟨p, hp | hp, o, ho, h8, rfl⟩
  · obtain ⟨t, k, obj, inside, ⟨mem, -⟩ | held⟩ := ut_hown (r := r) (mt := mt) (sl := sl) (uw := uw) _
      ⟨p, hp, o, ho, h8, rfl⟩
    · exact mem.elim
    · exact ⟨t, k, X.hg _ _ obj, inside, Or.inr held⟩
  · have obj : HK p = some (.other 12) :=
      Heap.add_of_mem (H := H1) (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) hp
    exact ⟨p, _, obj, inObjWord (X.heapOK (w1H_ok lay1)) obj (by simpa [HKind.bits] using ho), Or.inl ⟨hp, rfl⟩⟩

set_option maxHeartbeats 16000000 in
/-- **`untyped.decode.growChain` at the Retype state over `AR1`** (module docstring; conditional). -/
theorem ut_growChainK_pp (Re bits : U64 → Nat) (n : U64) (a : WA) (lbl len buf : U64) :
    ∃ Pp Ub', Ub' ⊆ w1Ub ∧
      (untyped.decode bst AR1 SU a lbl len SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) buf witExtra ⦃ _ q _ =>
        ∃ (H' : Heap) (OS' : Set U64),
          (∃ (H1' : Heap) (OS1 : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
              S1aRtIn bst HK (bootCs 1) (w1OS KB IB 1) w1U (H1).scs SU
                (IB : U64).val ((IB : U64).val + 1 * 8192) SLU (bwv UTb) 20#u64 0#u64 false witExtra
                H1' H' OS1 s1 q lo hi aligned nt us dest off win ∧
              OS' = s1aRtSlots OS1 false nt us aligned win ∧
              ((nt.val = 2 ∨ nt.val = 3) → H1' = HK →
                ∃ (Hr' Ac' : Set U64), S1aChainD bst AR1 H' (bootCs 1) OS' ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp
                  (insert (bwv KTb) w1Tb) Hr' ∅ {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
                  (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q (utTyK r mt sl uw Re bits) q)) ∨
          (H' = HK ∧ OS' = w1OS KB IB 1 ∧ q = SU) ⦄) ∧ Pp = PoolSet bst Set.univ S1 := by
  obtain ⟨Pp, Ub', hUb, D0, hPp⟩ := ut_chainK_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  refine ⟨Pp, Ub', hUb, ?_, hPp⟩
  have X := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have eT : (HK).tcbs = (H1).tcbs := X.addOKP.tcbs_eq (by simp)
  have hsp : SlotPlaced HK (w1OS KB IB 1) := fun x hx => by
    obtain ⟨h1, q, k, hq, rest⟩ := w1_slotPlaced lay1 x hx
    exact ⟨h1, q, k, X.hg _ _ hq, rest⟩
  exact untyped.decode.growChain Wit2.ar1_total (w1Ar_ktab Wit2.witArA) (Ac0 := (H1).scs) D0 ut_decPreK
    ut_sysPlaceK ((capA_eq _ _).trans (congrArg ok wit_capU)) rfl ut_poolNamed (fun b hb => (hUb hb).1) hsp
    (fun _ _ => by rw [eT]; exact ut_hresT) (fun _ _ v hv => hv.elim) ut_hownK a lbl len buf

/-- `ut_growChainK_pp` without the value of the pool pages. -/
theorem ut_growChainK (Re bits : U64 → Nat) (n : U64) (a : WA) (lbl len buf : U64) :
    ∃ Pp Ub', Ub' ⊆ w1Ub ∧
      untyped.decode bst AR1 SU a lbl len SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) buf witExtra ⦃ _ q _ =>
        ∃ (H' : Heap) (OS' : Set U64),
          (∃ (H1' : Heap) (OS1 : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
              S1aRtIn bst HK (bootCs 1) (w1OS KB IB 1) w1U (H1).scs SU
                (IB : U64).val ((IB : U64).val + 1 * 8192) SLU (bwv UTb) 20#u64 0#u64 false witExtra
                H1' H' OS1 s1 q lo hi aligned nt us dest off win ∧
              OS' = s1aRtSlots OS1 false nt us aligned win ∧
              ((nt.val = 2 ∨ nt.val = 3) → H1' = HK →
                ∃ (Hr' Ac' : Set U64), S1aChainD bst AR1 H' (bootCs 1) OS' ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp
                  (insert (bwv KTb) w1Tb) Hr' ∅ {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
                  (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q (utTyK r mt sl uw Re bits) q)) ∨
          (H' = HK ∧ OS' = w1OS KB IB 1 ∧ q = SU) ⦄ := by
  obtain ⟨Pp, Ub', hUb, g, -⟩ := ut_growChainK_pp (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n a lbl len buf
  exact ⟨Pp, Ub', hUb, g⟩

end

end Fl4ProofsA64.P3.Wit
