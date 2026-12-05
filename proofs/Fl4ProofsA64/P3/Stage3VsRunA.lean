/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the VSpace arms' scope members from the run and the record.** One theorem
per VSpace arm group:

* `JSyscallA.frameUnmap_runA`: `ARMPageUnmap` of a frame cap, every case (`frameUnmapS1/X/U`; the root kind of a
  Stage-2 frame cap is `.stage2`, else it is read off the spec's ASID table; `frameUnmapZ/S2Z` cannot occur, a mapped
  frame has a nonzero ASID).
* `JSyscallA.ptUnmap_runA`: `ARMPageTableUnmap` (`ptUnmapS1/X/U`; finality from the successful decode).
* `JSyscallA.ptMapS1_recA`: `ARMPageTableMap` into a Stage-1 root.
* `JSyscallA.frameMapS1_recA`, `JSyscallA.frameMapHi_runA`: `ARMPageMap` into a Stage-1 root / the high window.
* `JSyscallA.asidAssign_runA`: `ARMASIDPoolAssign`.

Open cases, as hypotheses: `ptr ∉ Z.S1` (`UnmPtA.nt`, the table map), Stage-2 tables (`ptr ∉ Z.T2`), a device
frame outside the kernel window (`hdev`).

**`ptr ∉ Z.S1` is strong**: `Retype` puts every new page table into `Z.S1` (`utS1NewA`, type 11) and the unmap arms
keep it there, so `ptMapS1_recA` covers no table made by `Retype`.

Named premises: [J] `JSyscallA`, `hcan` (high-window mapped tables), `hdev`. New module.
-/
import Fl4ProofsA64.P3.Stage3VsArmFactsA
import Fl4ProofsA64.P3.Stage3VsNoPreA
import Fl4ProofsA64.P3.Stage3VsDecFactsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}

theorem decodePool_programA (ar : machine.Arch A) (s : S) (a : A) {lbl len slot p base buf : U64}
    {block call cd fi : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} :
    syscall.decode_invocation st ar s a lbl len slot (.AsidPool p base) block call cd fi buf extra =
      vspace.decode st ar s a lbl len slot (.AsidPool p base) call buf extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
  {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
  {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}
variable (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) (hfm : A64FrameMasks st s)
variable (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
  s a σ m) (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
include hA hM hPl hfm J Q

set_option maxHeartbeats 1000000

/-- **`ARMPageUnmap` of a frame cap** (module docstring). -/
theorem JSyscallA.frameUnmap_runA (hlab : info.label = fl4_abi.label.ARMPageUnmap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev mp isEpt bB call bD : Bool} (K : ArchKeepsA ar AR) (hIpa : S2IpaE ar a)
    (hcap : capA st s slot = .Frame fp sz rt dev mp isEpt asid va) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD false buf extra Out := by
  have hwf : CapWfA (capA st s slot) := Q.F.cap.1
  rw [hcap] at hwf
  obtain ⟨-, -, ⟨-, -, hm1, -⟩, -⟩ := hwf
  cases mp with
  | false =>
    exact J.frameUnmapU_scopeA hA hM hPl hfm Q hlab (bB := bB) (bD := bD) (bF := false) (call := call) (fp := fp)
      (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (hcap := hcap)
  | true =>
    have h0 : asid ≠ 0#u64 := hm1 rfl
    have X : ∀ k : ExtRootKind, (isEpt = false → asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1) →
        (isEpt = true → k = .stage2) →
        ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
          (msgLenA info buf) slot bB call bD false buf extra Out := fun k hkA hk2 =>
      J.frameUnmapX_scopeA hA hM hPl hfm Q hlab (bB := bB) (bD := bD) (bF := false) (K := K) (hTO := J.tabS1)
        (hEO := J.tabExt) (hIpa := hIpa) (call := call) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz)
        (dev := dev) (isEpt := isEpt) (h0 := h0) (hcap := hcap) (k := k) (hkA := hkA) (hk2 := hk2)
    cases isEpt with
    | true => exact X .stage2 (fun h => by cases h) (fun _ => rfl)
    | false =>
      have S1 : (asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
            asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) →
          ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
            (msgLenA info buf) slot bB call bD false buf extra Out := fun hS1 =>
        J.frameUnmapS1_scopeA hA hM hPl hfm Q hlab (bB := bB) (bD := bD) (bF := false) (K := K) (hTO := J.tabS1)
          (call := call) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (h0 := h0)
          (hcap := hcap) (hS1 := hS1)
      rcases hk : asidRootKind σ (BitVec.ofNat 16 asid.val) with _ | k
      · exact S1 (Or.inl hk)
      by_cases hk1 : k = .stage1
      · exact S1 (Or.inr (by rw [hk, hk1]))
      exact X k (fun _ => ⟨hk, hk1⟩) (fun h => by cases h)

/-- **`ARMPageTableUnmap`** (module docstring). -/
theorem JSyscallA.ptUnmap_runA (hlab : info.label = fl4_abi.label.ARMPageTableUnmap) {ptr asid va : U64}
    {mp bB bC bD : Bool} (K : ArchKeepsA ar AR) (hIpa : S2IpaE ar a)
    (hcap : capA st s slot = .PageTable ptr mp asid va)
    -- open: Stage-2 tables (tracked in `Z.T2`)
    -- a Stage-2 table (`ptr ∈ Z.T2`) mapped on a Stage-2 / high root satisfies [J] `PtUniqT2A`; on a stale / Stage-1
    -- ASID it is the arm `ptUnmapT2Stale` (no premise: `VsUniqA.no_reach_stale`)
    (hT2 : mp = true → ptr ∈ Z.T2 → ∀ k, asidRootKind σ (BitVec.ofNat 16 asid.val) = some k → k ≠ .stage1 →
      PtUniqT2A st ar Z s a σ asid va ptr)
    -- [J] the canonical spec cap of a mapped high-window table (record edit #8b part C)
    (hcan : mp = true → 0xffff000000000000 ≤ va.val → c = absCapA (capA st s slot))
    {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  have hf : cdt.is_final_capability st s slot = ok true := by
    rw [hcap, decodePt_programA, hlab] at hdec
    unfold vspace.decode_page_table at hdec
    simp only [cur_thread_ok, bind_ok, bind_tc_ok] at hdec
    rw [if_pos trivial] at hdec
    obtain ⟨b, hb, h⟩ := bind_eq_ok hdec
    cases b
    · rw [if_neg Bool.false_ne_true] at h
      have := okinj h
      simp only [Prod.mk.injEq] at this
      cases this.1
    · exact hb
  cases mp with
  | false =>
    exact J.ptUnmapU_scopeA hA hM hPl hfm Q hlab (bB := bB) (bC := bC) (bD := bD) (bF := false) (ptr := ptr)
      (asid := asid) (va := va) (hcap := hcap) (hf := hf)
  | true =>
    by_cases hmem : ptr ∈ Z.T2
    · have hc : c = absCapA (capA st s slot) := by
        by_cases h : va.val < 0xffff000000000000
        · have e : CapEqA (.PageTable ptr true asid va) c := hcap ▸ Q.F.cap.2
          rw [hcap]; exact ptCanon_loA e h
        · exact hcan rfl (by omega)
      have Stl : (asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
            asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) →
          ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
            (msgLenA info buf) slot bB bC bD false buf extra Out := fun hS1 =>
        J.ptUnmapT2Stale_scopeA hA hM hPl hfm Q hlab (bB := bB) (bC := bC) (bD := bD) (bF := false) (K := K)
          (hTO := J.tabS1) (hEO := J.tabExt) (ptr := ptr) (asid := asid) (va := va) (hpT := hmem)
          (hcap := hcap) (hf := hf) (hS1 := hS1) (hcan := hc)
      rcases hk : asidRootKind σ (BitVec.ofNat 16 asid.val) with _ | k
      · exact Stl (Or.inl hk)
      by_cases hk1 : k = .stage1
      · exact Stl (Or.inr (by rw [hk, hk1]))
      exact J.ptUnmapT2_scopeA hA hM hPl hfm Q hlab (bB := bB) (bC := bC) (bD := bD) (bF := false) (K := K)
        (hTO := J.tabS1) (hEO := J.tabExt) (hIpa := hIpa) (ptr := ptr) (asid := asid) (va := va) (hpT := hmem)
        (hcap := hcap) (hf := hf) (k := k) (hkR := hk) (hkR1 := hk1) (hUniq := hT2 rfl hmem k hk hk1) (hcan := hc)
    have hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr :=
      J.ptMappedA Q.F.pin.habs (by rw [← Q.F.pin.hslot]; exact hcap) hmem
    have hc : c = absCapA (capA st s slot) := by
      by_cases h : va.val < 0xffff000000000000
      · have e : CapEqA (.PageTable ptr true asid va) c := hcap ▸ Q.F.cap.2
        rw [hcap]; exact ptCanon_loA e h
      · exact hcan rfl (by omega)
    have S1 : (asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
          asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) →
        ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
          (msgLenA info buf) slot bB bC bD false buf extra Out := fun hS1 =>
      J.ptUnmapS1_scopeA hA hM hPl hfm Q hlab (bB := bB) (bC := bC) (bD := bD) (bF := false) (K := K)
        (hTO := J.tabS1) (hEO := J.tabExt) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap)
        (hf := hf) (hS1 := hS1) (hcan := hc)
    rcases hk : asidRootKind σ (BitVec.ofNat 16 asid.val) with _ | k
    · exact S1 (Or.inl hk)
    by_cases hk1 : k = .stage1
    · exact S1 (Or.inr (by rw [hk, hk1]))
    exact J.ptUnmapX_scopeA hA hM hPl hfm Q hlab (bB := bB) (bC := bC) (bD := bD) (bF := false) (K := K)
      (hTO := J.tabS1) (hEO := J.tabExt) (hIpa := hIpa) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS)
      (hcap := hcap) (hf := hf) (k := k) (hkR := hk) (hkR1 := hk1) (hcan := hc)

/-- **`ARMPageTableMap` into a Stage-1 root** (module docstring). -/
theorem JSyscallA.ptMapS1_recA (hlab : info.label = fl4_abi.label.ARMPageTableMap) {ptr asid va : U64}
    {mp bB bC bD : Bool} (hcap : capA st s slot = .PageTable ptr mp asid va) {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capA st s x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capA st s x0 ≠ .HighVSpace p mp' asid)
    -- open (module docstring): every retyped table is already in `Z.S1`; Stage-2 tables
    (hnt : ptr ∉ Z.S1) (hT2 : ptr ∉ Z.T2) {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  have hmp : mp = false := by
    have h := hdec
    rw [hcap, decodePt_programA, hlab] at h
    have ne : fl4_abi.label.ARMPageTableMap ≠ fl4_abi.label.ARMPageTableUnmap := by
      rw [Ne, u64_eq_iffA]; simp [fl4_abi.label.ARMPageTableUnmap, fl4_abi.label.ARMPageTableMap]
    have bad : ∀ {m : Result (core.result.Result Unit error.Exc)} {e : error.SysError}, m = ok (.Err (.Sys e)) →
        (m >>= fun r => ok (r, s, a)) = ok (core.result.Result.Ok (), s', a') → False := fun {m e} hm h => by
      simp only [hm, bind_tc_ok, bind_ok] at h
      have := okinj h
      simp only [Prod.mk.injEq] at this
      cases this.1
    unfold vspace.decode_page_table at h
    simp only [cur_thread_ok, bind_ok, bind_tc_ok] at h
    rw [if_neg ne, if_neg (by simp), extra0_eqA hx0, bind_ok] at h
    by_cases h0 : x0 = 0#u64
    · rw [if_pos h0] at h; exact (bad rfl h).elim
    rw [if_neg h0] at h
    dsimp only at h
    by_cases hl : msgLenA info buf ≥ 2#u64
    swap
    · rw [if_neg hl] at h; exact (bad rfl h).elim
    rw [if_pos hl] at h
    cases mp
    · rfl
    · rw [if_pos rfl] at h; exact (bad rfl h).elim
  subst hmp
  have hH := J.ptHeapA Q.hOS hcap
  have hS2 : ptr ∉ S2PgE Z.X Z.T2 := by
    rintro (h | ⟨r, hr, h | h⟩)
    · exact hT2 h
    · exact (J.ptOffRootsA hH r (Or.inl hr)).1 h
    · exact (J.ptOffRootsA hH r (Or.inl hr)).2 h
  exact J.ptMapS1_runA hA hM hPl hfm Q hlab (hcap := hcap) (UP := J.unmPtA Q.hOS hcap hnt) (hS2 := hS2)
    (hY := fun h => (J.ptOffRootsA hH ptr (Or.inr h)).1 rfl) (hx0 := hx0) (hS1 := hS1) (hHi := hHi) (hdec := hdec)

/-- **`ARMPageMap` into a Stage-1 root** (module docstring). -/
theorem JSyscallA.frameMapS1_recA (hlab : info.label = fl4_abi.label.ARMPageMap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev mp bB call bD : Bool} (K : ArchKeepsA ar AR)
    (hcap : capA st s slot = .Frame fp sz rt dev mp false asid va)
    -- [J] a device frame lies in the kernel window
    (hdev : dev = true → (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val < 2 ^ 44) {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capA st s x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capA st s x0 ≠ .HighVSpace p mp' asid) {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB call bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD false buf extra Out :=
  J.frameMapS1_runA hA hM hPl hfm Q hlab (K := K) (hcap := hcap) (FP := J.frPlA Q.hOS hcap Q.F.cap.1 hdev)
    (hx0 := hx0) (hS1 := hS1) (hHi := hHi) (hdec := hdec)

/-- **`ARMPageMap` into the high window** (module docstring). -/
theorem JSyscallA.frameMapHi_runA (hlab : info.label = fl4_abi.label.ARMPageMap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev mp bB call bD : Bool} (K : ArchKeepsA ar AR)
    (hcap : capA st s slot = .Frame fp sz rt dev mp false asid va)
    -- [J] a device frame lies in the kernel window
    (hdev : dev = true → (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val < 2 ^ 44) {x0 p1 asid1 : U64}
    {mp1 : Bool} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1) {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB call bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD false buf extra Out := by
  have h := hdec
  rw [hcap, decodeFrame_programA, hlab] at h
  have hres := h
  have bad : ∀ {m : Result (core.result.Result Unit error.Exc)} {e : error.SysError}, m = ok (.Err (.Sys e)) →
      (m >>= fun r => ok (r, s, a)) = ok (core.result.Result.Ok (), s', a') → False := fun {m e} hm h => by
    rw [hm] at h
    simp only [bind_ok, bind_tc_ok] at h
    have := okinj h
    simp only [Prod.mk.injEq] at this
    cases this.1
  unfold vspace.decode_frame at h
  simp only [vspace.as_frame, cur_thread_ok, bind_ok, bind_tc_ok, ↓reduceIte] at h
  unfold vspace.decode_page_map at h
  simp only [cur_thread_ok, bind_ok, bind_tc_ok] at h
  rw [extra0_eqA hx0, bind_ok] at h
  by_cases h0 : x0 = 0#u64
  · rw [if_pos h0] at h; exact (bad rfl h).elim
  rw [if_neg h0] at h
  dsimp only at h
  by_cases hlen : msgLenA info buf ≥ 3#u64
  swap
  · rw [if_neg hlen] at h; exact (bad rfl h).elim
  rw [if_pos hlen] at h
  obtain ⟨vaddr, a0, h⟩ := bind_eq_ok h
  obtain ⟨rmask, a1, h⟩ := bind_eq_ok h
  obtain ⟨attr, a2, h⟩ := bind_eq_ok h
  obtain ⟨rr, hr, h⟩ := bind_eq_ok h
  obtain ⟨vm, hvm, -⟩ := bind_eq_ok h
  have hx : vspace.extra extra 0#usize = ok (some x0) := by rw [extra0_eqA hx0, if_neg h0]
  rw [decFrame_hiA hx hlen a0 a1 a2 hr hvm (by rw [capA_eq, hx0c])] at hres
  have err : rr = rightsWA rmask := okinj (hr.symm.trans (from_word_eqA rmask))
  have hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rmask.bv) := by
    obtain ⟨v, hv, e⟩ := spec_existsA (mask_vmA rt rr)
    rw [okinj (hvm.symm.trans hv), e, err, rightsW_specA]
  have ex : x0 = exAtA extra 0 := okinj (hx0.symm.trans (exAtA_idx0 extra))
  have hmem : x0 ∈ extra.val := by
    have l3 : extra.val.length = 3 := by simp
    rw [ex]
    unfold exAtA
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have h16 : asid1.val < 2 ^ 16 := by
    obtain ⟨y, rest, hexc⟩ : ∃ y rest, excaps = y :: rest := by
      cases h : excaps with
      | nil => exact absurd (ex.trans (Q.F.extra.2.2 0 (by simp [h]) (by omega))) h0
      | cons y rest => exact ⟨y, rest, rfl⟩
    obtain ⟨ps, -, -, -, hrel⟩ := Q.F.extra.2.1 0 (by simp [hexc])
    have hwf := hrel.1
    rw [← ex, capAtA_eq (st := st), hx0c] at hwf
    exact hwf
  exact J.frameMapHi_scopeA hA hM hPl hfm Q hlab (x0 := x0) (D := _) (dc := capA st s slot) (callD := call)
    (rr := rr) (bB := bB) (bD := bD) (bF := false) (K := K) (hTO := J.tabS1) (hEO := J.tabExt) (fp := fp) (rt := rt)
    (asid := asid) (va := va) (sz := sz) (dev := dev) (mp := mp) (hcap := hcap)
    (FP := J.frPlA Q.hOS hcap Q.F.cap.1 hdev) (p1 := p1) (asid1 := asid1) (mp1 := mp1) (h16 := h16)
    (hx0 := Q.hext x0 hmem h0) (hx0c := hx0c) (vaddr := vaddr) (rightsMask := rmask) (vm := vm) (attr := attr)
    (hvmEq := hvmEq) (hD := rfl) (d := J.decPreA Q.hOS Q.hext) (hres := hres) (hx := hx) (hlen := hlen) (h0 := a0)
    (h1 := a1) (h2 := a2) (hr := hr) (hvm := hvm)

/-- **`ARMASIDPoolAssign`** (module docstring). -/
theorem JSyscallA.asidAssign_runA (hlab : info.label = fl4_abi.label.ARMASIDPoolAssign) {p base : U64}
    {block call cd : Bool} (hpool : capA st s slot = .AsidPool p base)
    {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) block call cd false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot block call cd false buf extra Out := by
  have h := hdec
  rw [hpool, decodePool_programA, hlab] at h
  have bad : ∀ {m : Result (core.result.Result Unit error.Exc)} {e : error.SysError}, m = ok (.Err (.Sys e)) →
      (m >>= fun r => ok (r, s, a)) = ok (core.result.Result.Ok (), s', a') → False := fun {m e} hm h => by
    rw [hm] at h
    simp only [bind_ok, bind_tc_ok] at h
    have := okinj h
    simp only [Prod.mk.injEq] at this
    cases this.1
  -- the first extra cap
  have hx0 := exAtA_idx0 extra
  set x0 := exAtA extra 0 with hx0d
  unfold vspace.decode at h
  simp only [cur_thread_ok, bind_ok, bind_tc_ok] at h
  rw [if_neg (by simp), extra0_eqA hx0, bind_ok] at h
  by_cases h0 : x0 = 0#u64
  · rw [if_pos h0] at h; exact (bad rfl h).elim
  rw [if_neg h0] at h
  dsimp only at h
  rw [capA_eq, bind_ok] at h
  have hx : vspace.extra extra 0#usize = ok (some x0) := by rw [extra0_eqA hx0, if_neg h0]
  -- the extra cap is related to the spec's: its slot and its well-formedness
  obtain ⟨y, rest, hexc⟩ : ∃ y rest, excaps = y :: rest := by
    cases h : excaps with
    | nil => exact absurd (Q.F.extra.2.2 0 (by simp [h]) (by omega)) h0
    | cons y rest => exact ⟨y, rest, rfl⟩
  obtain ⟨ps, hth, hsp, hxa, hrel⟩ := Q.F.extra.2.1 0 (by simp [hexc])
  simp only [hexc, List.getElem_cons_zero] at hth hsp hxa hrel
  have hd0 : AbsSlotA Z.th y.2 := ⟨ps, hsp, Or.inl hth⟩
  have hxd : x0 = cslotAddrA y.2 := hxa
  have hwf : CapWfA (capA st s x0) := by
    have := hrel.1
    rwa [← hx0d, capAtA_eq (st := st)] at this
  have hbase : base.val < 2 ^ 16 ∧ base.val % 512 = 0 := by
    have := Q.F.cap.1
    rw [hpool] at this
    exact this
  -- the cap is an unassigned root, and the pool and a free ASID are found
  have key : ∀ (k : ExtRootKind) (root oldAsid oldVa : U64), capA st s x0 = assignUnmappedA k root oldAsid oldVa →
      ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
        (msgLenA info buf) slot block call cd false buf extra Out := by
    intro k root oldAsid oldVa hc
    have hc' : capA st s (cslotAddrA y.2) = assignUnmappedA k root oldAsid oldVa := hxd ▸ hc
    have hx' : vspace.extra extra 0#usize = ok (some (cslotAddrA y.2)) := hxd ▸ hx
    have run := hdec
    rw [hpool, hlab, Q.F.pin.hslot, decodeAssignRunA (st := st) ar s a k root p base oldAsid oldVa sl y.2
      (msgLenA info buf) buf block call cd false extra hx' hc'] at run
    unfold assignFl4A at run
    obtain ⟨hi, ehi, run⟩ := bind_eq_ok run
    obtain ⟨pool, epool, run⟩ := bind_eq_ok run
    have errc : ∀ {e : error.SysError} {s3 : S} {a3 : A},
        (ok (core.result.Result.Err (error.Exc.Sys e), s3, a3) :
          Result (core.result.Result Unit error.Exc × S × A)) = ok (core.result.Result.Ok (), s', a') → False :=
      fun h => by
        have := okinj h
        simp only [Prod.mk.injEq] at this
        cases this.1
    by_cases hp0 : pool = 0#u64
    · rw [if_pos hp0] at run; exact (errc run).elim
    rw [if_neg hp0] at run
    by_cases hpp : pool = p
    swap
    · rw [if_pos ((bne_iff_ne).2 hpp)] at run; exact (bad rfl run).elim
    rw [if_neg (by rw [hpp]; simp), hpp] at run
    obtain ⟨i, ei, run⟩ := bind_eq_ok run
    by_cases hfull : i = 512#u64
    · rw [if_pos hfull] at run; exact (errc run).elim
    -- the ASID table word of `base`
    have hiv : hi.val = base.val / 512 := by
      have e9 : (vspace.ASID_LOW_BITS : U64).val = 9 := by simp [vspace.ASID_LOW_BITS]
      have sp := U64.ShiftRight_spec base vspace.ASID_LOW_BITS (by rw [e9]; norm_num)
      obtain ⟨v, hv, e, -⟩ := spec_existsA sp
      rw [okinj (ehi.symm.trans hv), e, e9, Nat.shiftRight_eq_div_pow]
    have htab : ∀ h' : U64, h'.val = base.val / 512 → L.mem s (atAF (L.ksb s) h') = p := by
      intro h' hh'
      have e : h' = hi := UScalar.eq_of_val_eq (by rw [hh', hiv])
      rw [vspace.asid_table.eq] at epool
      have h127 : hi &&& 127#u64 = hi := by
        apply UScalar.eq_of_val_eq
        have : hi.val < 128 := by rw [hiv]; omega
        rw [UScalar.val_and, show (127#u64 : U64).val = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt this
      have eA : atAF (L.ksb s) hi = wa (L.ksb s) (AtOff hi) := by
        unfold atAF AtOff
        rw [h127]
      rw [e, eA]
      exact (okinj epool).trans hpp
    exact J.asidAssign_scopeA hA hM hPl hfm Q hlab (p := p) (base := base) (hpool := hpool) (block := block)
      (call := call) (cd := cd) (fp := false) (dst := y.2) (hd0 := hd0) (hex := hx') (k := k) (root := root)
      (oldAsid := oldAsid) (oldVa := oldVa) (hcap := hc') (htab := htab) (hp0 := fun h => hp0 (hpp.trans h)) (i := i) (hsearch := ei)
      (hfull := hfull)
  cases hv : capA st s x0 <;> rw [hv] at h <;> dsimp only at h <;> try exact (bad rfl h).elim
  case Pml4 q b asid1 =>
    cases b
    · exact key .stage1 q asid1 0#u64 hv
    · rw [if_pos rfl] at h; exact (bad rfl h).elim
  case Ept q lvl b asid1 va1 =>
    have hl : lvl = 0#u64 := by
      rw [hv] at hwf
      exact UScalar.eq_of_val_eq hwf.1
    subst hl
    cases b
    · exact key .stage2 q asid1 va1 hv
    · rw [if_pos rfl] at h; exact (bad rfl h).elim
  case HighVSpace q b asid1 =>
    cases b
    · exact key .high q asid1 0#u64 hv
    · rw [if_pos rfl] at h; exact (bad rfl h).elim

end

end

end Fl4ProofsA64.P3
