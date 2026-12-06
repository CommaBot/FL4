/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the dispatch scope at the invocation site**, one theorem per scope
constructor (`hScope`'s provider, `P3/Stage3ScopeA`). From the site (`SiteA`: the front end's values and the slot
facts) and the arm's decode-site facts, a `DispScope4A` member at `info.label`, `msgLenA info buf`, the looked-up
slot and the extra slots, with the constructor's pin discharged (`P3/Stage3Pin{Vs,Cn}A`). The hypotheses of each
theorem past `hlab` are the arm's inputs.

Generated (WS/handoff/tools/gen_planb_scope.py). Named premises: [J] `JSyscallA`, `hcan` (`ptUnmapS1`, `ptUnmapX`),
the `∀ anc` facts of the CNode arms; those of each constructor. New module.
-/
import Fl4ProofsA64.P3.Stage3SiteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
  {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
  {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}
variable (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) (hfm : A64FrameMasks st s)
include hA hM hPl hfm

set_option maxHeartbeats 800000

/-- `VsScopeA.frameMapS1` at the invocation site. -/
theorem JSyscallA.frameMapS1_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageMap)
    {s3 : S}
    {a3 : A}
    {fp asid0 va0 rt : U64}
    {sz : capability.FrameSize}
    {dev mp : Bool}
    {bB bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hcap : capAtA (L.mem s) slot = .Frame fp sz rt dev mp false asid0 va0)
    (FP : FrPlA sz fp mp asid0)
    (call : Bool)
    (x0 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap (msgLenA info buf) slot
      (.Frame fp sz rt dev mp false asid0 va0) call buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameMapS1 (s3 := s3) (a3 := a3) (fp := fp) (asid0 := asid0) (va0 := va0) (rt := rt) (sz := sz) (dev := dev) (mp := mp) (bB := bB) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (cte := sl) (hab := Q.F.pin.habs) (hcap := hcap) (FP := FP) (slbl := (specLabelWord (archL .armPageMap))) (hl := (by rw [invType_specA]; rfl)) (length := (msgLenA info buf)) (buf := buf) (args := argsU) (hlen := Q.F.len) (hargs := Q.F.args) (call := call) (extra := extra) (x0 := x0) (hx0 := hx0) (exs := excaps) (hex := (by rw [show x0 = exAtA extra 0 from okinj (hx0.symm.trans (exAtA_idx0 extra))]; exact Q.F.extra.rel1 Q.place)) (hS1 := hS1) (hHi := hHi) (hdec := hdec) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (frameMapS1_pinA Q.F hlab ((capAtA_eq _ _).symm.trans hcap) hx0 hS1 hHi)))⟩

/-- `VsScopeA.frameUnmapS1` at the invocation site. -/
theorem JSyscallA.frameUnmapS1_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageUnmap)
    {bB bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (call : Bool)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev : Bool)
    (h0 : asid ≠ 0#u64)
    (hcap : capA st s slot = .Frame fp sz rt dev true false asid va)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameUnmapS1 (bB := bB) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (length := (msgLenA info buf)) (buf := buf) (call := call) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (h0 := h0) (hcap := hcap) (hS1 := hS1) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (frameUnmapS1_pinA Q.F hlab hcap hS1)))⟩

/-- `VsScopeA.frameUnmapX` at the invocation site. -/
theorem JSyscallA.frameUnmapX_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageUnmap)
    {bB bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hIpa : S2IpaE ar a)
    (call : Bool)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev isEpt : Bool)
    (h0 : asid ≠ 0#u64)
    (hcap : capA st s slot = .Frame fp sz rt dev true isEpt asid va)
    (k : Fl4SpecA64.ExtRootKind)
    (hkA : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (hk2 : isEpt = true → k = .stage2) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameUnmapX (bB := bB) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (length := (msgLenA info buf)) (buf := buf) (call := call) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (h0 := h0) (hcap := hcap) (k := k) (hkA := hkA) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (frameUnmapX_pinA Q.F hlab hcap hkA hk2)))⟩

/-- `VsScopeA.frameUnmapZ` at the invocation site. -/
theorem JSyscallA.frameUnmapZ_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageUnmap)
    {bB bD bF : Bool}
    (call : Bool)
    (fp rt va : U64)
    (sz : capability.FrameSize)
    (dev : Bool)
    (hcap : capA st s slot = .Frame fp sz rt dev true false 0#u64 va) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameUnmapZ (bB := bB) (bD := bD) (bF := bF) (hnvm := Q.nvm) (length := (msgLenA info buf)) (buf := buf) (call := call) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (fp := fp) (rt := rt) (va := va) (sz := sz) (dev := dev) (hcap := hcap) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (frameUnmapZ_pinA Q.F hlab hcap)))⟩

/-- `VsScopeA.frameUnmapS2Z` at the invocation site. -/
theorem JSyscallA.frameUnmapS2Z_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageUnmap)
    {bB bD bF : Bool}
    (call : Bool)
    (fp rt va : U64)
    (sz : capability.FrameSize)
    (dev : Bool)
    (hcap : capA st s slot = .Frame fp sz rt dev true true 0#u64 va) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameUnmapS2Z (bB := bB) (bD := bD) (bF := bF) (hnvm := Q.nvm) (length := (msgLenA info buf)) (buf := buf) (call := call) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (fp := fp) (rt := rt) (va := va) (sz := sz) (dev := dev) (hcap := hcap) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (frameUnmapS2Z_pinA Q.F hlab hcap)))⟩

/-- `VsScopeA.frameUnmapU` at the invocation site. -/
theorem JSyscallA.frameUnmapU_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageUnmap)
    {bB bD bF : Bool}
    (call : Bool)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev isEpt : Bool)
    (hcap : capA st s slot = .Frame fp sz rt dev false isEpt asid va) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameUnmapU (bB := bB) (bD := bD) (bF := bF) (hnvm := Q.nvm) (length := (msgLenA info buf)) (buf := buf) (call := call) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (hcap := hcap) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (frameUnmapU_pinA Q.F hlab hcap)) (hcs := (frameUnmapU_hcsA Q.F J.j.1.st hcap)))⟩

/-- `VsScopeA.ptMapS1` at the invocation site. -/
theorem JSyscallA.ptMapS1_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableMap)
    {s3 : S}
    {a3 : A}
    {ptr asid0 va0 : U64}
    {bB bC bD bF : Bool}
    (hcap : capAtA (L.mem s) slot = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (hS2 : ptr ∉ S2PgE Z.X Z.T2)
    (hY : ptr ∉ Z.Y)
    (x0 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
    (hdec : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap (msgLenA info buf) slot
      (.PageTable ptr false asid0 va0) buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.ptMapS1 (s3 := s3) (a3 := a3) (ptr := ptr) (asid0 := asid0) (va0 := va0) (bB := bB) (bC := bC) (bD := bD) (bF := bF) (hnvm := Q.nvm) (cte := sl) (hab := Q.F.pin.habs) (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (slbl := (specLabelWord (archL .armPageTableMap))) (hl := (by rw [invType_specA]; rfl)) (length := (msgLenA info buf)) (buf := buf) (args := argsU) (hlen := Q.F.len) (hargs := Q.F.args) (extra := extra) (x0 := x0) (hx0 := hx0) (exs := excaps) (hex := (by rw [show x0 = exAtA extra 0 from okinj (hx0.symm.trans (exAtA_idx0 extra))]; exact Q.F.extra.rel1 Q.place)) (hS1 := hS1) (hHi := hHi) (hdec := hdec) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (ptMapS1_pinA Q.F hlab ((capAtA_eq _ _).symm.trans hcap) hx0 hS1 hHi)))⟩

omit hA hM hPl hfm in
/-- **No other slot names a page table whose cap is final**: the finality test read on the slots (the spec's
`is_final_cap'`, `JSyscallA.finPtA`, as `finalHypA` for a key cap). -/
theorem JSyscallA.finPtOtherA {R : Set U64 → JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {sl : CslotPtr} (hab : AbsSlotA Z.th sl) {ptr asid va : U64}
    (hcap : capA st s (cslotAddrA sl) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA sl) = ok true) :
    ∀ y ∈ OS, y ≠ cslotAddrA sl → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0 := by
  have F := J.finStA
  have hfS := J.finPtA hab hcap hf
  have hx : cslotAddrA sl ∈ OS := F.sub _ (hab.isSlot F.place)
  have hwf : CapWfA (.PageTable ptr true asid va) := hcap ▸ F.wf hx
  have hk : RngKeyA (.PageTable ptr true asid va) := (rngKeyA_iffA _).2 rfl
  let Q : capability.Cap → Prop := fun d => RngKeyA d ∧ ptrA d = ptrA (.PageTable ptr true asid va)
  have habs : isFinalCap' (absCapA (.PageTable ptr true asid va)) σ ↔
      ∀ w ∈ OS, w ≠ cslotAddrA sl → ¬ Q (capA st s w) := by
    refine isFinalCap_iffA F hab hcap Q (fun y hy => ?_) ⟨hk, rfl⟩ (fun h => RngKeyA.not_null h.1)
    rw [genRefs_keyA hk hwf, overlap_objA (F.wf hy), specPtr_iff]
    refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ⟨Or.inl h, e⟩⟩
    rcases h with h | h
    · exact ⟨h, e⟩
    · exact absurd (hcap.symm ▸ e.symm : ptrA (capA st s (cslotAddrA sl)) = ptrA (capA st s y))
        (F.fr.1 y hy _ hx h (hcap.symm ▸ hk))
  intro y hy hne mp a0 v0 h
  exact (habs.1 hfS y hy hne) ⟨(rngKeyA_iffA _).2 (by rw [h]; rfl), by rw [h]; rfl⟩

/-- `VsScopeA.ptUnmapS1` at the invocation site. -/
theorem JSyscallA.ptUnmapS1_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap)
    {bB bC bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (ptr asid va : U64)
    (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
    (hcap : capA st s slot = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s slot = ok true)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    -- [J] the spec's mapped page-table cap at the slot is the canonical one (record edit #8b part C)
    (hcan : c = absCapA (capA st s slot)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.ptUnmapS1 (bB := bB) (bC := bC) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (hEO := hEO) (length := (msgLenA info buf)) (buf := buf) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap) (hf := hf) (hno := J.finPtOtherA Q.F.pin.habs hcap hf) (hS1 := hS1) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (ptUnmapS1_pinA Q.F J hlab hcap hcan hf hS1)))⟩

/-- `VsScopeA.ptUnmapX` at the invocation site. -/
theorem JSyscallA.ptUnmapX_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap)
    {bB bC bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hIpa : S2IpaE ar a)
    (ptr asid va : U64)
    (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
    (hcap : capA st s slot = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s slot = ok true)
    (k : Fl4SpecA64.ExtRootKind)
    (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hkR1 : k ≠ .stage1)
    -- [J] as `ptUnmapS1`
    (hcan : c = absCapA (capA st s slot)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.ptUnmapX (bB := bB) (bC := bC) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (length := (msgLenA info buf)) (buf := buf) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap) (hf := hf) (hno := J.finPtOtherA Q.F.pin.habs hcap hf) (k := k) (hkR := hkR) (hkR1 := hkR1) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (ptUnmapX_pinA Q.F J hlab hcap hcan hf hkR hkR1)))⟩

/-- `VsScopeA.ptUnmapT2Stale` at the invocation site. -/
theorem JSyscallA.ptUnmapT2Stale_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap)
    {bB bC bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (ptr asid va : U64)
    (hpT : ptr ∈ Z.T2)
    (hcap : capA st s slot = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s slot = ok true)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    -- [J] the spec's mapped page-table cap at the slot is the canonical one (record edit #8b part C)
    (hcan : c = absCapA (capA st s slot)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.ptUnmapT2Stale (bB := bB) (bC := bC) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (hEO := hEO) (length := (msgLenA info buf)) (buf := buf) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (ptr := ptr) (asid := asid) (va := va) (hpT := hpT) (hcap := hcap) (hf := hf) (hno := J.finPtOtherA Q.F.pin.habs hcap hf) (hS1 := hS1) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (ptUnmapS1_pinA Q.F J hlab hcap hcan hf hS1)))⟩

/-- `VsScopeA.ptUnmapT2` at the invocation site: `hno` is the finality test read on the slots. [J] `hUniq`. -/
theorem JSyscallA.ptUnmapT2_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap)
    {bB bC bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hIpa : S2IpaE ar a)
    (ptr asid va : U64)
    (hpT : ptr ∈ Z.T2)
    (hcap : capA st s slot = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s slot = ok true)
    (k : Fl4SpecA64.ExtRootKind)
    (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hkR1 : k ≠ .stage1)
    (hUniq : ∀ (s2 : S) (a2 : A),
      vspace.unmap_page_table st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a asid va ptr = ok (s2, a2) →
      ∀ w, S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ w →
        dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 0 = true →
        dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 1 = true →
        dTabA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) = ptr → L.mem s2 w = 0#u64)
    -- [J] as `ptUnmapS1`
    (hcan : c = absCapA (capA st s slot)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.ptUnmapT2 (bB := bB) (bC := bC) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (length := (msgLenA info buf)) (buf := buf) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (ptr := ptr) (asid := asid) (va := va) (hpT := hpT) (hcap := hcap) (hf := hf) (k := k) (hkR := hkR) (hkR1 := hkR1) (hno := J.finPtOtherA Q.F.pin.habs hcap hf) (hUniq := hUniq) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (ptUnmapX_pinA Q.F J hlab hcap hcan hf hkR hkR1)))⟩

/-- `VsScopeA.ptUnmapU` at the invocation site. -/
theorem JSyscallA.ptUnmapU_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap)
    {bB bC bD bF : Bool}
    (ptr asid va : U64)
    (hcap : capA st s slot = .PageTable ptr false asid va)
    (hf : cdt.is_final_capability st s slot = ok true) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.ptUnmapU (bB := bB) (bC := bC) (bD := bD) (bF := bF) (hnvm := Q.nvm) (length := (msgLenA info buf)) (buf := buf) (ex := extra) (cte := sl) (hab := Q.F.pin.habs) (ptr := ptr) (asid := asid) (va := va) (hcap := hcap) (hf := hf) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (ptUnmapU_pinA Q.F J hlab hcap hf)))⟩

/-- `VsScopeA.asidAssign` at the invocation site. -/
theorem JSyscallA.asidAssign_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMASIDPoolAssign)
    (p base : U64)
    (hpool : capA st s slot = .AsidPool p base)
    (block call cd fp : Bool)
    (dst : Fl4SpecA64.CslotPtr)
    (hd0 : AbsSlotA Z.th dst)
    (hex : vspace.extra extra 0#usize = ok (some (cslotAddrA dst)))
    (k : Fl4SpecA64.ExtRootKind)
    (root oldAsid oldVa : U64)
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
    (htab : ∀ hi : U64, hi.val = base.val / 512 → L.mem s (atAF (L.ksb s) hi) = p)
    (hp0 : p ≠ 0#u64)
    (i : U64)
    (hsearch : vspace.decode_loop1 st s base p 0#u64 = ok i)
    (hfull : i ≠ 512#u64) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot block call cd fp buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.asidAssign (hnvm := Q.nvm) (cte := sl) (hab := Q.F.pin.habs) (p := p) (base := base) (hpool := hpool) (length := (msgLenA info buf)) (buf := buf) (block := block) (call := call) (cd := cd) (fp := fp) (ex := extra) (dst := dst) (hd0 := hd0) (hex := hex) (k := k) (root := root) (oldAsid := oldAsid) (oldVa := oldVa) (hcap := hcap) (htab := htab) (hp0 := hp0) (i := i) (hsearch := hsearch) (hfull := hfull) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := (asidAssign_pinA (block := block) (cd := cd) (fp := fp) hA hM hPl J hfm Q.F hlab Q.nvm hpool hd0 hex hcap htab hp0 hsearch hfull Q.cov Q.hext Q.hSC)))⟩

/-- `VsScopeA.asidMakePool` at the invocation site (`hpin`: the spec's decode of label 58 has the MakePool outcome). -/
theorem JSyscallA.asidMakePool_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMASIDControlMakePool)
    (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (hn : hPl.ipa.val = fl4A64Platform.s2IpaBits)
    (hcteC : capA st s slot = .AsidControl)
    (parent dest : Fl4SpecA64.CslotPtr) (frame fi i base : U64)
    (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
    (hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q)
    (hCp : ∃ pp, parent.1 = specPtr pp ∧ Z.th pp = some (.cnode parent.2.length))
    (hCd : ∃ pd, dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length)) (hdr : dest.2.length ≠ 0)
    (block call cd fp : Bool)
    (hx0 : exAtA extra 0 ≠ 0#u64) (hx1 : exAtA extra 1 ≠ 0#u64) (hlen2 : msgLenA info buf ≥ 2#u64) (a0 a1 : U64)
    (ha0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0) (ha1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1)
    (hpa : cslotAddrA parent = exAtA extra 0) (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hiOk : vspace.decode_loop0 st s 0#u64 = ok i) (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64)
    (hbaseOk : (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base) (hbase : base.val = i.val * 512)
    (hlt : cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA extra 1)) a0 a1 =
      ok (core.result.Result.Ok (cslotAddrA dest)))
    (hcd : capA st s (cslotAddrA dest) = .Null)
    (hpin : DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokeASIDControl
      (.makePool (specPtr frame) dest parent (asidOfA base)))))) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot block call cd fp buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.asidMakePool hnN hT hYAs hcO h1 hCs hn Q.nvm sl Q.F.pin.habs hcteC Q.cov extra Q.hext Q.hSC
    parent dest frame fi i base hAp hAd hdc hCp hCd hdr (msgLenA info buf) buf block call cd fp hx0 hx1 hlen2 a0 a1 ha0 ha1
    hpa hcp hnc hiOk hi hfree hbaseOk hbase hlt hcd hpin)⟩

/-- `VsScopeA.frameMapHi` at the invocation site. -/
theorem JSyscallA.frameMapHi_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageMap)
    {x0 : U64}
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    {dc : capability.Cap}
    {s3 : S}
    {a3 : A}
    {callD : Bool}
    {rr : capability.Rights}
    {bB bD bF : Bool}
    (K : ArchKeepsA ar AR)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (fp rt asid va : U64)
    (sz : capability.FrameSize)
    (dev mp : Bool)
    (hcap : capAtA (L.mem s) slot = .Frame fp sz rt dev mp false asid va)
    (FP : FrPlA sz fp mp asid)
    (p1 asid1 : U64)
    (mp1 : Bool)
    (h16 : asid1.val < 2 ^ 16)
    (hx0 : x0 ∈ OS)
    (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1)
    (vaddr rightsMask vm attr : U64)
    (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageMap (Z := Unit) sl (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1))
        vaddr.bv rightsMask.bv attr.bv)).run σ)
    (d : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s dc extra)
    (hres : vspace.decode_high_page_map st ar s a slot
      { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid, vaddr := va }
      (.HighVSpace p1 mp1 asid1) vaddr vm attr = ok (core.result.Result.Ok (), s3, a3))
    (hx : vspace.extra extra 0#usize = ok (some x0))
    (hlen : (msgLenA info buf) ≥ 3#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok rightsMask)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok attr)
    (hr : capability.Rights.from_word rightsMask = ok rr)
    (hvm : capability.mask_vm_rights rt rr = ok vm) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB callD bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  exact ⟨_, Or.inl (VsScopeA.frameMapHi (x0 := x0) (D := D) (dc := dc) (ex := extra) (s3 := s3) (a3 := a3) (callD := callD) (lenD := (msgLenA info buf)) (bufD := buf) (rr := rr) (bB := bB) (bD := bD) (bF := bF) (K := K) (hnvm := Q.nvm) (hTO := hTO) (hEO := hEO) (cte := sl) (hab := Q.F.pin.habs) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (mp := mp) (hcap := hcap) (FP := FP) (p1 := p1) (asid1 := asid1) (mp1 := mp1) (h16 := h16) (hx0 := hx0) (hx0c := hx0c) (vaddr := vaddr) (rightsMask := rightsMask) (vm := vm) (attr := attr) (hvmEq := hvmEq) (hD := hD) (d := d) (hres := hres) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hx := hx) (hlen := hlen) (h0 := h0) (h1 := h1) (h2 := h2) (hr := hr) (hvm := hvm) (hpin := (frameMapHi_pinA Q.F hlab ((capAtA_eq _ _).symm.trans hcap) hx hx0c hlen h0 h1 h2 hD)))⟩

set_option maxHeartbeats 8000000 in
/-- `VsScopeA.frameDeriveSub` at the invocation site. -/
theorem JSyscallA.frameDeriveSub_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageDeriveSubframe)
    {s3 : S}
    {a3 : A}
    {fp rt asid va : U64}
    {mp e : Bool}
    {bB bD bF : Bool}
    (call : Bool)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hcap : capAtA (L.mem s) slot = .Frame fp .Large rt false mp e asid va)
    (x0 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (xSlot : CapRef)
    (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageDeriveSubframe (msgLenA info buf) slot
      (.Frame fp .Large rt false mp e asid va) call buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD bF buf extra Out := by
  rw [hlab]
  have hsl := Q.F.pin.hslot
  subst hsl
  have hD : (fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageDeriveSubframe) (argsU.map UScalar.bv) xSlot sl
      (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) excaps).run σ =
      (fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageDeriveSubframe) (argsU.map UScalar.bv) xSlot sl
      (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) excaps).run σ := rfl
  have hpin := frameDeriveSub_pinA Q.F hlab ((capAtA_eq _ _).symm.trans hcap) xSlot hD
  have hex : ExtraRelA Z.th (L.mem s) x0 (excaps.map Prod.fst) := by
    rw [show x0 = exAtA extra 0 from okinj (hx0.symm.trans (exAtA_idx0 extra))]; exact Q.F.extra.rel1 Q.place
  exact ⟨_, Or.inl (VsScopeA.frameDeriveSub (s3 := s3) (a3 := a3) (fp := fp) (rt := rt) (asid := asid) (va := va)
    (mp := mp) (e := e) (bB := bB) (bD := bD) (bF := bF) (hnvm := Q.nvm) (cte := sl) (hab := Q.F.pin.habs)
    (hcap := hcap) (hcO := hcO) (length := (msgLenA info buf)) (buf := buf) (call := call) (ex := extra)
    (args := argsU) (hlen := Q.F.len) (hargs := Q.F.args) (x0 := x0) (hx0 := hx0) (xSlot := xSlot) (exs := excaps)
    (hex := hex) (hD := rfl) (hdec := hdec) (hcov := Q.cov) (hext := Q.hext) (hpin := hpin))⟩

/-- `CnScopeA.cnodeCopy` at the invocation site. -/
theorem JSyscallA.cnodeCopy_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {ps pd : U64}
    {nc : capability.Cap}
    {p r gs g : U64}
    {lbl index depth x0 : U64}
    {si sdp : U64}
    {root : capability.Cap}
    {bB bC bD : Bool}
    (ss sd : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hw : CapRt.EncWf nc)
    (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss)))
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc)
    (hslc : capA st s slot = .CNode p r gs g)
    (hlb : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hl4 : ¬ (msgLenA info buf) < 4#u64)
    (hl2 : ¬ (msgLenA info buf) < 2#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (h0 : x0 ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    (hroot : obj.Slot.cap st x0 s = ok root)
    (hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ()))
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hcop : cnode.copied_cap st s lbl (msgLenA info buf) buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, false)))
    -- [J] the arm's facts about the spec representative of the derived cap (the pin returns it)
    (hsci : ∀ anc, CapRelA nc anc → NoHiPtV anc → NoIdleCapV m n anc)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  obtain ⟨anc, hrel, hnh, hpin⟩ := cnCopy_pinA (mv := false) (call := bC) J Q.F hlab
    (by have := lblA_copy; have := lblA_mint; have := lblA_move; have := lblA_mutate; rcases hlb with h | h <;> subst h <;> refine ⟨?_, ?_⟩ <;> scalar_tac) ⟨_, hCs.1, Or.inl hCs.2⟩ ⟨_, hCd.1, Or.inl hCd.2⟩
    hsn hdn hn hslc hl4 hi hd0 hres hx0 h0 h2 h3 hroot hsrc hcop
  rw [hlab]
  exact ⟨_, Or.inr (Or.inl (CnScopeA.cnodeCopy (ps := ps) (pd := pd) (nc := nc) (anc := anc) (slot := slot) (p := p) (r := r) (gs := gs) (g := g) (extra := extra) (length := (msgLenA info buf)) (buf := buf) (lbl := lbl) (index := index) (depth := depth) (x0 := x0) (si := si) (sdp := sdp) (root := root) (bB := bB) (bC := bC) (bD := bD) (hnvm := Q.nvm) (ss := ss) (sd := sd) (hCs := hCs) (hCd := hCd) (hsn := hsn) (hdn := hdn) (hdc := hdc) (hwf := hrel.1) (hanc := hrel.2) (hw := hw) (hn := hn) (hD := hD) (hrd := hrd) (hal := hal) (hk := hk) (hsh := hsh) (hsh1 := hsh1) (hbd1 := hbd1) (hbd := hbd) (hirq := hirq) (hz := hz) (hut := hut) (hdo := hdo) (hcv := hcv) (hsci := (hsci anc hrel hnh)) (hslot := Q.hOS) (hslc := hslc) (hlb := hlb) (hl4 := hl4) (hl2 := hl2) (hi := hi) (hd0 := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (h2 := h2) (h3 := h3) (hroot := hroot) (hemp := hemp) (hsrc := hsrc) (hcop := hcop) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := hpin)))⟩

/-- `CnScopeA.cnodeMove` at the invocation site. -/
theorem JSyscallA.cnodeMove_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {ps pd : U64}
    {nc : capability.Cap}
    {p r gs g : U64}
    {lbl index depth x0 : U64}
    {si sdp : U64}
    {root : capability.Cap}
    {bB bC bD : Bool}
    (ss sd : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hw : CapRt.EncWf nc)
    (hn : nc ≠ .Null)
    (hD : DerivA nc (capA st s (cslotAddrA ss)))
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd : badgeA nc = badgeA (capA st s (cslotAddrA ss)))
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hno : CapObjOkA Z nc)
    (hslc : capA st s slot = .CNode p r gs g)
    (hlb : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate)
    (hl4 : ¬ (msgLenA info buf) < 4#u64)
    (hl2 : ¬ (msgLenA info buf) < 2#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (h0 : x0 ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    (hroot : obj.Slot.cap st x0 s = ok root)
    (hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ()))
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hcop : cnode.copied_cap st s lbl (msgLenA info buf) buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, true)))
    -- [J] the arm's facts about the spec representative of the derived cap (the pin returns it)
    (hok : ∀ ac, CapRelA nc ac → CapOkA σ.interruptIrqNode sd ac)
    (hsci : ∀ ac, CapRelA nc ac → NoHiPtV ac → NoIdleCapV m n ac)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  obtain ⟨ac, hrel, hnh, hpin⟩ := cnCopy_pinA (mv := true) (call := bC) J Q.F hlab
    (by have := lblA_copy; have := lblA_mint; have := lblA_move; have := lblA_mutate; rcases hlb with h | h <;> subst h <;> refine ⟨?_, ?_⟩ <;> scalar_tac) ⟨_, hCs.1, Or.inl hCs.2⟩ ⟨_, hCd.1, Or.inl hCd.2⟩
    hsn hdn hn hslc hl4 hi hd0 hres hx0 h0 h2 h3 hroot hsrc hcop
  rw [hlab]
  exact ⟨_, Or.inr (Or.inl (CnScopeA.cnodeMove (ps := ps) (pd := pd) (nc := nc) (ac := ac) (slot := slot) (p := p) (r := r) (gs := gs) (g := g) (extra := extra) (length := (msgLenA info buf)) (buf := buf) (lbl := lbl) (index := index) (depth := depth) (x0 := x0) (si := si) (sdp := sdp) (root := root) (bB := bB) (bC := bC) (bD := bD) (hnvm := Q.nvm) (ss := ss) (sd := sd) (hCs := hCs) (hCd := hCd) (hsn := hsn) (hdn := hdn) (hdc := hdc) (hca := hrel) (hw := hw) (hn := hn) (hD := hD) (hal := hal) (hsh := hsh) (hbd := hbd) (hirq := hirq) (hno := hno) (hok := (hok ac hrel)) (hsci := (hsci ac hrel hnh)) (hslot := Q.hOS) (hslc := hslc) (hlb := hlb) (hl4 := hl4) (hl2 := hl2) (hi := hi) (hd0 := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (h2 := h2) (h3 := h3) (hroot := hroot) (hemp := hemp) (hsrc := hsrc) (hcop := hcop) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := hpin)))⟩

/-- `CnScopeA.cnodeRotate` at the invocation site. -/
theorem JSyscallA.cnodeRotate_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {ps pp pd : U64}
    {np : capability.Cap}
    {ns : capability.Cap}
    {p r gs g : U64}
    {lbl index depth x0 : U64}
    {x1' : U64}
    {pdata sdata : U64}
    {bB bC bD : Bool}
    (ss sp sd : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsp : cslotAddrA ss ≠ cslotAddrA sp)
    (hsd : cslotAddrA ss ≠ cslotAddrA sd)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hpn : capA st s (cslotAddrA sp) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hpc : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hwp : CapRt.EncWf np)
    (hnp : np ≠ .Null)
    (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp)))
    (halp : UA np (capA st s (cslotAddrA sp)))
    (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
    (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
    (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
    (hop : CapObjOkA Z np)
    (hws : CapRt.EncWf ns)
    (hns : ns ≠ .Null)
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss)))
    (hals : UA ns (capA st s (cslotAddrA ss)))
    (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
    (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hos : CapObjOkA Z ns)
    (hslc : capA st s slot = .CNode p r gs g)
    (hlb : lbl = fl4_abi.label.CNodeRotate)
    (hl8 : ¬ (msgLenA info buf) < 8#u64)
    (hl2 : ¬ (msgLenA info buf) < 2#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (h0 : x0 ≠ 0#u64)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1')
    (h1 : x1' ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
    (hrot : cnode.rotate_slots st s buf extra (cslotAddrA sd) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
    (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
    (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np)
    -- [J] the arm's facts about the spec representatives of the rotated caps (the pin returns them)
    (hokp : ∀ ap, CapRelA np ap → CapOkA σ.interruptIrqNode sd ap)
    (hscp : ∀ ap, CapRelA np ap → NoHiPtV ap → NoIdleCapV m n ap)
    (hoks : ∀ an, CapRelA ns an → CapOkA σ.interruptIrqNode sp an)
    (hscs : ∀ an, CapRelA ns an → NoHiPtV an → NoIdleCapV m n an)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  obtain ⟨an, ap, hcs, hcp, hnhs, hnhp, hpin⟩ := cnRotate_pinA (call := bC) (ss := ss) (sp := sp) (dsl := sd) J Q.F (hlab.trans hlb)
    ⟨_, hCs.1, Or.inl hCs.2⟩ ⟨_, hCp.1, Or.inl hCp.2⟩ ⟨_, hCd.1, Or.inl hCd.2⟩ ⟨_, hCd⟩ hns hnp hslc hl8 hi hd0 hres hx0 h0
    hx1 h1 h2 h5 hrot hus hup
  rw [hlab]
  exact ⟨_, Or.inr (Or.inl (CnScopeA.cnodeRotate (ps := ps) (pp := pp) (pd := pd) (np := np) (ap := ap) (ns := ns) (an := an) (slot := slot) (p := p) (r := r) (gs := gs) (g := g) (extra := extra) (length := (msgLenA info buf)) (buf := buf) (lbl := lbl) (index := index) (depth := depth) (x0 := x0) (x1' := x1') (pdata := pdata) (sdata := sdata) (bB := bB) (bC := bC) (bD := bD) (hnvm := Q.nvm) (ss := ss) (sp := sp) (sd := sd) (hCs := hCs) (hCp := hCp) (hCd := hCd) (hsp := hsp) (hsd := hsd) (hsn := hsn) (hpn := hpn) (hdn := hdn) (hpc := hpc) (hdc := hdc) (hcp := hcp) (hwp := hwp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp) (hop := hop) (hokp := (hokp ap hcp)) (hscp := (hscp ap hcp hnhp)) (hcs := hcs) (hws := hws) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds) (hirqs := hirqs) (hos := hos) (hoks := (hoks an hcs)) (hscs := (hscs an hcs hnhs)) (hslot := Q.hOS) (hslc := hslc) (hlb := hlb) (hl8 := hl8) (hl2 := hl2) (hi := hi) (hd0 := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (hx1 := hx1) (h1 := h1) (h2 := h2) (h5 := h5) (hrot := hrot) (hus := hus) (hup := hup) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := hpin)))⟩

/-- `CnScopeA.cnodeRotateSw` at the invocation site. -/
theorem JSyscallA.cnodeRotateSw_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {ps pp : U64}
    {np : capability.Cap}
    {ns : capability.Cap}
    {p r gs g : U64}
    {lbl index depth x0 : U64}
    {x1' : U64}
    {pdata sdata : U64}
    {bB bC bD : Bool}
    (ss sp : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
    (hsp : cslotAddrA ss ≠ cslotAddrA sp)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hpn : capA st s (cslotAddrA sp) ≠ .Null)
    (hsx : obj.sext48 (cslotAddrA ss) = ok (cslotAddrA ss))
    (hpx : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
    (hwp : CapRt.EncWf np)
    (hnp : np ≠ .Null)
    (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp)))
    (halp : UA np (capA st s (cslotAddrA sp)))
    (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
    (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
    (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
    (hop : CapObjOkA Z np)
    (hws : CapRt.EncWf ns)
    (hns : ns ≠ .Null)
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss)))
    (hals : UA ns (capA st s (cslotAddrA ss)))
    (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
    (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hos : CapObjOkA Z ns)
    (hslc : capA st s slot = .CNode p r gs g)
    (hlb : lbl = fl4_abi.label.CNodeRotate)
    (hl8 : ¬ (msgLenA info buf) < 8#u64)
    (hl2 : ¬ (msgLenA info buf) < 2#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA ss)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (h0 : x0 ≠ 0#u64)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1')
    (h1 : x1' ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
    (hrot : cnode.rotate_slots st s buf extra (cslotAddrA ss) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
    (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
    (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np)
    -- [J] the arm's facts about the spec representatives of the rotated caps (the pin returns them)
    (hokp : ∀ ap, CapRelA np ap → CapOkA σ.interruptIrqNode ss ap)
    (hscp : ∀ ap, CapRelA np ap → NoHiPtV ap → NoIdleCapV m n ap)
    (hoks : ∀ an, CapRelA ns an → CapOkA σ.interruptIrqNode sp an)
    (hscs : ∀ an, CapRelA ns an → NoHiPtV an → NoIdleCapV m n an)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  obtain ⟨an, ap, hcs, hcp, hnhs, hnhp, hpin⟩ := cnRotate_pinA (call := bC) (ss := ss) (sp := sp) (dsl := ss) J Q.F (hlab.trans hlb)
    ⟨_, hCs.1, Or.inl hCs.2⟩ ⟨_, hCp.1, Or.inl hCp.2⟩ ⟨_, hCs.1, Or.inl hCs.2⟩ ⟨_, hCs⟩ hns hnp hslc hl8 hi hd0 hres hx0 h0
    hx1 h1 h2 h5 hrot hus hup
  rw [hlab]
  exact ⟨_, Or.inr (Or.inl (CnScopeA.cnodeRotateSw (ps := ps) (pp := pp) (np := np) (ap := ap) (ns := ns) (an := an) (slot := slot) (p := p) (r := r) (gs := gs) (g := g) (extra := extra) (length := (msgLenA info buf)) (buf := buf) (lbl := lbl) (index := index) (depth := depth) (x0 := x0) (x1' := x1') (pdata := pdata) (sdata := sdata) (bB := bB) (bC := bC) (bD := bD) (hnvm := Q.nvm) (ss := ss) (sp := sp) (hCs := hCs) (hCp := hCp) (hsp := hsp) (hsn := hsn) (hpn := hpn) (hsx := hsx) (hpx := hpx) (hcp := hcp) (hwp := hwp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp) (hop := hop) (hokp := (hokp ap hcp)) (hscp := (hscp ap hcp hnhp)) (hcs := hcs) (hws := hws) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds) (hirqs := hirqs) (hos := hos) (hoks := (hoks an hcs)) (hscs := (hscs an hcs hnhs)) (hslot := Q.hOS) (hslc := hslc) (hlb := hlb) (hl8 := hl8) (hl2 := hl2) (hi := hi) (hd0 := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (hx1 := hx1) (h1 := h1) (h2 := h2) (h5 := h5) (hrot := hrot) (hus := hus) (hup := hup) (hcov := Q.cov) (hext := Q.hext) (hSC := Q.hSC) (hpin := hpin)))⟩

/-- `IpcScopeA.signalQuiet` at the invocation site. -/
theorem JSyscallA.signalQuiet_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv blk call don fp : Bool}
    {x : Notification}
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Notification p badge true recv)
    (hp : p ∈ N)
    (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : QuietSigA σ x)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.signalQuiet (slot := slot) (len := (msgLenA info buf)) (buf := buf) (p := p) (badge := badge) (lbl := lbl) (recv := recv) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (hc := hc) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := hp) (hk := hk) (hq := hq)))))⟩

/-- `IpcScopeA.cancelBadged` at the invocation site. -/
theorem JSyscallA.cancelBadged_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {lbl index depth dest p b c0 cr cgs cg : U64}
    {blk call don : Bool}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .CNode c0 cr cgs cg)
    (hlbl : lbl = fl4_abi.label.CNodeCancelBadgedSends)
    (hl2 : ¬ (msgLenA info buf) < 2#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode c0 cr cgs cg) index depth = ok (.Ok dest))
    (hdc : capA st s dest = .Endpoint p b true true true true)
    (hdOS : dest ∈ OS)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don false buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.cancelBadged (slot := slot) (len := (msgLenA info buf)) (buf := buf) (lbl := lbl) (index := index) (depth := depth) (dest := dest) (p := p) (b := b) (c0 := c0) (cr := cr) (cgs := cgs) (cg := cg) (blk := blk) (call := call) (don := don) (extra := extra) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hlbl := hlbl) (hl2 := hl2) (hi := hi) (hd := hd) (hres := hres) (hdc := hdc) (hdOS := hdOS)))))⟩

/-! ## The IPC send, Reply and Notification arms (A64 dispatch restore step 5) -/

omit hA hM hPl hfm in
/-- **The Endpoint a slot cap names is in `E`** (cap typing `CapKindA` and N1 `IpcHeapCovA`). -/
theorem JSyscallA.epOfCapA {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {sl p b : U64} {x y z w : Bool} (hsl : sl ∈ OS) (hcap : capA st s sl = .Endpoint p b x y z w) : p ∈ E :=
  J.ipcHeapCov.ep p ((J.capTy _ hsl).1 p b x y z w hcap)

omit hA hM hPl hfm in
/-- **The Notification a slot cap names is in `N`**. -/
theorem JSyscallA.ntfnOfCapA {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {sl p b : U64} {x y : Bool} (hsl : sl ∈ OS) (hcap : capA st s sl = .Notification p b x y) : p ∈ N :=
  J.ipcHeapCov.ntfn p ((J.capTy _ hsl).2.1 p b x y hcap)

omit hA hM hPl hfm in
/-- **The Reply object a slot cap names is in `Rp`**. -/
theorem JSyscallA.replyOfCapA {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {sl p : U64} {g : Bool} (hsl : sl ∈ OS) (hcap : capA st s sl = .Reply p g) : p ∈ Rp :=
  J.ipcHeapCov.reply p ((J.capTy _ hsl).2.2.1 p g hcap)

/-- `IpcScopeA.sendNoblock` at the invocation site. -/
theorem JSyscallA.sendNoblock_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv grant grantReply call don fp : Bool}
    {x : Endpoint}
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hk : σ.kheap (specPtr p) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot false call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.sendNoblock (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (grant := grant) (grantReply := grantReply) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hp := (J.epOfCapA Q.hOS hcap)) (hk := hk) (hc := hc)))))⟩

/-- `IpcScopeA.sendBlock` at the invocation site. -/
theorem JSyscallA.sendBlock_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv grant grantReply call don fp : Bool}
    {x : Endpoint}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hk : σ.kheap (specPtr p) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot true call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.sendBlock (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (grant := grant) (grantReply := grantReply) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.epOfCapA Q.hOS hcap)) (hk := hk) (hc := hc)))))⟩

/-- `IpcScopeA.sendRecv` at the invocation site. -/
theorem JSyscallA.sendRecv_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv grant grantReply blk call don fp : Bool}
    {d : U64}
    {q : List ObjRef}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hbr0 : (call = false ∧ don = false) ∨ (call = true ∧ grant = false ∧ grantReply = false))
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.sendRecv (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (grant := grant) (grantReply := grantReply) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (d := d) (q := q) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.epOfCapA Q.hOS hcap)) (hk := hk) (hsnd := hsnd) (hbr0 := hbr0)))))⟩

/-- `IpcScopeA.sendDonate` at the invocation site. -/
theorem JSyscallA.sendDonate_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv grant grantReply blk fp : Bool}
    {d : U64}
    {q : List ObjRef}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hg : grant = true ∨ grantReply = true)
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk true true fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.sendDonate (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (grant := grant) (grantReply := grantReply) (blk := blk) (fp := fp) (extra := extra) (d := d) (q := q) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.epOfCapA Q.hOS hcap)) (hk := hk) (hsnd := hsnd) (hg := hg) (hrcv := hrcv) (hV := hV)))))⟩

/-- `IpcScopeA.sendNoDon` at the invocation site. -/
theorem JSyscallA.sendNoDon_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv grant grantReply blk fp : Bool}
    {d : U64}
    {q : List ObjRef}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hg : grant = true ∨ grantReply = true)
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbSchedContext ≠ none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk true true fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.sendNoDon (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (grant := grant) (grantReply := grantReply) (blk := blk) (fp := fp) (extra := extra) (d := d) (q := q) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.epOfCapA Q.hOS hcap)) (hk := hk) (hsnd := hsnd) (hg := hg) (hrcv := hrcv)))))⟩

/-- `IpcScopeA.replyDetached` at the invocation site. -/
theorem JSyscallA.replyDetached_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {r lbl : U64}
    {grant blk call don fp : Bool}
    {x : Reply}
    (hcap : capA st s slot = .Reply r grant)
    (hk : σ.kheap (specPtr r) = some (.reply x))
    (hdet : x.replyTcb = none)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.replyDetached (r := r) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (grant := grant) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hr := (J.replyOfCapA Q.hOS hcap)) (hk := hk) (hdet := hdet)))))⟩

/-- `IpcScopeA.replyLive` at the invocation site. -/
theorem JSyscallA.replyLive_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {r lbl d : U64}
    {grant blk call don fp : Bool}
    {xr : Reply}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hcap : capA st s slot = .Reply r grant)
    (hk : σ.kheap (specPtr r) = some (.reply xr))
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hconv : Fl4TicksToUsLegacyAgree)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.replyLive (r := r) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (d := d) (grant := grant) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (xr := xr) (hCs := hCs) (h1 := h1) (hag := hag) (hmb := hmb) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hr := (J.replyOfCapA Q.hOS hcap)) (hk := hk) (hcl := hcl) (hsnd := hsnd) (hrcv := hrcv) (hmax := hmax) (htu := htu) (hconv := hconv)))))⟩

/-- `IpcScopeA.replyFault` at the invocation site. -/
theorem JSyscallA.replyFault_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {r lbl d : U64}
    {grant blk call don fp : Bool}
    {xr : Reply}
    {f : Fl4SpecA64.Fault}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hcap : capA st s slot = .Reply r grant)
    (hk : σ.kheap (specPtr r) = some (.reply xr))
    (hcl : xr.replyTcb = some (specPtr d))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = some f)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hconv : Fl4TicksToUsLegacyAgree)
    (hok : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
        FaultReplyOKA (L := L) s d
          (unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miLength) f)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.replyFault (r := r) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (d := d) (grant := grant) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (xr := xr) (f := f) (hCs := hCs) (h1 := h1) (hag := hag) (hmb := hmb) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hr := (J.replyOfCapA Q.hOS hcap)) (hk := hk) (hcl := hcl) (hrcv := hrcv) (hmax := hmax) (htu := htu) (hconv := hconv) (hok := hok)))))⟩

/-- `IpcScopeA.signalWaiting` at the invocation site. -/
theorem JSyscallA.signalWaiting_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv blk call don fp : Bool}
    {x : Notification}
    {q : List ObjRef}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Notification p badge true recv)
    (hk : σ.kheap (specPtr p) = some (.notification x))
    (hw : x.ntfnObj = .waitingNtfn q)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.signalWaiting (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (q := q) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.ntfnOfCapA Q.hOS hcap)) (hk := hk) (hw := hw)))))⟩

/-- `IpcScopeA.signalBoundRecv` at the invocation site. -/
theorem JSyscallA.signalBoundRecv_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv blk call don fp : Bool}
    {x : Notification}
    {t e' : ObjRef}
    {xt : Tcb}
    {ro : Option ObjRef}
    {d : ReceiverPayload}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Notification p badge true recv)
    (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn)
    (hb : x.ntfnBoundTcb = some t)
    (hkt : σ.kheap t = some (.tcb xt))
    (hs : xt.tcbState = .blockedOnReceive e' ro d)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.signalBoundRecv (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (t := t) (e' := e') (xt := xt) (ro := ro) (d := d) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.ntfnOfCapA Q.hOS hcap)) (hk := hk) (hidle := hidle) (hb := hb) (hkt := hkt) (hs := hs)))))⟩

/-- `IpcScopeA.signalRunningVm` at the invocation site. -/
theorem JSyscallA.signalRunningVm_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p badge lbl : U64}
    {recv blk call don fp : Bool}
    {x : Notification}
    {t : ObjRef}
    {xt : Tcb}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hcap : capA st s slot = .Notification p badge true recv)
    (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn)
    (hb : x.ntfnBoundTcb = some t)
    (hkt : σ.kheap t = some (.tcb xt))
    (hs : xt.tcbState = .ext .runningVM)
    (hlab : info.label = lbl) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out := by
  rw [hlab]
  exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (IpcScopeA.signalRunningVm (p := p) (badge := badge) (slot := slot) (lbl := lbl) (len := (msgLenA info buf)) (buf := buf) (recv := recv) (blk := blk) (call := call) (don := don) (fp := fp) (extra := extra) (x := x) (t := t) (xt := xt) (hCs := hCs) (h1 := h1) (hmb := hmb) (hmax := hmax) (htu := htu) (hslot := Q.hOS) (hcov := Q.cov) (hcap := hcap) (hext := Q.hext) (hSC := Q.hSC) (hp := (J.ntfnOfCapA Q.hOS hcap)) (hk := hk) (hidle := hidle) (hb := hb) (hkt := hkt) (hs := hs)))))⟩

/-- **CNode Copy's arm inputs** at one invocation site: `JSyscallA.cnodeCopy_scopeA`'s hypotheses past `hlab`. -/
structure CnCopyArmA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (OS : Set U64) (n : Nat) (s : S)
    (σ : State Unit) (m : McState) (buf slot : U64) (info : msginfo.MessageInfo)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) where
  ps : U64
  pd : U64
  nc : capability.Cap
  p : U64
  r : U64
  gs : U64
  g : U64
  index : U64
  depth : U64
  x0 : U64
  si : U64
  sdp : U64
  root : capability.Cap
  ss : Fl4SpecA64.CslotPtr
  sd : Fl4SpecA64.CslotPtr
  hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length)
  hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length)
  hsn : capA st s (cslotAddrA ss) ≠ .Null
  hdn : capA st s (cslotAddrA sd) = .Null
  hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd)
  hw : CapRt.EncWf nc
  hn : nc ≠ .Null
  hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))
  hrd : RootDerivA nc (capA st s (cslotAddrA ss))
  hal : UA nc (capA st s (cslotAddrA ss))
  hk : SameBadgeKindA nc (capA st s (cslotAddrA ss))
  hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss))
  hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss))
  hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64
  hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b
  hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i
  hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k
  hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss)
  hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc)
  hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc
  hslc : capA st s slot = .CNode p r gs g
  hlb : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint
  hl4 : ¬ (msgLenA info buf) < 4#u64
  hl2 : ¬ (msgLenA info buf) < 2#u64
  hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index
  hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth
  hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd))
  hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0
  h0 : x0 ≠ 0#u64
  h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si
  h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp
  hroot : obj.Slot.cap st x0 s = ok root
  hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ())
  hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss))
  hcop : cnode.copied_cap st s info.label (msgLenA info buf) buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, false))
  hsci : ∀ anc, CapRelA nc anc → NoHiPtV anc → NoIdleCapV m n anc

/-- `CnScopeA.cnodeCopy` from the bundled arm inputs. -/
theorem JSyscallA.cnodeCopyArm_scopeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (X : CnCopyArmA st Z OS n s σ m buf slot info extra) (bB bC bD : Bool) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out :=
  J.cnodeCopy_scopeA hA hM hPl hfm Q (lbl := info.label) (bB := bB) (bC := bC) (bD := bD)
    X.ss X.sd X.hCs X.hCd X.hsn X.hdn X.hdc X.hw X.hn X.hD X.hrd X.hal X.hk X.hsh X.hsh1 X.hbd1 X.hbd X.hirq X.hz X.hut X.hdo X.hcv X.hslc X.hlb X.hl4 X.hl2 X.hi X.hd0 X.hres X.hx0 X.h0 X.h2 X.h3 X.hroot X.hemp X.hsrc X.hcop X.hsci rfl

end

end

end Fl4ProofsA64.P3
