/-
P1 (aarch64, gen 110): **`cdt.insert` on `SysL ∧ SymL ∧ VcCap` and the shared `install_tcb_cap`** (Architect ruling of
2026-11-29 08:54Z, item 2).

* **`cdt.insert_with_cap.sysLV`**: `insert_with_cap` of a new cap `nc` from an `OS` slot holding `sc` into a null
  `OS` slot (canonical, off `BufS`, covered by a `CovZ` cap) keeps `SysL ∧ SymL ∧ VcCap`, given the record
  **`InsC nc sc`** (`UB`, `AlikeA`, `NZA`, `FE`, `UA`, `sc` no untyped, `sc` not `Null`). The fields, by the CNode-copy
  step lemmas (the decode's `InsStep` instances, reused unchanged): `MdbS` by MdbNz's `cdt.insert_with_cap.mdbO`,
  `TR` by MdbTreeC's `cdt.insert_with_cap.tr` (with `MdbST.of`), `ValidUntypedA ∧ UtZeroA` by MdbUZS's `vzS`,
  `CoverA` by MdbCov's `cov`, `CoverZ` by its `covR`, `ZombiesFinal` by MdbZK's `zfS`, `KsOffA` by MdbZK's `ubmS`
  (`KsOffA.of_ub`), `FrameOK` by MdbFrC's `frS`, `UtRV` by MdbCapI's `ciS` at `UtCP`, `CnOmega ∧ BufHold` by MdbBufH's
  `bufS`, `IdP` / `ScCapP` / `CtOffP` / `FrOffP` / `VcCapP` by MdbCapI's `ciA` (their `.al` closures), `LiveNamed` by
  MdbLiveC's `cnS` (`NamesKept`) and `LiveNamed.ag` over MdbLiveW's `LiveAg.ofCwN`, `SymL ∧ ValidReplies ∧
  A64Layout` by MdbLiveK's `SVL.cw` — the writes are MdbStepF's `insert_with_cap.lrF` cap-slot words.
* **`TcbK`**: the new-cap kinds of the TCB cap-slot arms (endpoint — the fault handler —, CNode, `Pml4`, `Ept`,
  `HighVSpace`); **`InsC.of_soa`**: for them `same_object_as nc sc` (`still_valid`'s check) gives `InsC nc sc` (the
  same constructor, base and radix / level); **`soa_thread`**.
* **`tcb.still_valid.soa`**, **`cdt.delete.nullR`** (the exposed deletion's slot `Null` on success: QueueZombieQ's
  `finalise_slot_immediate.zqGTMEQ`, then `empty_slot.zs`), **`CovZ.tcbSlot`** (a thread cap covers its seven slots),
  **`tcb_slot_notBufS`** (a TCB slot other than slot 2 is no IPC-buffer slot).
* **`tcb.install_tcb_cap.sysL`** (the one shared install lemma): from MdbDelIn's `DelIn` at the decode's state and
  `DelR` at the install's state, `install_tcb_cap` of a `TcbK` cap (or `Null`) into TCB slot `index ≠ 2` keeps
  `SysL ∧ SymL ∧ VcCap`: MdbDelIn's `cdt.delete.delR`, then (if `still_valid`) `cdt.insert_with_cap.sysLV` — the
  source's cap at the insert is the one `still_valid` checks, the destination covered by the invoked `Thread` cap.

* (gen 113) **`cdt.insert_with_cap.sysLVB`**: `sysLV` (now its corollary, statement unchanged) with the destination
  in `BufS` allowed when the new cap is a non-device frame (`BufCap ∧ CnOP`): MdbBufH's `bufS` off `BufS`, else
  **`cdt.insert_with_cap.bufF`**; **`InsC.frame`** (two non-device frame caps of one object and size),
  **`soa_frame`** (`same_object_as` of a non-device frame). Used by MdbIpcBuf's `install_buffer`.
* (gen 114) **`cdt.insert_with_cap.sysLVE`**: `sysLVB` (now its corollary, statement unchanged) with the destination
  in `EptS` allowed when the new cap is an `EptCap` (**`cdt.insert_with_cap.eptF`**). Used by MdbEptRL's SetEPTRoot.
* (gen 119) **`InsCU`** (`InsC` without `ut`, **`InsC.toU`**) and **`cdt.insert_with_cap.sysLVU`**: `sysLVN` (now its
  corollary, statement unchanged) from a source that may be an untyped with no descendants in a given tree (the IPC
  cap transfer inserts `derive_cap`'s result; `derive_cap` of an untyped checks `ensure_no_children`).

Named premises: none. No case fact beyond MdbDelIn's `DelIn`.
-/
import Fl4ProofsA64.P1.MdbDelIn
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The new cap against the source's -/

/-- **The insert step's facts of the new cap `nc` against the source's `sc`** (module docstring). -/
structure InsC (nc sc : capability.Cap) : Prop where
  ub : UB nc sc
  al : AlikeA nc sc
  nz : NZA nc
  fe : FE nc sc
  ua : UA nc sc
  ut : isUtA sc = false
  nn : sc ≠ .Null

/-- `InsC` from equal pointer / physicality / size, no untyped, no frame, the same kind. -/
theorem insC_of {nc sc : capability.Cap} (hp : capability.Cap.ptr nc = capability.Cap.ptr sc)
    (hph : objects.cap_is_physical nc = objects.cap_is_physical sc)
    (hs : objects.cap_size_bits nc = objects.cap_size_bits sc) (hu : isUtA nc = false) (hus : isUtA sc = false)
    (hf : isFrA nc = isFrA sc) (hfn : isFrA nc = false) (hk : kindA nc = kindA sc) (hz : NZA nc)
    (hk0 : kindA sc ≠ 0) : InsC nc sc := by
  have ep : ptrA nc = ptrA sc := okinj ((ptrA_eq nc).symm.trans (hp.trans (ptrA_eq sc)))
  have eh : physA nc = physA sc := okinj ((physA_eq nc).symm.trans (hph.trans (physA_eq sc)))
  have es : sizeA nc = sizeA sc := okinj ((sizeA_eq nc).symm.trans (hs.trans (sizeA_eq sc)))
  refine ⟨UB.of_not fun p b i e => by rw [e] at hu; simp [isUtA] at hu, ⟨⟨fun ⟨a1, _, a3⟩ => ⟨eh ▸ a1, hus, hf ▸ a3⟩,
    fun ⟨a1, _, a3⟩ => ⟨eh ▸ a1, hu, hf ▸ a3⟩⟩, fun _ => ⟨by unfold clsA; rw [ep, es], hk⟩⟩, hz,
    ⟨fun _ _ _ _ _ _ _ _ e => by rw [e] at hfn; simp [isFrA] at hfn, fun p t n e => absurd e (hz p t n),
      fun _ _ _ _ e => by rw [e] at hu; simp [isUtA] at hu, fun _ => hk⟩,
    ⟨eh, ep, es, hu.trans hus.symm, fun _ _ _ _ e => by rw [e] at hu; simp [isUtA] at hu⟩, hus,
    fun e => hk0 (by rw [e]; rfl)⟩

/-- **The new-cap kinds of the TCB cap-slot arms** (module docstring). -/
def TcbK (c : capability.Cap) : Prop :=
  (∃ p b s r g gr, c = .Endpoint p b s r g gr) ∨ (∃ p r g b, c = .CNode p r g b) ∨ (∃ p m a, c = .Pml4 p m a) ∨
    (∃ p l m ad v, c = .Ept p l m ad v) ∨ ∃ p m a, c = .HighVSpace p m a

set_option maxHeartbeats 4000000 in
/-- **`still_valid`'s object check gives `InsC`** for a `TcbK` cap (module docstring). -/
theorem InsC.of_soa {nc sc : capability.Cap} (hk : TcbK nc) (h : objects.same_object_as nc sc = ok true) :
    InsC nc sc := by
  rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
    ⟨p, m, a, rfl⟩ <;>
  cases sc <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;>
  exact insC_of (by first | rfl | simp [capability.Cap.ptr]) (by first | rfl | simp [objects.cap_is_physical])
    (by first | rfl | simp [objects.cap_size_bits]) rfl rfl rfl rfl rfl (fun _ _ _ e => by cases e)
    (by simp [kindA])

/-- `same_object_as (Thread t) c` names `t`. -/
theorem soa_thread {t : U64} {c : capability.Cap} (h : objects.same_object_as (.Thread t) c = ok true) :
    c = .Thread t := by
  cases c <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;> rfl

/-- **`still_valid`'s checks.** -/
theorem tcb.still_valid.soa (s : S) (t sl : U64) (c : capability.Cap) (src : U64) :
    tcb.still_valid st s t sl c src ⦃ b => b = true → src ≠ 0#u64 ∧
      objects.same_object_as c (capA st s src) = ok true ∧
      objects.same_object_as (.Thread t) (capA st s sl) = ok true ⦄ := by
  unfold tcb.still_valid
  simp only [obj.Slot.is_null, bind_ok]
  split
  · exact (WP.spec_ok _).2 fun e => by cases e
  rename_i h0
  rw [capA_eq, bind_ok]
  obtain ⟨b1, hb1⟩ := DPF.spec_tot (P0.objects.same_object_as.p0 c (capA st s src))
  rw [hb1, bind_ok]
  split
  · rename_i hb1t
    rw [capA_eq, bind_ok]
    obtain ⟨b2, hb2⟩ := DPF.spec_tot (P0.objects.same_object_as.p0 (.Thread t) (capA st s sl))
    rw [hb2]
    exact (WP.spec_ok _).2 fun e => ⟨by simpa using h0, congrArg ok hb1t, congrArg ok e⟩
  · exact (WP.spec_ok _).2 fun e => by cases e

/-! ## TCB slots -/

theorem slotIdx_val {t i : U64} (hf : t.val + 4096 ≤ 2 ^ 64) (hi : i.val < 7) :
    (slotIdx t i).val = t.val + i.val * 32 := by
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

set_option maxHeartbeats 1000000 in
/-- **A thread cap covers the thread's seven slots** (`CovZ`). -/
theorem CovZ.tcbSlot (hH : HeapOK H) {t i : U64} (ht : t ∈ H.tcbs) (hi : i.val < 7) :
    CovZ (.Thread t) (slotIdx t i) := by
  have ht' : H t = some .tcb := ht
  have hf := hH.fits t .tcb ht'
  have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
  rw [h4] at hf
  have hsv := slotIdx_val hf hi
  have hb : fl4_abi.consts.bits.TCB.val = 12 := by simp [fl4_abi.consts.bits.TCB]
  have htop : topA (.Thread t) = t.val + 4095 := by
    unfold topA
    rw [ptrA_thread, sizeA_thread, wa_val, mskA_val (by rw [hb]; omega), hb]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨physA_thread t, rfl, ?_, ?_⟩, fun _ _ _ e => (by cases e), Or.inr (Or.inl ⟨t, rfl, ?_⟩)⟩
  · unfold baseA; rw [ptrA_thread, hsv]; omega
  · rw [htop, hsv]; omega
  · rw [hsv]; omega

/-- **A TCB slot other than slot 2 is no IPC-buffer slot** (TCBs `2^12`-aligned; QueueZombieB's `tcb_notBufS`
argument). -/
theorem tcb_slot_notBufS (hH : HeapOK H) {p i : U64} (hp : p ∈ H.tcbs) (hi : i.val < 7) (hi2 : i.val ≠ 2) :
    slotIdx p i ∉ BufS H.tcbs := by
  rintro ⟨t, ht, e⟩
  have a1 := hH.align p .tcb hp
  have a2 := hH.align t .tcb ht
  have hp' : H p = some .tcb := hp
  have hf := hH.fits p .tcb hp'
  have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
  rw [h4] at hf
  rw [sbWordA_eq] at e
  have ev := congrArg UScalar.val e
  rw [slotIdx_val hf hi, core.num.U64.wrapping_add_val_eq] at ev
  simp only [HKind.bits] at a1 a2
  simp [U64.size_def, U64.numBits] at ev
  omega

/-! ## (gen 113) A non-device frame into an IPC-buffer slot -/

set_option maxHeartbeats 1000000 in
/-- (gen 113) **Two non-device frame caps of the same object and size are `InsC`.** -/
theorem InsC.frame {p : U64} {sz : capability.FrameSize} {r r' a a' v v' : U64} {m m' e e' : Bool} :
    InsC (.Frame p sz r false m e a v) (.Frame p sz r' false m' e' a' v') := by
  have ep : ptrA (.Frame p sz r false m e a v) = ptrA (.Frame p sz r' false m' e' a' v') :=
    okinj ((ptrA_eq _).symm.trans ((show capability.Cap.ptr (.Frame p sz r false m e a v) =
      capability.Cap.ptr (.Frame p sz r' false m' e' a' v') by simp [capability.Cap.ptr]).trans (ptrA_eq _)))
  have eh : physA (.Frame p sz r false m e a v) = physA (.Frame p sz r' false m' e' a' v') :=
    okinj ((physA_eq _).symm.trans ((show objects.cap_is_physical (.Frame p sz r false m e a v) =
      objects.cap_is_physical (.Frame p sz r' false m' e' a' v') by simp [objects.cap_is_physical]).trans
      (physA_eq _)))
  have es : sizeA (.Frame p sz r false m e a v) = sizeA (.Frame p sz r' false m' e' a' v') :=
    okinj ((sizeA_eq _).symm.trans ((show objects.cap_size_bits (.Frame p sz r false m e a v) =
      objects.cap_size_bits (.Frame p sz r' false m' e' a' v') by simp [objects.cap_size_bits]).trans
      (sizeA_eq _)))
  refine ⟨UB.of_not (fun _ _ _ h => by cases h), ⟨⟨(fun h => by simp [RngKeyA, isFrA] at h),
    (fun h => by simp [RngKeyA, isFrA] at h)⟩, (fun h => by simp [RngKeyA, isFrA] at h)⟩, (fun _ _ _ h => by cases h),
    ⟨(fun _ _ _ _ _ _ _ _ h => by cases h; exact ⟨r', m', e', a', v', rfl⟩), (fun _ _ _ h => by cases h),
      (fun _ _ _ _ h => by cases h), fun _ => rfl⟩,
    ⟨eh, ep, es, rfl, (fun _ _ _ _ h => by cases h)⟩, rfl, fun h => by cases h⟩

set_option maxHeartbeats 1000000 in
/-- (gen 113) **`same_object_as` of a non-device frame names a non-device frame of the same object and size.** -/
theorem soa_frame {p : U64} {sz : capability.FrameSize} {r a v : U64} {m e : Bool} {c : capability.Cap}
    (h : objects.same_object_as (.Frame p sz r false m e a v) c = ok true) :
    ∃ r' m' e' a' v', c = .Frame p sz r' false m' e' a' v' := by
  cases c <;> simp only [objects.same_object_as, objects.same_region_as] at h <;> (try (simp at h; done))
  rename_i pb sb rb db mb eb ab vb
  by_cases hp : p = pb
  · subst hp
    cases sz <;> cases sb <;> simp [capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq, read_discriminant,
      capability.FrameSize.read_discriminant] at h <;> (subst h; exact ⟨rb, mb, eb, ab, vb, rfl⟩)
  · simp [hp] at h

set_option maxHeartbeats 1000000 in
/-- (gen 113) **`insert_with_cap` of a non-device frame keeps `BufInv`** at any null destination (an IPC-buffer slot
too: the new cap is a `BufCap`), the source no untyped. -/
theorem cdt.insert_with_cap.bufF (hO : OSOK T Ω Sg OS) {s : S} {nc sc : capability.Cap} {x y : U64}
    (hma : MdbS st OS s) (hq : BufInv st H OS s) (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y)
    (hyc : obj.sext48 y = ok y) (hsc : capA st s x = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (hut : isUtA sc = false) (hb : BufCap nc) (hc : CnOP H nc) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' => BufInv st H OS s' ⦄ := by
  obtain ⟨-, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (spec_andA (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc hsc hsc0 hw nn)
    (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn)) ?_
  rintro s' ⟨⟨-, -, ed, -, -, ek, -⟩, hU⟩ z hz
  by_cases a1 : z = y
  · rw [a1, ed]; exact ⟨hc, fun _ => hb⟩
  by_cases a2 : z = x
  · rcases hU.1 with e | ⟨p, b, i, e0, i1, es, -, -⟩
    · rw [a2, e, ← hsc]; exact hq x hx
    · rw [es] at hut; simp [isUtA] at hut
  · rw [ek z hz a2 a1]; exact hq z hz

/-! ## The insert step -/

set_option maxHeartbeats 1000000 in
/-- (gen 114) **`insert_with_cap` of an `EptCap` keeps `EptSlot`** at any null destination (a `SLOT_EPT` slot too),
the source no untyped (MdbEptS's `insert_with_cap.eptS` off `EptS`). -/
theorem cdt.insert_with_cap.eptF (hO : OSOK T Ω Sg OS) {s : S} {nc sc : capability.Cap} {x y : U64}
    (hma : MdbS st OS s) (hq : EptSlot st H OS s) (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y)
    (hyc : obj.sext48 y = ok y) (hsc : capA st s x = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (hut : isUtA sc = false) (he : EptCap nc) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' => EptSlot st H OS s' ⦄ := by
  obtain ⟨-, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (spec_andA (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc hsc hsc0 hw nn)
    (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn)) ?_
  rintro s' ⟨⟨-, -, ed, -, -, ek, -⟩, hU⟩ z hz hzE
  by_cases a1 : z = y
  · rw [a1, ed]; exact he
  by_cases a2 : z = x
  · rcases hU.1 with e | ⟨p, b, i, e0, i1, es, -, -⟩
    · rw [a2, e, ← hsc]; exact hq x hx (a2 ▸ hzE)
    · rw [es] at hut; simp [isUtA] at hut
  · rw [ek z hz a2 a1]; exact hq z hz hzE

/-- (gen 119) **The insert step's facts of `nc` against `sc`, the source possibly an untyped** (`InsC` without
`ut`). -/
structure InsCU (nc sc : capability.Cap) : Prop where
  ub : UB nc sc
  al : AlikeA nc sc
  nz : NZA nc
  fe : FE nc sc
  ua : UA nc sc
  nn : sc ≠ .Null

theorem InsC.toU {nc sc : capability.Cap} (C : InsC nc sc) : InsCU nc sc := ⟨C.ub, C.al, C.nz, C.fe, C.ua, C.nn⟩

set_option maxHeartbeats 4000000 in
/-- (gen 120) `sysLVU` from a `BlkOKX` state (its proof, moved; the queue exclusion is not read). -/
theorem cdt.insert_with_cap.sysLVUX {Xq : Set U64} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hsc : capA st s x = sc) (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc))
    (hcd : ¬ IslN (L.ksb s) y → ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (C : InsCU nc sc) (hyE : y ∉ EptS H.tcbs ∨ EptCap nc)
    {G0 : List (List U64)} {par0 : U64 → Option U64} (hT0 : TreeA st OS G0 par0 s)
    (hut : isUtA sc = true → ∀ z, ¬ Mdb.Desc par0 z x) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hm := B.sys.stz.1.1
  have hS : MdbS st OS s := hm.mdbS
  have hsc0 := C.nn
  have hfib : ∀ p b i e, sc = .Untyped p b i e → i.val ≤ 2 ^ b.val := fun p b i e h =>
    hm.fib hx p b i e (hsc.trans h)
  have IS : ∀ {P : S → Prop}, InsStep st OS P → P s → cdt.insert_with_cap st s nc sc x y ⦃ s' => P s' ⦄ :=
    fun h hp => h s nc sc x y hS hp hx hy hxy hyc hsc hsc0 hw C.ub C.al C.nz hfib C.fe hy0
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  obtain ⟨G, hM, hRO, hK, hN, hC⟩ := hS
  have hsm : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hsc]; exact hsc0⟩
  obtain ⟨⟨-, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.mdbO hO hM hRO hK hN hC hsm hy hy0 hyc hsc hw hnc C.al)
    (cdt.insert_with_cap.tr hO hT0 hR hx (by rw [hsc]; exact hsc0) hy hy0 hyc hsc hw hnc C.ua hut))
    (WP.spec_and (IS (cdt.insert_with_cap.vzS hH hO) ⟨hV, hZ⟩)
      (WP.spec_and (cdt.insert_with_cap.covR (R := CovBy) CovBy.null (fun _ _ h => h.ut) hO hCA
        ⟨G, hM, hRO, hK, hN, hC⟩ hx hy hxy hyc hsc hsc0 hw hy0
        fun hI _ => (hcd hI).elim fun z0 h0 => ⟨z0, h0.1, h0.2.1⟩)
      (WP.spec_and (IS (cdt.insert_with_cap.zfS hO) hz)
        (IS (cdt.insert_with_cap.ubmS hO s) ⟨UBm.refl s, rfl⟩)))))
    (WP.spec_and (WP.spec_and (IS (cdt.insert_with_cap.frS hO) B.sys.fr)
      (WP.spec_and (cdt.insert_with_cap.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hO B.sys.cz
        ⟨G, hM, hRO, hK, hN, hC⟩ hx hy hxy hyc hsc hsc0 hw hy0 fun hI _ => hcd hI)
        (IS (cdt.insert_with_cap.ciS (P := UtCP H) hO fun e h => UtCP.fe e h) B.sys.ur)))
    (WP.spec_and (WP.spec_and (IS (cdt.insert_with_cap.cnS hO s) ⟨NamesKept.refl s, WritesIn.refl s _⟩)
      (hyB.elim (fun hyB => cdt.insert_with_cap.bufS hO s nc sc x y hyB ⟨G, hM, hRO, hK, hN, hC⟩
        (BufInv.of B.cn B.bh) hx hy hxy hyc hsc hsc0 hw C.ub C.al C.nz hfib C.fe hy0)
        fun hn => cdt.insert_with_cap.bufF hO ⟨G, hM, hRO, hK, hN, hC⟩ (BufInv.of B.cn B.bh) hx hy hxy hyc hsc hsc0
          hw (C.ua.isut.symm.trans (by rcases hn.1 with e | ⟨_, _, _, _, _, _, _, e⟩ <;> rw [e] <;> rfl)) hn.1 hn.2))
    (WP.spec_and (WP.spec_and (IS (cdt.insert_with_cap.ciA hO fun ha hf h => IdP.al ha hf h) B.ci)
      (IS (cdt.insert_with_cap.ciA hO fun ha hf h => ScCapP.al ha hf h) B.sc))
    (WP.spec_and (WP.spec_and (IS (cdt.insert_with_cap.ciA hO fun ha hf h => CtOffP.al ha hf h) B.ct)
      (IS (cdt.insert_with_cap.ciA hO fun ha hf h => FrOffP.al ha hf h) B.fo))
    (WP.spec_and (IS (cdt.insert_with_cap.ciA hO fun ha hf h => VcCapP.al ha hf h) V)
      (WP.spec_and (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc hsc hsc0 hw nn)
        (hyE.elim (fun hyE => cdt.insert_with_cap.eptS hO s nc sc x y hyE ⟨G, hM, hRO, hK, hN, hC⟩ B.ep hx hy hxy
          hyc hsc hsc0 hw C.ub C.al C.nz hfib C.fe hy0)
          fun he => cdt.insert_with_cap.eptF hO ⟨G, hM, hRO, hK, hN, hC⟩ B.ep hx hy hxy hyc hsc hsc0 hw
            (C.ua.isut.symm.trans (by rcases he with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> rfl)) he)))))))) ?_
  rintro s' ⟨⟨⟨m1, t2⟩, v3, c4, z5, u6⟩, ⟨f7, cz8, ur9⟩, ⟨n10, b11⟩, ⟨i12, sc13⟩, ⟨ct14, fo15⟩, vc16, w17, e18⟩
  have g : LiveAg st H Cs s s' := LiveAg.ofCwNX hb w17.1 fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cwX hb ⟨Y, B.vr, B.ly⟩ w17.1 (fun _ _ hb' => Or.inl hb') u6.1
  exact ⟨⟨⟨⟨⟨MdbST.of hO.nz ⟨_, m1⟩ t2.1, t2.2, v3.1, v3.2, c4⟩, z5, hks.of_ub u6.2 u6.1⟩, f7, cz8, ur9⟩,
    B.ln.ag g n10.1, vr', ly', b11.cn, b11.bh, i12.idleMv g.idle (g.idleSc q.idleT), sc13,
    CtOff.ks w17.1.1 ct14, FrOff.ks w17.1.1 fo15, e18, B.ipc.keep (IbK.of_w q.tcbs w17.1 fun y hy => ib_not_cw q hy)⟩,
    y', vc16⟩

set_option maxHeartbeats 4000000 in
/-- (gen 119) **`cdt.insert_with_cap.sysLVN` from a source that may be an untyped** (`InsCU`: `InsC` without `ut`)
with no descendants in the given tree (`hut`, `derive_cap`'s `ensure_no_children`): the IPC cap transfer inserts
`derive_cap`'s result, an untyped too. Gen 117's proof of `sysLVN`, moved here (`sysLVN` its corollary). -/
theorem cdt.insert_with_cap.sysLVU (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hsc : capA st s x = sc) (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc))
    (hcd : ¬ IslN (L.ksb s) y → ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (C : InsCU nc sc) (hyE : y ∉ EptS H.tcbs ∨ EptCap nc)
    {G0 : List (List U64)} {par0 : U64 → Option U64} (hT0 : TreeA st OS G0 par0 s)
    (hut : isUtA sc = true → ∀ z, ¬ Mdb.Desc par0 z x) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s' ⦄ :=
  cdt.insert_with_cap.sysLVUX hH hO hb.blk B Y V hx hy hxy hyc hsc hy0 hyB hcd hw hnc C hyE hT0 hut

/-- (gen 117) **`cdt.insert_with_cap.sysLVE` with the destination's cover owed only off the IRQ node** (`CoverR`
off the IRQ node, ruling of 2026-11-29 17:09Z: SetIRQHandler inserts into an IRQ-node slot; gen 114's `sysLVE` proof,
moved here, `sysLVE` its corollary; gen 119: `sysLVU`'s corollary). -/
theorem cdt.insert_with_cap.sysLVN (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hsc : capA st s x = sc) (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc))
    (hcd : ¬ IslN (L.ksb s) y → ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (C : InsC nc sc) (hyE : y ∉ EptS H.tcbs ∨ EptCap nc) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s' ⦄ := by
  obtain ⟨G0, par0, hT0⟩ := B.sys.stz.1.1.tu
  exact cdt.insert_with_cap.sysLVU hH hO hb B Y V hx hy hxy hyc hsc hy0 hyB hcd hw hnc C.toU hyE hT0
    fun h => absurd (h.symm.trans C.ut) (by decide)

/-- (gen 114) **`cdt.insert_with_cap.sysLVB` into a `SLOT_EPT` slot too** when the new cap is an `EptCap`
(`cdt.insert_with_cap.eptF`; gen 113's proof of `sysLVB`, moved here; gen 117: `sysLVN`'s corollary). -/
theorem cdt.insert_with_cap.sysLVE (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hsc : capA st s x = sc) (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc))
    (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null) (C : InsC nc sc)
    (hyE : y ∉ EptS H.tcbs ∨ EptCap nc) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s' ⦄ :=
  cdt.insert_with_cap.sysLVN hH hO hb B Y V hx hy hxy hyc hsc hy0 hyB (fun _ => hcd) hw hnc C hyE

/-- (gen 113) **`cdt.insert_with_cap.sysLV` into an IPC-buffer slot too** when the new cap is a non-device frame
(`BufCap ∧ CnOP`; MdbBufH's `bufS` or `cdt.insert_with_cap.bufF`; gen 110's proof of `sysLV`, moved here). -/
theorem cdt.insert_with_cap.sysLVB (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hsc : capA st s x = sc) (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc))
    (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null) (C : InsC nc sc)
    (hyE : y ∉ EptS H.tcbs) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s' ⦄ :=
  cdt.insert_with_cap.sysLVE hH hO hb B Y V hx hy hxy hyc hsc hy0 hyB hcd hw hnc C (Or.inl hyE)

set_option maxHeartbeats 4000000 in
/-- **`insert_with_cap` keeps `SysL ∧ SymL ∧ VcCap`** (module docstring). -/
theorem cdt.insert_with_cap.sysLV (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hsc : capA st s x = sc) (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs)
    (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null) (C : InsC nc sc)
    (hyE : y ∉ EptS H.tcbs) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s' ⦄ :=
  cdt.insert_with_cap.sysLVB hH hO hb B Y V hx hy hxy hyc hsc hy0 (Or.inl hyB) hcd hw hnc C hyE

/-! ## The deletion's slot -/

set_option maxHeartbeats 2000000 in
/-- **The exposed deletion's slot is `Null` on success** (module docstring). -/
theorem cdt.delete.nullR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => ∀ v, r.1 = .Ok v → obj.Slot.cap st x r.2.1 = ok .Null ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have E := I.del
  unfold cdt.delete
  simp only [↓reduceIte]
  refine WP.spec_bind (cdt.finalise_slot_immediate.zqGTMEQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin
    I.tyk E.wu E.irq E.irqSt R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl R.irq R.ty
    (E.fieldF I.fin I.tyk I.kl s _ _)
    ⟨⟨⟨⟨⟨⟨R.sys.sys.start, ⟨R.sym, R.sys.vr, R.sys.ly⟩⟩, R.sys.ln⟩, BufInv.of R.sys.cn R.sys.bh⟩,
      (R.sys.ci.idleAt rfl rfl).idSc R.sys.sc⟩, CtOff.ks R.jv.ksb.symm R.sys.ct⟩,
      FrOff.ks R.jv.ksb.symm R.sys.fo⟩) ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, _, _, hv1, _⟩
  try simp only [uncurry_apply_pair] at h1 hv1 ⊢
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_bind (cdt.empty_slot.zs E.arch E.os E.vc h1 hx.1 (hv1 v rfl).1 E.irqSt) ?_
    rintro ⟨s2, a2⟩ h2
    try simp only [uncurry_apply_pair] at h2 ⊢
    exact (WP.spec_ok _).2 fun _ _ => h2.2.2.1
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 fun v hv => by cases hv

/-! ## The shared install -/

set_option maxHeartbeats 4000000 in
/-- **`install_tcb_cap` keeps `SysL ∧ SymL ∧ VcCap`** (module docstring; the one install lemma of the TCB cap-slot
arms). -/
theorem tcb.install_tcb_cap.sysL {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {target slot index src : U64} {nc : capability.Cap}
    (ht : target ∈ H.tcbs) (hi : index.val < 7) (hi2 : index.val ≠ 2) (hslot : slot ∈ OS)
    (hsrc : src ≠ 0#u64 → src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) (hi5 : index.val ≠ 5) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧ VcCap st Vc OS r.2.1 ⦄ := by
  have hx := R.slot I ht hi
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (cdt.delete.delR I R hx) (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨R1, n1⟩
  try simp only [uncurry_apply_pair] at R1 n1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨R1.sys, R1.sym, R1.vc⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target index) = .Null := okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 ⟨R1.sys, R1.sym, R1.vc⟩
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb => ?_
  split
  swap
  · exact (WP.spec_ok _).2 ⟨R1.sys, R1.sym, R1.vc⟩
  rename_i hbt
  obtain ⟨hs0, hso, hst⟩ := hb hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target index := fun e => C.nn (by rw [e]; exact hy0)
  obtain ⟨Ac1, hb1⟩ := R1.jv.1.parts
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (cdt.insert_with_cap.sysLV I.del.heap I.del.os hb1 R1.sys R1.sym R1.vc (hsrc hs0) hx.1 hxy
    (I.del.dcan _ hx) rfl hy0 (tcb_slot_notBufS I.del.heap ht hi hi2)
    ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw hnc0 C
    (tcb_slot_notEptS I.del.heap ht hi hi5)) fun s2 h2 => ?_
  exact (WP.spec_ok _).2 h2

end ST
end R
end W7

end

end Fl4ProofsA64.P1
