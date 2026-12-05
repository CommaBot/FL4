/-
P1 (aarch64, gen 150): **the message transfer with the `ArmQIAt` carry** (Architect ruling for gen 150, item 3,
Endpoint send, part 1): `do_ipc_transfer` keeps MdbXferL's `XJX` and the carry **`XC`** — the same `AsidPool` caps
(MdbCnArmQ's `ApMap`), the `VcCap` implication and the ASID table kept or zeroed (`TabKeepOrZero`).

* **`ArmQIAt.ofXC`**: `SysL ∧ SymL`, `BlkOK` and `XC` from the decode's state give `ArmQIAt ∧ TabKeepOrZero` (the
  `PoolOff` / `PoolNamed` / `PoolIdx` carry as in MdbCnArmQ's `cnode_armQIKAt`).
* **`FootD.oskTab`**: a QueueFoot8 `K8.FootD` footprint (the `DMD` steps' words: `K8.KW` words with endpoints and
  notifications, debug-list words) keeps every `OS` word and the table (MdbSspTail's `ofSspW` argument, from any
  `SchedQueuesInvX` state).
* (A64-S1A gen 30) **`BufCw`** / **`lookup_bufKC`**: the buffer's words are MdbFpuL `FrCw` words at the lookup's
  state (the buffer slot's non-device frame cap); `lookup_bufK` is now its projection (statement unchanged).
* **`BufK`** / **`lookup_bufK`**: MdbRegRL's `lookup_bufIn` with the buffer's frame object kept (an `other z`
  object, `12 ≤ z`, by the frame cap's size), so a buffer word is no table word (MdbArmDfB's `frObj_notAsW`).
* Steps (each `XJX` step beside its `XC` frame): **`XJX.regQ`** (`DfW` words, MdbArmTab's `DfW.notAsW`),
  **`XJX.bufQ`** (**`msg.buf_set.tabK`**), **`XJX.fw1Q`**, **`XJX.consQ`** (`update_consumed`'s `K8.Foot`),
  **`XJX.insQ`** (MdbStepF's `lrF` at `OSOK.inOS`: `ApMap.ins` with MdbCnArmQ's `ApI.of` / `derive_cap.apE`,
  `VcCapP.al`, `tabKZ_cw`).
* **`ipc.transfer_caps_loop.xjQ`**, **`ipc.do_normal_transfer.xjQ`**, top **`ipc.do_ipc_transfer.xjQ`** (MdbXferL's
  texts with the carry).

(gen 160) `XC`'s second clause is the `VcCap` implication paired with MdbPtCapA's `PtSrc` carry (`XJX.insQ`: the
derived cap by `PtSrc.al`); `ArmQIAt.ofXC` gives the `PtCap` clause by `PtSrc.ptCap`.

(A64-S1A gen 32, F1, Architect 23:41Z) **`XV`**: the memory carry beside `XC` — MdbArmVs's `ArmVsK` (every placed
`VsR` word kept) and MdbDelVsZ's `FrC` (every placement's `FrUb` carried), relative to the transfer's start (the
`XJX` base); **`XV.step`** / **`XV.trans`** / **`XV.keep`**. Each step posts it: `XJX.regT` (now with `ArmVsK`, MdbArmVsG's
`ArmVsK.ofFoot` on the `DfW` words) and `regQ` / `fw1Q`, `consQ` (**`FootD.oskTabV`**: `oskTab` with `ArmVsK`, the
`K8.FootD` words `TkW` words; `oskTab` its projection), `insQ` (the `CapW` words are `OS` slot words, `FrC` by
`FrUbP.al`), `bufQ` (**`msg.buf_set.xv`**: the buffer word is a `FrCw` word of the start state by `BufCw`, so off
every placed `VsR` word, MdbArmVsG's `FrCw.notVsR`); the loop / normal / IPC transfers carry it (`do_ipc_transfer.xjQ`
reads `lookup_bufKC`). `ArmQIAt.ofXC` takes the composite's `ArmVs`.

(A64-S1A gen 37) `XC`'s cap carry is MdbPtCapA's `CapSrc` (def body: `PtSrc` → `CapSrc`); `ArmQIAt.ofXC` gives the
cap-source clause by `CapSrc.inv`.

Named premises: none. Case facts: none new; `hks : HeapKsOff H (L.ksb s)` (S1aPlace, ruled gen 136) and `VrOK`
(`DelIn.del.vr`) are read.
-/
import Fl4ProofsA64.P1.MdbSigQ
import Fl4ProofsA64.P1.MdbSendC
import Fl4ProofsA64.P1.MdbCnArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat}

/-! ## The carry -/

variable (st) in
/-- **The `ArmQIAt` carry** (module docstring); (gen 160) with MdbPtCapA's `PtSrc` carry beside the `VcCap`
implication. -/
def XC (OS Vc : Set U64) (s0 s : S) : Prop :=
  ApMap st OS s0 s ∧ ((VcCap st Vc OS s0 → VcCap st Vc OS s) ∧ CapInv st (CapSrc st OS s0) OS s) ∧
    TabKeepOrZero st s0 s

theorem XC.refl (s : S) : XC st OS Vc s s := ⟨ApMap.refl s, ⟨id, CapSrc.refl s⟩, TabKeepOrZero.refl s⟩

theorem XC.trans {s1 s2 s3 : S} (h1 : XC st OS Vc s1 s2) (h2 : XC st OS Vc s2 s3) : XC st OS Vc s1 s3 :=
  ⟨h1.1.trans h2.1, ⟨fun v => h2.2.1.1 (h1.2.1.1 v), CapSrc.trans h1.2.1.2 h2.2.1.2⟩, h1.2.2.trans h2.2.2⟩

theorem XC.keep {s s' : S} (k : OSKeep st OS s s') (t : TabKeep st s s') : XC st OS Vc s s' :=
  ⟨ApMap.keep k, ⟨fun v => v.keepO k, CapSrc.ofOSK k⟩, t.toDel⟩

variable (st) in
/-- (A64-S1A gen 32, F1) **The memory carry beside `XC`** (module docstring): every placed `VsR` word kept
(MdbArmVs's `ArmVsK`) and every placement's `FrUb` carried (MdbDelVsZ's `FrC`). -/
def XV (H : Heap) (OS Vc : Set U64) (s0 s : S) : Prop := ArmVsK st H OS Vc s0 s ∧ FrC st OS s0 s

theorem XV.refl (s : S) : XV st H OS Vc s s := ⟨ArmVsK.refl s, fun _ h => h⟩

/-- A later step keeping every `VsR` word of the first state's placements. -/
theorem XV.step {s0 s1 s2 : S} (h : XV st H OS Vc s0 s1) (hk : L.ksb s2 = L.ksb s1)
    (hK : ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
      VsKeep st (L.ksb s0) Pt s1 s2) (hF : FrC st OS s1 s2) : XV st H OS Vc s0 s2 :=
  ⟨⟨hk.trans h.1.1, fun Ub Pt hvr hf => (h.1.2 Ub Pt hvr hf).trans (hK Ub Pt hvr hf)⟩,
    fun Ub hf => hF Ub (h.2 Ub hf)⟩

theorem XV.trans {s0 s1 s2 : S} (h1 : XV st H OS Vc s0 s1) (h2 : XV st H OS Vc s1 s2) : XV st H OS Vc s0 s2 :=
  h1.step h2.1.1 (fun Ub Pt hvr hf => by
    have k := h2.1.2 Ub Pt (by rw [h1.1.1]; exact hvr) (h1.2 Ub hf)
    rwa [h1.1.1] at k) h2.2

theorem XV.keep {s s' : S} (a : ArmVsK st H OS Vc s s') (k : OSKeep st OS s s') : XV st H OS Vc s s' :=
  ⟨a, fun _ hf => FrUb.keepO hf k⟩

/-- **`ArmQIAt` from the carry** (module docstring). -/
theorem ArmQIAt.ofXC {s0 s : S} (hS : SysL st H Cs OS ia ie s ∧ SymL st H Cs s)
    (hb : ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s)
    (c : XC st OS Vc s0 s) (hV : ArmVs st H OS Vc s0 s) : ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s :=
  ⟨⟨hS.1, hS.2, hb, c.2.1.1, PoolOff.ofTZ c.2.2,
    PoolNamed.of_map c.2.2 fun y hy p b hcy _ _ => let ⟨z, hz, h'⟩ := c.1.2 y hy p b hcy; ⟨z, hz, b, h'⟩,
    fun _ hPI => PoolIdx.of_frame c.2.2.1 c.2.2.old (fun y hy p b h => c.1.1 y hy p b h) hPI,
    CapSrc.inv c.2.1.2, hV⟩, c.2.2⟩

/-- (A64-S1A gen 32) **A `K8.FootD` footprint keeps every `OS` word, the table and every placed `VsR` word**
(`FootD.oskTab`'s body, moved; the `VsR` words by MdbArmVsG's `ArmVsK.ofFoot`, its words `TkW` words). -/
theorem FootD.oskTabV {X Es Vc' Ub Pt : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S}
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (hc0 : 0#u64 ∈ Cs)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (hsub : ∀ b ∈ H.frame, b ∈ H.omega)
    (hE : ∀ e ∈ Es, H e = some .ep ∨ H e = some .ntfn)
    (w : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits Es s s') :
    OSKeep st OS s s' ∧ TabKeep st s s' ∧ ArmVsK st H OS Vc s s' := by
  have F : TabF st H Cs OS s := TabF.of hvr q hkw hc0
  have k : OSKeep st OS s s' := OSKeep.of_in hO w fun x hx b hb h1 h2 hF => by
    rcases hF with hk | hd
    · exact kw7_not_os q hsub hSA hE hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q hb hd
  have hA : ∀ b, (K8.KW st H.tcbs Cs H.frame H.scs H.scBits Es s b ∨ DbgW st H.tcbs Cs s b) →
      ¬ AsW (L.ksb s) b := fun b hd => by
    rcases hd with hd | hd
    · exact fun ha => K8.KW.notAsWE hH F hvr hks hE (fun c hc => q.nodes c hc) hd ha
    · intro ha
      rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · exact F.tcb hH hy (K := 3576#u64) (by simp) ha e.symm
      · exact F.tcb hH hy (K := 3584#u64) (by simp) ha e.symm
      · exact F.node rfl hc (q.nodes c hc) (by rw [debug_val]; omega) ha e.symm
  refine ⟨k, TabKeep.ofW hvr w hA, ArmVsK.ofFoot (Ko := ∅) hH q w (fun b hb => Or.inr (Or.inl
    (hb.elim (fun h => Or.inl (K8.KW.mono h fun e he => hE e he)) fun h => Or.inr (Or.inl h)))) hA⟩

/-- **A `K8.FootD` footprint keeps every `OS` word and the table** (module docstring; A64-S1A gen 32: `oskTabV`'s
projection). -/
theorem FootD.oskTab {X Es Vc' Ub Pt : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S}
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (hc0 : 0#u64 ∈ Cs)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (hsub : ∀ b ∈ H.frame, b ∈ H.omega)
    (hE : ∀ e ∈ Es, H e = some .ep ∨ H e = some .ntfn)
    (w : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits Es s s') : OSKeep st OS s s' ∧ TabKeep st s s' :=
  let h := FootD.oskTabV (Vc := ∅) hH hO hSA hvr hks hkw hc0 q hsub hE w; ⟨h.1, h.2.1⟩

/-! ## The buffer's frame object -/

/-- **The buffer lies in an `other z` object with `12 ≤ z`** (module docstring). -/
def BufK (H : Heap) (b : U64) : Prop :=
  ∃ ptr : U64, ∃ z : Nat, H ptr = some (.other z) ∧ 12 ≤ z ∧ ptr.val ≤ b.val ∧ b.val + 1024 ≤ ptr.val + 2 ^ z

variable (st) in
/-- (A64-S1A gen 30) **The buffer's 1024 bytes are words of the object of a non-device `Frame` cap of an `OS` slot at
`s`** (MdbFpuL's `FrCw`; module docstring). -/
def BufCw (OS : Set U64) (s : S) (b : U64) : Prop :=
  ∀ v : U64, b.val ≤ v.val → v.val < b.val + 1024 → FrCw st OS s v

set_option maxHeartbeats 2000000 in
/-- (A64-S1A gen 30) **`lookup_bufK` with the buffer slot's frame cap exported** (`BufCw`; the body of `lookup_bufK`,
moved; `lookup_bufK` its projection, statement unchanged). -/
theorem lookup_bufKC {s : S} (B : SysL st H Cs OS ia ie s) (hH : HeapOK H) {ct : U64} (hx : sbA ct ∈ OS)
    (hia : (L.mem s (ibA ct)).val % 1024 = 0) :
    msg.lookup_ipc_buffer st s true ct ⦃ b => b ≠ 0#u64 → BufIn H OS b ∧ BufK H b ∧ BufCw st OS s b ⦄ := by
  unfold msg.lookup_ipc_buffer
  have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbA ct) := by simp [obj.Tcb.slot, lift, sbA]
  rw [ipc_buffer_ok, hs]
  simp only [bind_ok]
  rw [capA_eq]
  simp only [bind_ok]
  generalize hcp : capA st s (sbA ct) = cp
  cases cp
  all_goals first | exact (WP.spec_ok _).2 fun h => absurd rfl h | skip
  rename_i ptr sz r d m ep asid va
  show (if d = true then _ else _) ⦃ _ ⦄
  by_cases hd : d = true
  · rw [if_pos hd]; exact (WP.spec_ok _).2 fun h => absurd rfl h
  rw [if_neg hd]
  have hd' : d = false := by simpa using hd
  subst hd'
  show (if r = capability.VM_READ_WRITE then _ else _) ⦃ _ ⦄
  by_cases hrw : r = capability.VM_READ_WRITE
  swap
  · rw [if_neg hrw]
    simp only [↓reduceIte]
    exact (WP.spec_ok _).2 fun h => absurd rfl h
  rw [if_pos hrw]
  obtain ⟨bits, hb, hb64⟩ : ∃ bits : U64, sz.bits = ok bits ∧ bits.val < 64 := by
    cases sz <;> exact ⟨_, rfl, by simp⟩
  rw [hb]
  simp only [bind_ok, lift]
  refine WP.spec_bind (shl1_val hb64) fun size1 hs1 => ?_
  refine (WP.spec_ok _).2 fun _ => ?_
  have hp : FrAt H ptr bits := B.sys.fr _ hx ptr sz r m ep asid va hcp bits hb
  have hFo := (B.fo _ hx ptr sz r m ep asid va hcp bits hb).1
  have h12 : 12 ≤ bits.val := by
    cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp
  have hf := hp.fits hH
  have hal := hp.al hH
  have hP : 2 ^ bits.val = 1024 * 2 ^ (bits.val - 10) := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  have hP4 : 4 ≤ 2 ^ (bits.val - 10) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ bits.val - 10 by omega); simpa using this
  have hns1 : 1 ≤ size1.val := by rw [hs1]; exact Nat.one_le_two_pow
  have hm1 : (core.num.U64.wrapping_sub size1 1#u64).val = 2 ^ bits.val - 1 := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  have hm : (L.mem s (ibA ct) &&& core.num.U64.wrapping_sub size1 1#u64).val =
      (L.mem s (ibA ct)).val % 2 ^ bits.val := by
    rw [UScalar.val_and, hm1, Nat.and_two_pow_sub_one_eq_mod]
  generalize L.mem s (ibA ct) &&& core.num.U64.wrapping_sub size1 1#u64 = o at hm ⊢
  generalize hw : L.mem s (ibA ct) = w at hm hia
  have ho1 : o.val < 2 ^ bits.val := by rw [hm]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have ho2 : o.val % 1024 = 0 := by
    rw [hm, hP, Nat.mod_mul_right_mod]; exact hia
  generalize 2 ^ (bits.val - 10) = Q at hP hP4
  rw [hP] at ho1 hf hal hFo
  have hpa : ptr.val % 1024 = 0 := by
    have := Nat.mod_mul_right_mod ptr.val 1024 Q; rw [hal] at this; omega
  have hv : (wa ptr o).val = ptr.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hQ : o.val + 1024 ≤ 1024 * Q := by omega
  have hpx := hp.toObj_exact  -- E0.2: `BufIn`'s slot-disjointness is object-level
  refine ⟨⟨by rw [hv]; omega, ptr, bits.val, hpx, by rw [hv]; omega, by rw [hv, hP]; omega, fun y hy => ?_⟩,
    ⟨ptr, bits.val, hpx, h12, by rw [hv]; omega, by rw [hv, hP]; omega⟩,
    fun v g1 g2 => ⟨sbA ct, hx, ptr, sz, r, m, ep, asid, va, bits, hcp, hb, by rw [hv] at g1; omega,
      by rw [hv] at g2; rw [hP]; omega⟩⟩
  rw [hP]; exact hFo y hy

/-- **`lookup_ipc_buffer` of a thread on `SysL`: `0` or a `BufIn ∧ BufK` buffer** (MdbRegRL's `lookup_bufIn` text,
the frame object's size kept; A64-S1A gen 30: `lookup_bufKC`'s projection). -/
theorem lookup_bufK {s : S} (B : SysL st H Cs OS ia ie s) (hH : HeapOK H) {ct : U64} (hx : sbA ct ∈ OS)
    (hia : (L.mem s (ibA ct)).val % 1024 = 0) :
    msg.lookup_ipc_buffer st s true ct ⦃ b => b ≠ 0#u64 → BufIn H OS b ∧ BufK H b ⦄ :=
  WP.spec_mono (lookup_bufKC B hH hx hia) fun _ h hb => ⟨(h hb).1, (h hb).2.1⟩

/-- **A buffer word keeps the table** (module docstring). -/
theorem msg.buf_set.tabK {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64} {Z' : U64 → Nat} {s : S} (hH : HeapOK H)
    (hks : HeapKsOff H (L.ksb s)) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s) Pt') {buf : U64} (hb : BufIn H OS buf) (hK : BufK H buf)
    {j v : U64} (hj : j.val < 128) :
    msg.buf_set st s buf j v ⦃ s' => TabKeep st s s' ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s2 e => ?_
  subst e
  obtain ⟨hal, -⟩ := hb
  obtain ⟨ptr, z, hp, hz, h1, h2⟩ := hK
  have hf := hH.fits ptr _ hp
  simp only [HKind.bits] at hf
  have hv : (wa buf (core.num.U64.wrapping_mul j 8#u64)).val = buf.val + 8 * j.val := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have w : WritesIn st s (L.wr s (wa buf (core.num.U64.wrapping_mul j 8#u64)) v)
      (· = wa buf (core.num.U64.wrapping_mul j 8#u64)) :=
    writesIn_wr (by unfold Aligned; rw [hv]; omega)
  exact TabKeep.ofW hvr w fun b e ha => frObj_notAsW hks hkw hp hz (by rw [e, hv]; omega) (by rw [e, hv]; omega) ha

/-- (A64-S1A gen 32, F1) **A buffer word keeps every `VsR` word of the placements of a state `s0` whose `FrCw`
words hold the buffer** (`BufCw` at `s0`, MdbArmVsG's `FrCw.notVsR`), given the step's `OSKeep`. -/
theorem msg.buf_set.xv {Vc : Set U64} {s0 s : S} (hH : HeapOK H) {buf : U64} (hb : BufIn H OS buf)
    (hK : BufK H buf) (hc : BufCw st OS s0 buf) (x : XV st H OS Vc s0 s) {j v : U64} (hj : j.val < 128) :
    msg.buf_set st s buf j v ⦃ s' => OSKeep st OS s s' → XV st H OS Vc s0 s' ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s2 e => ?_
  subst e
  obtain ⟨hal, -⟩ := hb
  obtain ⟨ptr, z, hp, -, h1, h2⟩ := hK
  have hf := hH.fits ptr _ hp
  simp only [HKind.bits] at hf
  have hv : (wa buf (core.num.U64.wrapping_mul j 8#u64)).val = buf.val + 8 * j.val := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have w : WritesIn st s (L.wr s (wa buf (core.num.U64.wrapping_mul j 8#u64)) v)
      (· = wa buf (core.num.U64.wrapping_mul j 8#u64)) :=
    writesIn_wr (by unfold Aligned; rw [hv]; omega)
  exact fun k => x.step w.1 (fun Ub Pt hvr hf => VsKeep.of_w hvr.al w fun b hb e => FrCw.notVsR hvr hf
    (hc b (by rw [e, hv]; omega) (by rw [e, hv]; omega)) hb) fun _ hf => FrUb.keepO hf k

/-! ## The steps with the carry -/

section steps
variable {Xq : Set U64} {s0 : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hc0 : 0#u64 ∈ Cs)
include hH hO hc0

/-- A register of any thread keeps the table. -/
theorem XJX.regT {Vc' Ub Pt : Set U64} {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) {t r v : U64} (ht : t ∈ H.tcbs)
    (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ∧ OSKeep st OS s s' ∧ TabKeep st s s' ∧
      ArmVsK st H OS Vc s s' ⦄ := by
  obtain ⟨Q, R, q⟩ := h.blk.1
  have F : TabF st H Cs OS s := TabF.of hvr q h.sys.ly.ksw hc0
  exact WP.spec_mono (WP.spec_and (XJX.reg hH hO h ht hr)
    (obj.Tcb.set_reg.dfX (c := L.curW s) (Ko := ∅) (v := v) (LvC.of_blkX h.blk) ht hr))
    fun _ ⟨⟨h', k⟩, d, _⟩ => ⟨h', k, TabKeep.ofW hvr d.w fun b hd =>
      DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd, ArmVsK.ofFoot hH q d.w (fun b hd => Or.inl hd)
        fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd⟩

/-- A register of any thread, with the carry. -/
theorem XJX.regQ {Vc' Ub Pt : Set U64} {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) {t r v : U64} (ht : t ∈ H.tcbs)
    (hr : r.val < 384) (x : XV st H OS Vc s0 s) :
    obj.Tcb.set_reg st t s r v ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s0 s' ⦄ :=
  WP.spec_mono (XJX.regT (Vc := Vc) hH hO hc0 h hvr ht hr) fun _ ⟨h', k, t, a⟩ => ⟨h', XC.keep k t, x.trans (XV.keep a k)⟩

/-- A word of a `BufIn ∧ BufK` buffer, with the carry. -/
theorem XJX.bufQ {Vc' Ub Pt : Set U64} {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) {buf : U64}
    (hb : BufIn H OS buf) (hK : BufK H buf) (h0 : buf ≠ 0#u64) {j v : U64} (hj : j.val < 128)
    (hc : BufCw st OS s0 buf) (x : XV st H OS Vc s0 s) :
    msg.buf_set st s buf j v ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s0 s' ⦄ :=
  WP.spec_mono (WP.spec_and (WP.spec_and (XJX.buf hH hO h hb h0 (v := v) hj)
    (msg.buf_set.tabK (v := v) hH hks h.sys.ly.ksw hvr hb hK hj)) (msg.buf_set.xv (v := v) hH hb hK hc x hj))
    fun _ ⟨⟨⟨h', k⟩, t⟩, x'⟩ => ⟨h', XC.keep k t, x' k⟩

/-- A TCB's `FAULT_W1` word, with the carry. -/
theorem XJX.fw1Q {Vc' Ub Pt : Set U64} {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) {t v : U64} (ht : t ∈ H.tcbs)
    (x : XV st H OS Vc s0 s) :
    XJX st H Cs OS ia ie Ac Xq s0 (L.wr s (wa t 3392#u64) v) ∧ XC st OS Vc s (L.wr s (wa t 3392#u64) v) ∧
      XV st H OS Vc s0 (L.wr s (wa t 3392#u64) v) := by
  obtain ⟨Q, R, q⟩ := h.blk.1
  have F : TabF st H Cs OS s := TabF.of hvr q h.sys.ly.ksw hc0
  have C := LvC.of_blkX h.blk
  have d : DF st H Cs (L.curW s) ∅ s (L.wr s (wa t 3392#u64) v) :=
    tcb_wr_df C ht (by simp) (by simp) (by simp) (by simp) (by unfold LvO; simp)
  have k := DFB.oskX (Bw := fun _ => False) hO h.blk (fun _ _ _ _ _ h => h) (DFB.ofDF d)
  exact ⟨XJX.fw1 hH hO h ht, XC.keep k (TabKeep.ofW hvr d.w fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd),
    x.trans (XV.keep (ArmVsK.ofFoot hH q d.w (fun b hd => Or.inl hd)
      fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd) k)⟩

/-- `consQ` with every `OS` word kept (A64-S1A gen 41). -/
theorem XJX.consS {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {c : U64} (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => XJX st H Cs OS ia ie Ac Xq s r.2 ∧ XC st OS Vc s r.2 ∧
      XV st H OS Vc s r.2 ∧ OSKeep st OS s r.2 ⦄ := by
  obtain ⟨Q, R, q⟩ := h.blk.1
  refine WP.spec_mono (WP.spec_and (XJX.cons hA a P hSA h hc)
    (K8.schedcontext.update_consumed.blkX hA s a c h.blk hc)) ?_
  rintro ⟨c1, s1⟩ ⟨h1, -, f1, -⟩
  obtain ⟨k, t, v⟩ := FootD.oskTabV (Vc := Vc) hH hO hSA hvr hks h.sys.ly.ksw hc0 q h.blk.2.2.2.2.sub
    (fun e he => absurd he (Set.notMem_empty e)) (K8.Foot.d f1)
  exact ⟨h1, XC.keep k t, XV.keep v k, k⟩

/-- `update_consumed` of a heap SC at the start state, with the carry. -/
theorem XJX.consQ {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {c : U64} (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => XJX st H Cs OS ia ie Ac Xq s r.2 ∧ XC st OS Vc s r.2 ∧
      XV st H OS Vc s r.2 ⦄ :=
  WP.spec_mono (XJX.consS hH hO hc0 hA a P hSA hks hvr h hc) fun r h => by
    obtain ⟨_, _⟩ := r
    exact ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 2000000 in
/-- `cdt.insert` of `derive_cap`'s result into the loop's destination, with the carry. -/
theorem XJX.insQ (hW : WinOK H.tcbs H.omega) {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64} {Z' : U64 → Nat} {s : S}
    (h : XJX st H Cs OS ia ie Ac Xq s0 s) (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s) Pt') {x d : U64}
    (hx : x ∈ OS) (hD : XD st H OS s d) (hd0 : d ≠ 0#u64) {G : List (List U64)} {par : U64 → Option U64}
    (hT : TreeA st OS G par s) {nc : capability.Cap} (C : InsCU nc (capA st s x)) (hw : CapRt.EncWf nc)
    (hnc : nc ≠ .Null) (hut : isUtA (capA st s x) = true → ∀ z, ¬ Mdb.Desc par z x)
    (hE : ApE nc (capA st s x)) (xv : XV st H OS Vc s0 s) :
    cdt.insert st s nc x d ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s0 s' ⦄ := by
  obtain ⟨hdO, hdN, -, -, -⟩ := hD hd0
  have hxd : x ≠ d := fun e => C.nn (by rw [e]; exact hdN)
  have nn := (h.sys.sys.stz.1.1.mdbS.lnk hO hx).2
  refine WP.spec_and (XJX.ins hH hO hW h hx hD hd0 hT C hw hnc hut) ?_
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hx hdO hxd (hO.canon hW hdO) rfl C.nn hw nn) ?_
  rintro s' ⟨w, -, ed, -, -, ek, es⟩
  have xv' : XV st H OS Vc s s' := by
    refine ⟨ArmVsK.ofW w fun _ _ hvr' _ b hw hv => ?_, fun Ub' hf z hz => ?_⟩
    · rcases hw with ⟨t, ht, -⟩ | ⟨hin, -⟩
      · exact absurd ht (Set.notMem_empty t)
      · exact hvr'.os b hv hin
    · by_cases e1 : z = d
      · rw [e1, ed]; exact FrUbP.al (Or.inl C.al) C.fe (hf x hx)
      by_cases e2 : z = x
      · subst e2
        rcases es with e | ⟨_, _, _, _, e⟩
        · rw [e]; exact hf z hz
        · rw [e]; exact fun _ _ _ _ _ _ _ h => by cases h
      · rw [ek z hz e2 e1]; exact hf z hz
  refine ⟨⟨ApMap.ins hx hdO ed es ek (ApI.of C.fe hE) hdN, ⟨fun V z hz => ?_, fun z hz => ?_⟩, tabKZ_cw hvr rfl w⟩,
    xv.trans xv'⟩
  rotate_left
  · by_cases e1 : z = d
    · rw [e1, ed]; exact CapSrc.al (Or.inl C.al) C.fe (CapSrc.of_slot hx rfl)
    by_cases e2 : z = x
    · subst e2
      rcases es with e | ⟨p, b, j, dd, e⟩
      · rw [e]; exact CapSrc.of_slot hz rfl
      · rw [e]; exact CapSrc.ut s p b j dd
    · rw [ek z hz e2 e1]; exact CapSrc.of_slot hz rfl
  by_cases e1 : z = d
  · rw [e1, ed]; exact VcCapP.al (Or.inl C.al) C.fe (V x hx)
  by_cases e2 : z = x
  · subst e2
    rcases es with e | ⟨p, b, j, dd, e⟩
    · rw [e]; exact V z hz
    · rw [e]; exact VcCapP.ut Vc p b j dd
  · rw [ek z hz e2 e1]; exact V z hz

end steps

/-! ## The transfer's slot fact -/

/-- (A64-S1A gen 41) **The slot fact of a transfer**: every `OS` slot keeps its capability, or one derived copy of a
slot's capability went into an empty slot and that source's untyped index may have moved. -/
def XferSlots (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s r : S) : Prop :=
  (∀ z ∈ OS, capA st r z = capA st s z) ∨ ∃ src ∈ OS, ∃ dest ∈ OS, src ≠ dest ∧ capA st s dest = .Null ∧
    (∃ q c, objects.derive_cap st q src (capA st s src) = ok (.Ok c) ∧ capA st r dest = c) ∧
    FullA (capA st r src) (capA st s src) ∧ ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st r z = capA st s z

theorem XferSlots.refl (s : S) : XferSlots st OS s s := Or.inl fun _ _ => rfl

theorem XferSlots.keep {s q r : S} (h : XferSlots st OS s q) (k : ∀ z ∈ OS, capA st r z = capA st q z) :
    XferSlots st OS s r := by
  rcases h with same | ⟨src, hs, dest, hd, ne, empty, ⟨x, c, derived, new⟩, turned, others⟩
  · exact Or.inl fun z hz => (k z hz).trans (same z hz)
  · exact Or.inr ⟨src, hs, dest, hd, ne, empty, ⟨x, c, derived, (k dest hd).trans new⟩, (k src hs).symm ▸ turned,
      fun z hz n1 n2 => (k z hz).trans (others z hz n1 n2)⟩

theorem XferSlots.before {s q r : S} (k : ∀ z ∈ OS, capA st q z = capA st s z) (h : XferSlots st OS q r) :
    XferSlots st OS s r := by
  rcases h with same | ⟨src, hs, dest, hd, ne, empty, ⟨x, c, derived, new⟩, turned, others⟩
  · exact Or.inl fun z hz => (same z hz).trans (k z hz)
  · exact Or.inr ⟨src, hs, dest, hd, ne, (k dest hd).symm.trans empty, ⟨x, c, k src hs ▸ derived, new⟩,
      k src hs ▸ turned, fun z hz n1 n2 => (others z hz n1 n2).trans (k z hz)⟩

/-- `cdt.insert`'s slots: the new capability, the source possibly turned, every other slot kept. -/
theorem cdt.insert.slots (hO : OSOK H.tcbs H.omega H.frame OS) {s : S} (hm : MdbS st OS s) {nc : capability.Cap}
    {src dest : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hdc : obj.sext48 dest = ok dest)
    (hsc0 : capA st s src ≠ .Null) (hw : CapRt.EncWf nc) :
    cdt.insert st s nc src dest ⦃ s' => capA st s' dest = nc ∧ FullA (capA st s' src) (capA st s src) ∧
      ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st s' z = capA st s z ⦄ := by
  have next := (hm.lnk hO hsrc).2
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF hO (LR.self s) hsrc hd hsd hdc rfl hsc0 hw next)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd rfl hw next)) fun s' ⟨⟨_, _, new, _, _, others, _⟩, turned⟩ => ?_
  exact ⟨new, turned, others⟩

/-! ## `transfer_caps` and the transfer -/

set_option maxHeartbeats 4000000 in
/-- **`transfer_caps`' loop with the carry and the slot fact** (A64-S1A gen 41). -/
theorem ipc.transfer_caps_loop.xjS {Xq Vc' Ub Pt : Set U64} {s0 s : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hc0 : 0#u64 ∈ Cs) (hW : WinOK H.tcbs H.omega)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rb : U64}
    {out : msginfo.MessageInfo} {dest i : U64} (h : XJX st H Cs OS ia ie Ac Xq s0 s) (hD : XD st H OS s dest)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hb : BufIn H OS rb) (hK : BufK H rb) (h0 : rb ≠ 0#u64)
    (hcw : BufCw st OS s0 rb) (xv : XV st H OS Vc s0 s) :
    ipc.transfer_caps_loop st s extra ep rb out dest i ⦃ r =>
      XJX st H Cs OS ia ie Ac Xq s0 r.1 ∧ XC st OS Vc s r.1 ∧ XV st H OS Vc s0 r.1 ∧ XferSlots st OS s r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ipc.transfer_caps_loop
  apply loop.spec_decr_nat (measure := fun y => 3 - y.2.2.2.val)
    (inv := fun y => (XJX st H Cs OS ia ie Ac Xq s0 y.1 ∧ XC st OS Vc s y.1 ∧ XV st H OS Vc s0 y.1) ∧
      XD st H OS y.1 y.2.2.1 ∧ (y.2.2.1 ≠ 0#u64 → ∀ z ∈ OS, capA st y.1 z = capA st s z) ∧
      XferSlots st OS s y.1)
  · rintro ⟨s1, o1, d1, j⟩ ⟨⟨h1, c1, x1⟩, hd1, w1, S1⟩
    have hk1 : L.ksb s1 = L.ksb s := c1.2.2.1
    have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s1) Pt := by rw [hk1]; exact hvr
    have hks1 : HeapKsOff H (L.ksb s1) := by rw [hk1]; exact hks
    unfold ipc.transfer_caps_loop.body
    refine spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩
    have hj' : j.val < 3 := by simpa using hj
    have hl : (UScalar.cast .Usize j).val < extra.val.length := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> simp [e]
      rw [extra.property, UScalar.cast_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
    simp only [lift, bind_ok]
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra _ hl) fun sl hsl => ?_
    simp only [obj.Slot.is_null, bind_ok]
    refine spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩) fun hsl0 => ?_
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra _ hl) fun x hxs => ?_
    have hxO : x ∈ OS := hx x (hxs ▸ List.getElem_mem hl) (by rw [hxs, ← hsl]; simpa using hsl0)
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (P0.ipc.unwrapped_badge.p0 (capA st s1 x) ep) fun o _ => ?_
    rcases o with _ | badge
    · simp only [obj.Slot.is_null, bind_ok]
      refine spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩) fun hd0 => ?_
      have hd0' : d1 ≠ 0#u64 := by simpa using hd0
      obtain ⟨G, par, hT⟩ := h1.sys.sys.stz.1.1.tu
      refine WP.spec_bind (WP.spec_and (WP.spec_and (derive_insCU hO hT h1.sys.sys.stz.1.2.1 hxO)
        (objects.derive_cap.apE s1 x (capA st s1 x)))
        (spec_eqv (P0.objects.derive_cap.p0 st s1 x (capA st s1 x) L.total))) fun r ⟨⟨hr, hra⟩, eq, _⟩ => ?_
      rcases r with c | _
      · simp only
        by_cases hc0' : c = .Null
        · subst hc0'
          rw [is_null_t, bind_ok]
          simp only [↓reduceIte]
          exact (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩
        rw [is_null_f hc0', bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨C, hw, hut⟩ := hr c rfl hc0'
        obtain ⟨hdO, hdN, -, -, -⟩ := hd1 hd0'
        have hxd : x ≠ d1 := fun e => C.nn (by rw [e]; exact hdN)
        refine WP.spec_bind (WP.spec_and
          (XJX.insQ (Vc := Vc) hH hO hc0 hW h1 hvr1 hxO hd1 hd0' hT C hw hc0' hut (hra c rfl) x1)
          (cdt.insert.slots hO h1.sys.sys.stz.1.1.mdbS hxO hdO hxd (hO.canon hW hdO) C.nn hw))
          fun s2 ⟨⟨h2, c2, x2⟩, new, turned, others⟩ => ?_
        have S2 : XferSlots st OS s s2 := XferSlots.before (w1 hd0')
          (Or.inr ⟨x, hxO, d1, hdO, hxd, hdN, ⟨s1, c, eq, new⟩, turned, others⟩)
        step
        exact ⟨h2, c1.trans c2, x2, fun h => absurd rfl h, fun h => absurd rfl h, S2, by omega⟩
      · exact (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩
    · simp only [msg.BUF_CAPS, msg.BUF_USER_DATA, msg.MSG_MAX_LENGTH]
      step
      step
      try simp only [lift, bind_ok]
      have hix : (core.num.U64.wrapping_add i3 j).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      refine WP.spec_bind (WP.spec_and (XJX.bufQ (Vc := Vc) hH hO hc0 h1 hks1 hvr1 hb hK h0 (v := badge) hix hcw x1)
        (XJX.buf hH hO h1 hb h0 (v := badge) hix)) fun s2 ⟨⟨h2, c2, x2⟩, _, k2⟩ => ?_
      step*
      exact ⟨h2, c1.trans c2, x2, hd1.keep k2, fun nz z hz => (k2.capA hz).trans (w1 nz z hz),
        S1.keep fun z hz => k2.capA hz, by omega⟩
  · exact ⟨⟨h, XC.refl s, xv⟩, hD, fun _ _ _ => rfl, XferSlots.refl s⟩

set_option maxHeartbeats 4000000 in
/-- **`transfer_caps`' loop with the carry** (MdbXferL's `ipc.transfer_caps_loop.xjX` text). -/
theorem ipc.transfer_caps_loop.xjQ {Xq Vc' Ub Pt : Set U64} {s0 s : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hc0 : 0#u64 ∈ Cs) (hW : WinOK H.tcbs H.omega)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rb : U64}
    {out : msginfo.MessageInfo} {dest i : U64} (h : XJX st H Cs OS ia ie Ac Xq s0 s) (hD : XD st H OS s dest)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hb : BufIn H OS rb) (hK : BufK H rb) (h0 : rb ≠ 0#u64)
    (hcw : BufCw st OS s0 rb) (xv : XV st H OS Vc s0 s) :
    ipc.transfer_caps_loop st s extra ep rb out dest i ⦃ r =>
      XJX st H Cs OS ia ie Ac Xq s0 r.1 ∧ XC st OS Vc s r.1 ∧ XV st H OS Vc s0 r.1 ⦄ :=
  WP.spec_mono (ipc.transfer_caps_loop.xjS (Vc := Vc) (out := out) (i := i) hH hO hc0 hW hks hvr h hD hx hb hK h0 hcw
    xv) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The normal transfer's copy-phase invariant: `XJX`, every `OS` word and the table kept since `s`. -/
def XKoQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac Xq : Set U64)
    (s s2 : S) : Prop :=
  (XJX st H Cs OS ia ie Ac Xq s s2 ∧ OSKeep st OS s s2) ∧ TabKeep st s s2

set_option maxHeartbeats 4000000 in
/-- **`do_normal_transfer` with the carry and the slot fact** (A64-S1A gen 41). -/
theorem ipc.do_normal_transfer.xjS {Xq Rp Nt Vc' Ub Pt : Set U64} {s : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hc0 : 0#u64 ∈ Cs) (hW : WinOK H.tcbs H.omega)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (hTy : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hTS : TcbSlotsOS H.tcbs OS)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {snd sb ep badge rcv rb : U64} {grant : Bool} (hs : snd ∈ H.tcbs)
    (hr : rcv ∈ H.tcbs) (hb : rb ≠ 0#u64 → BufIn H OS rb ∧ BufK H rb ∧ BufCw st OS s rb) :
    ipc.do_normal_transfer st s snd sb ep badge grant rcv rb ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ∧ XferSlots st OS s s' ⦄ := by
  have hP : P0.StoreTotal st := L.total
  have hR : ∀ s2 r v, (XKoQ st H Cs OS ia ie Ac Xq s s2 ∧ XV st H OS Vc s s2) → r.val < 384 →
      obj.Tcb.set_reg st rcv s2 r v ⦃ s3 => XKoQ st H Cs OS ia ie Ac Xq s s3 ∧ XV st H OS Vc s s3 ⦄ :=
    fun s2 _ _ ⟨h2, x2⟩ hr' => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s2) Pt := by rw [h2.2.1]; exact hvr
      exact WP.spec_mono (XJX.regT (Vc := Vc) hH hO hc0 h2.1.1 hvr2 hr hr')
        fun _ ⟨h3, k3, t3, a3⟩ => ⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x2.trans (XV.keep a3 k3)⟩
  have hB : rb ≠ 0#u64 → ∀ s2 j v, (XKoQ st H Cs OS ia ie Ac Xq s s2 ∧ XV st H OS Vc s s2) → j.val < 128 →
      msg.buf_set st s2 rb j v ⦃ s3 => XKoQ st H Cs OS ia ie Ac Xq s s3 ∧ XV st H OS Vc s s3 ⦄ :=
    fun h0 s2 _ _ ⟨h2, x2⟩ hj => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s2) Pt := by rw [h2.2.1]; exact hvr
      have hks2 : HeapKsOff H (L.ksb s2) := by rw [h2.2.1]; exact hks
      exact WP.spec_mono (WP.spec_and (WP.spec_and (XJX.buf hH hO h2.1.1 (hb h0).1 h0 hj)
        (msg.buf_set.tabK hH hks2 h2.1.1.sys.ly.ksw hvr2 (hb h0).1 (hb h0).2.1 hj))
        (msg.buf_set.xv hH (hb h0).1 (hb h0).2.1 (hb h0).2.2 x2 hj))
        fun _ ⟨⟨⟨h3, k3⟩, t3⟩, x3⟩ => ⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x3 k3⟩
  have hs0 : snd ∈ OS := by have := hTS snd hs 0#u64 (by simp); rwa [slotIdx0] at this
  have hr0 : rcv ∈ OS := by have := hTS rcv hr 0#u64 (by simp); rwa [slotIdx0] at this
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (P0.msg.msg_info.p0 st s snd hP) fun tag _ => ?_
  refine WP.spec_bind (Pₘ := fun e : Aeneas.Std.Array obj.Slot 3#usize => ∀ x ∈ e.val, x ≠ 0#u64 → x ∈ OS)
    ?_ fun extra hx => ?_
  · split
    · refine WP.spec_bind (ipc.lookup_extra_caps.cov hTy hs0 sb tag) fun r hr' => ?_
      rcases r with e | _
      · exact (WP.spec_ok _).2 fun x hx h0 => (hr' e rfl x hx h0).1
      · exact (WP.spec_ok _).2 fun x hx h0 => absurd (by simpa [ipc.NO_EXTRA_CAPS] using hx) h0
    · exact (WP.spec_ok _).2 fun x hx h0 => absurd (by simpa [ipc.NO_EXTRA_CAPS] using hx) h0
  refine WP.spec_bind (msg.copy_mrs.gx (I := fun s2 => XKoQ st H Cs OS ia ie Ac Xq s s2 ∧ XV st H OS Vc s s2)
    (snd := snd) (sb := sb) (n := tag.length) ⟨⟨⟨h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩ hR hB) ?_
  rintro ⟨n, s1⟩ ⟨⟨⟨h1, k1⟩, t1⟩, x1⟩
  try simp only [WP.uncurry'_pair]
  have c1 : XC st OS Vc s s1 := XC.keep k1 t1
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s1) Pt := by rw [t1.1]; exact hvr
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [t1.1]; exact hks
  have S1 : XferSlots st OS s s1 := Or.inl fun z hz => k1.capA hz
  refine WP.spec_bind (Pₘ := fun r : msginfo.MessageInfo × S =>
    XJX st H Cs OS ia ie Ac Xq s r.2 ∧ XC st OS Vc s r.2 ∧ XV st H OS Vc s r.2 ∧ XferSlots st OS s r.2) ?_ ?_
  · unfold ipc.transfer_caps
    refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun out _ => ?_
    have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x0 _ => ?_
    simp only [obj.Slot.is_null, bind_ok]
    refine spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩) fun _ =>
      spec_ite (fun _ => (WP.spec_ok _).2 ⟨h1, c1, x1, S1⟩) fun h0 => ?_
    have hTy1 := hTy.keep k1
    refine WP.spec_bind (ipc.get_receive_slot.cov hTy1 hr0 rb) fun d hd => ?_
    have hD : XD st H OS s1 d := fun hd0 => by
      obtain ⟨hdO, hcv, hdN⟩ := hd hd0
      have hof := SlotCov.offs hH h1.sys hcv
      exact ⟨hdO, hdN, SlotCov.covZ hO hTy1 h1.sys.sys.stz.1.1 hdO hcv, hof.2.2, hof.2.1⟩
    refine WP.spec_bind (ipc.transfer_caps_loop.xjS (Vc := Vc) (out := out) (i := 0#u64) hH hO hc0 hW hks1 hvr1 h1 hD hx
      (hb h0).1 (hb h0).2.1 h0 (hb h0).2.2 x1) ?_
    rintro ⟨s2, o2, i⟩ ⟨h2, c2, x2, S2⟩
    exact (WP.spec_ok _).2 ⟨h2, c1.trans c2, x2, XferSlots.before (fun z hz => k1.capA hz) S2⟩
  rintro ⟨out, s2⟩ ⟨h2, c2, x2, S2⟩
  try simp only [WP.uncurry'_pair]
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s2) Pt := by rw [c2.2.2.1]; exact hvr
  refine WP.spec_bind (Pₘ := fun s3 => XJX st H Cs OS ia ie Ac Xq s s3 ∧ XC st OS Vc s s3 ∧ XV st H OS Vc s s3 ∧
    XferSlots st OS s s3) ?_ fun s3 ⟨h3, c3, x3, S3⟩ => ?_
  · unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
      WP.spec_mono (WP.spec_and
        (XJX.regQ (Vc := Vc) hH hO hc0 h2 hvr2 hr (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1]) x2)
        (XJX.reg hH hO h2 hr (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1])))
        fun _ ⟨⟨h', c', x'⟩, _, k⟩ => ⟨h', c2.trans c', x', S2.keep fun z hz => k.capA hz⟩
  · have hvr3 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s3) Pt := by rw [c3.2.2.1]; exact hvr
    exact WP.spec_mono (WP.spec_and
      (XJX.regQ (Vc := Vc) hH hO hc0 h3 hvr3 hr (by simp [layout.reg.BADGE, layout.reg.X0]) x3)
      (XJX.reg hH hO h3 hr (by simp [layout.reg.BADGE, layout.reg.X0])))
      fun _ ⟨⟨h', c', x'⟩, _, k⟩ => ⟨h', c3.trans c', x', S3.keep fun z hz => k.capA hz⟩

set_option maxHeartbeats 4000000 in
/-- **`do_normal_transfer` with the carry** (MdbXferL's `ipc.do_normal_transfer.xjX` text). -/
theorem ipc.do_normal_transfer.xjQ {Xq Rp Nt Vc' Ub Pt : Set U64} {s : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hc0 : 0#u64 ∈ Cs) (hW : WinOK H.tcbs H.omega)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (hTy : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hTS : TcbSlotsOS H.tcbs OS)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {snd sb ep badge rcv rb : U64} {grant : Bool} (hs : snd ∈ H.tcbs)
    (hr : rcv ∈ H.tcbs) (hb : rb ≠ 0#u64 → BufIn H OS rb ∧ BufK H rb ∧ BufCw st OS s rb) :
    ipc.do_normal_transfer st s snd sb ep badge grant rcv rb ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ⦄ :=
  WP.spec_mono (ipc.do_normal_transfer.xjS (Vc := Vc) hH hO hc0 hW hks hvr hTy hTS h hs hr hb) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **`do_ipc_transfer` with the carry and the slot fact** (A64-S1A gen 41). -/
theorem ipc.do_ipc_transfer.xjS {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Xq Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ∧ XferSlots st OS s s' ⦄ := by
  have hP : P0.StoreTotal st := L.total
  have h := XJX.start B Y hbk
  have hH := P.heap
  have hO := P.os
  have hc0 := P.core0
  unfold ipc.do_ipc_transfer
  have hsb : sbA rcv ∈ OS := by rw [sbA_slotIdx]; exact hTS rcv hr 2#u64 (by simp)
  refine WP.spec_bind (lookup_bufKC B hH hsb (B.ipc rcv hr)) fun rb hb => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s hP) fun ft _ => ?_
  split
  · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s false snd hP) fun sb _ => ?_
    exact ipc.do_normal_transfer.xjS hH hO hc0 P.win hks hvr P.ty hTS h hs hr hb
  · have hk : ∀ s2, (XJX st H Cs OS ia ie Ac Xq s s2 ∧ XC st OS Vc s s2 ∧ XV st H OS Vc s s2 ∧ OSKeep st OS s s2) →
        L.ksb s2 = L.ksb s :=
      fun s2 h2 => h2.2.1.2.2.1
    refine WP.spec_mono (ipc.do_fault_transfer.gx
      (I := fun s2 => XJX st H Cs OS ia ie Ac Xq s s2 ∧ XC st OS Vc s s2 ∧ XV st H OS Vc s s2 ∧ OSKeep st OS s s2)
      ⟨h, XC.refl s, XV.refl s, OSKeep.rfl' s⟩
      (fun s2 _ _ h2 hr' => WP.spec_mono (WP.spec_and (XJX.regQ (Vc := Vc) hH hO hc0 h2.1
        (by rw [hk s2 h2]; exact hvr) hr hr' h2.2.2.1) (XJX.reg hH hO h2.1 hr hr'))
          fun _ ⟨⟨h', c', x'⟩, _, k⟩ => ⟨h', h2.2.1.trans c', x', OSKeep.trans' h2.2.2.2 k⟩)
      (fun h0 s2 _ _ h2 hj => WP.spec_mono (WP.spec_and (XJX.bufQ (Vc := Vc) hH hO hc0 h2.1
        (by rw [hk s2 h2]; exact hks) (by rw [hk s2 h2]; exact hvr) (hb h0).1 (hb h0).2.1 h0 hj (hb h0).2.2 h2.2.2.1)
        (XJX.buf hH hO h2.1 (hb h0).1 h0 hj))
          fun _ ⟨⟨h', c', x'⟩, _, k⟩ => ⟨h', h2.2.1.trans c', x', OSKeep.trans' h2.2.2.2 k⟩)
      (fun s2 v h2 => by
        have e := XJX.fw1Q (Vc := Vc) hH hO hc0 h2.1 (t := snd) (v := v) (by rw [hk s2 h2]; exact hvr) hs h2.2.2.1
        have C := LvC.of_blkX h2.1.blk
        have d : DF st H Cs (L.curW s2) ∅ s2 (L.wr s2 (wa snd 3392#u64) v) :=
          tcb_wr_df C hs (by simp) (by simp) (by simp) (by simp) (by unfold LvO; simp)
        have k := DFB.oskX (Bw := fun _ => False) hO h2.1.blk (fun _ _ _ _ _ h => h) (DFB.ofDF d)
        exact ⟨e.1, h2.2.1.trans e.2.1, e.2.2, OSKeep.trans' h2.2.2.2 k⟩)
      (fun hc0' => WP.spec_mono (XJX.consS hH hO hc0 hA a P hSA hks hvr h ((hbk.2.2.1.2.2.bound snd hs hc0').1))
        fun r h => by
          obtain ⟨_, _⟩ := r
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)) fun s' h =>
      ⟨h.1, h.2.1, h.2.2.1, Or.inl fun z hz => h.2.2.2.capA hz⟩

set_option maxHeartbeats 4000000 in
/-- **`do_ipc_transfer` with the carry** (MdbXferL's `ipc.do_ipc_transfer.xjX` text; module docstring). -/
theorem ipc.do_ipc_transfer.xjQ {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Xq Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ⦄ :=
  WP.spec_mono (ipc.do_ipc_transfer.xjS (Vc := Vc) hA a P hSA hTS hks hvr B Y hbk hs hr) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
