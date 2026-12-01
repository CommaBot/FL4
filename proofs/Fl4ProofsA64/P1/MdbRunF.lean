/-
P1 (aarch64, gen 153): **the VCPU Run frame on `SysL ∧ SymL`** (Architect 12:30Z ruling, item 4: `decode_run` to
`ArmQIAt` via `ofSusW` + `ofDFBs`): MdbSspTail's `SusW` footprint with the run frame's words.

* **`RunW H Cs Vc OS s0`**: `SusW` (the `K8.KW` words with the heap's endpoints, the debug-list words, the VCPU words
  `VcW Vc`, the threads' `RUN_VCPU` words) or a MdbFpuL `FrBw H OS` word (a word of an `other z` frame object of the
  heap, `12 ≤ z`, in `Ω \ Sg`, off every `OS` slot). `decode_run` writes: the stall (node words), the VCPU's
  `OWNER_CPU` / `RUN_*` / register words and its bound TCB's registers (`write_state_from_frame`), the caller's
  `RUN_VCPU` / `STATE` words, and in `vcpu::check` the bound notification's state word and `complete_run`'s run
  frame (`FrBw`: the caller's IPC-buffer slot holds a non-device frame of the heap, `FrameOK`), the VCPU's
  `RUN_CALLER`, the caller's registers / `RUN_VCPU` / `STATE` words.
* **`DMU H Cs Vc OS p q`** (record): MdbSspBind's `DMR` over `RunW`. `DMR.toU`, `DMU.trans`.
* **`SysL.dfMDU`**: MdbSspBind's `SysL.dfMDR` for a `DMU p q` step (`dfMDR`'s body with the `FrBw` case: off the
  `OS` slots by `FrBw`, an `HW` word as an `Ω` word, no `IPC_BUFFER` word since in `Ω`); `dfMDR` itself untouched
  (to avoid rebuilding its cone; it can become a projection at the next cleanup).
* **`ArmQIAt.ofRunW`**: MdbSspTail's `ArmQIAt.ofSusW` for a `RunW` footprint (the `FrBw` case as MdbRegRQ's
  `ofDFBs`: off the `OS` slots, no table word by `frObj_notAsW`).
* (gen 155, Architect 13:26Z item 2) **`RunB`** = `RunW` or a thread's bound-VCPU word (TCB + 3664, written by
  `vcpu::set_bound` in SetTCB / `unbind`), as gen 152's `SusW` extends `SspW` by 3672: `RunB.ksb` / `trans`,
  **`DMB`** (`DMU` over `RunB`), `DMU.toB`, `DMB.trans`, **`RunB.osk`** (3664 is a `K7.KW` word), **`SysL.dfMDB`**
  (`dfMDU`'s body with the 3664 case; `dfMDU` now its projection, statement unchanged) and **`ArmQIAt.ofRunBK`**
  (the shared close from the table facts; `ofRunW` and MdbRunQ's `ofRunW0` / `ofRunB0` its projections, statements
  unchanged).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ArmQIAt.ofRunBK` also posts the `ArmVsK` it builds (last conjunct);
`ofRunW` takes its first two (statement unchanged).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbRegRQ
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

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {sd : S}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The run's words** (module docstring). -/
def RunW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc OS : Set U64) (sd s0 : S) (b : U64) : Prop :=
  SusW st H Cs Vc s0 b ∨ (FrBw H OS b ∧ FrCw st OS sd b)

theorem RunW.ksb {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0) (h : RunW st H Cs Vc OS sd s1 b) :
    RunW st H Cs Vc OS sd s0 b :=
  h.imp (SusW.ksb hk) id

theorem RunW.trans {s1 s2 s3 : S} (w1 : WritesIn st s1 s2 (RunW st H Cs Vc OS sd s1))
    (w2 : WritesIn st s2 s3 (RunW st H Cs Vc OS sd s2)) : WritesIn st s1 s3 (RunW st H Cs Vc OS sd s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (RunW.ksb w1.1)

/-- **`DMR` over `RunW`** (module docstring). -/
structure DMU (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc OS : Set U64) (sd : S) (p q : U64) (s s' : S) :
    Prop where
  w : WritesIn st s s' (RunW st H Cs Vc OS sd s)
  lv : ∀ x, x ≠ p → x ≠ q → LiveQ st H Cs s' x → LiveQ st H Cs s x
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'

theorem DMR.toU {p q : U64} {s s' : S} (d : DMR st H Cs Vc p q s s') : DMU st H Cs Vc OS sd p q s s' :=
  ⟨d.w.mono fun _ h => Or.inl h, d.lv, d.idle, d.isc, d.vr, d.sym⟩

theorem DMU.trans {p q : U64} {s1 s2 s3 : S} (d1 : DMU st H Cs Vc OS sd p q s1 s2)
    (d2 : DMU st H Cs Vc OS sd p q s2 s3) : DMU st H Cs Vc OS sd p q s1 s3 :=
  ⟨RunW.trans d1.w d2.w, fun x hp hq hl => d1.lv x hp hq (d2.lv x hp hq hl), d2.idle.trans d1.idle,
    d2.isc.trans d1.isc, d2.vr, d2.sym⟩

/-- **A `RunW` step writing no liveness word but the `STATE` word of `c`** (not blocked on reply), the endpoint /
notification states monotone, is a `DMU c q` step (MdbSusQ's `DMR.ofNoneE` with `LvX.tc c 3328`). -/
theorem DMU.ofTc {c q : U64} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (f : WritesIn st s s' (RunW st H Cs Vc OS sd s))
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc c 3328) s s') (M : EpM st H s s')
    (hc : L.mem s (stA c) ≠ sched.TS_BLOCKED_ON_REPLY) : DMU st H Cs Vc OS sd c q s s' := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have ht3 : ∀ y k, (LvX.tc c 3328).t y k → k = 3328 := fun _ _ e => e.2
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g (fun y k e => by rw [ht3 y k e]; decide),
    Y.yld.lv hX.2.2.yt g (fun y k e => by rw [ht3 y k e]; decide) (fun _ _ e => (e : False).elim)⟩
  have VR' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim)
    (fun _ _ e => e) (BorK.of_lvS g fun y k e => by rw [e.1]; exact hc)
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun x => x = c) s s' :=
    LvK.ofLv g (fun _ _ e => e.1) (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)
      (fun _ e => (e : False).elim)
  have lm : LvM st H Cs c s s' := LvM.ofNzXL (NzX.ofLvK (K.mono fun _ e => Or.inl e)
    (fun e he _ => M.1 e he) (fun n hn _ => M.2 n hn)) Y Y' hz h0
  refine ⟨f, fun x hp _ hl => lm x hp hl, g.idle, ?_, VR', Y'⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => absurd e.2 (by decide)

/-! ## (gen 155) The bound-VCPU word -/

/-- **(gen 155) The run's words and the threads' bound-VCPU words** (`tl::VCPU`, offset 3664; module docstring). -/
def RunB (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc OS : Set U64) (sd s0 : S) (b : U64) : Prop :=
  RunW st H Cs Vc OS sd s0 b ∨ ∃ y ∈ H.tcbs, b = wa y 3664#u64

theorem RunB.ksb {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0) (h : RunB st H Cs Vc OS sd s1 b) :
    RunB st H Cs Vc OS sd s0 b :=
  h.imp (RunW.ksb hk) id

theorem RunB.trans {s1 s2 s3 : S} (w1 : WritesIn st s1 s2 (RunB st H Cs Vc OS sd s1))
    (w2 : WritesIn st s2 s3 (RunB st H Cs Vc OS sd s2)) : WritesIn st s1 s3 (RunB st H Cs Vc OS sd s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (RunB.ksb w1.1)

/-- **(gen 155) `DMU` over `RunB`** (module docstring). -/
structure DMB (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc OS : Set U64) (sd : S) (p q : U64) (s s' : S) :
    Prop where
  w : WritesIn st s s' (RunB st H Cs Vc OS sd s)
  lv : ∀ x, x ≠ p → x ≠ q → LiveQ st H Cs s' x → LiveQ st H Cs s x
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'

theorem DMU.toB {p q : U64} {s s' : S} (d : DMU st H Cs Vc OS sd p q s s') : DMB st H Cs Vc OS sd p q s s' :=
  ⟨d.w.mono fun _ h => Or.inl h, d.lv, d.idle, d.isc, d.vr, d.sym⟩

theorem DMB.trans {p q : U64} {s1 s2 s3 : S} (d1 : DMB st H Cs Vc OS sd p q s1 s2)
    (d2 : DMB st H Cs Vc OS sd p q s2 s3) : DMB st H Cs Vc OS sd p q s1 s3 :=
  ⟨RunB.trans d1.w d2.w, fun x hp hq hl => d1.lv x hp hq (d2.lv x hp hq hl), d2.idle.trans d1.idle,
    d2.isc.trans d1.isc, d2.vr, d2.sym⟩

/-- **(gen 155) A `RunB` footprint keeps every `OS` word** (the `OS` cases of `dfMDU` / `ofRunW`, with the 3664
word a `K7.KW` word as the 3672 one). -/
theorem RunB.osk {s s' : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (w : WritesIn st s s' (RunB st H Cs Vc OS sd s)) : OSKeep st OS s s' := by
  obtain ⟨Q, R, q0⟩ := hB.1
  have hSg := hB.2.2.2.2
  exact OSKeep.of_in hO w fun x hx b hb h1 h2 hF => by
    rcases hF with (((hk | hd | hv) | ⟨y, hy, e⟩) | hf) | ⟨y, hy, e⟩
    · exact kw7_not_os (Es := EH H) q0 hSg.sub hSA (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q0 hb hd
    · exact hV.os b hv ⟨x, hx, h1, h2⟩
    · exact kw7_not_os (Es := EH H) q0 hSg.sub hSA (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3672#u64, by simp, by simp, by simp, by simp, e⟩)
    · exact hf.1.2.2 x hx ⟨h1, h2⟩
    · exact kw7_not_os (Es := EH H) q0 hSg.sub hSA (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3664#u64, by simp, by simp, by simp, by simp, e⟩)

set_option maxHeartbeats 1000000 in
/-- **(gen 155) A `DMB p q` step keeps `SysL ∧ SymL`** (`dfMDU`'s body with the 3664 case: an `HW` TCB field, not
`IPC_BUFFER` by `field_ne`). -/
theorem SysL.dfMDB {p q : U64} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hVc : ∀ b, VcW Vc b → b ∈ H.omega)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS)
    (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (hq : ∀ k, H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (B : SysL st H Cs OS ia ie s) (d : DMB st H Cs Vc OS sd p q s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB
  obtain ⟨Q, R, q0⟩ := h.1
  have k : OSKeep st OS s s' := RunB.osk hO hSA hV hB d.w
  obtain ⟨⟨⟨hS, hR, hVu, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := Vc) (Ub := ∅) hH hVu hK q0 hVc (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hVu k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (by
        rcases hw with (((hk | hd | hv) | ⟨y, hy, e⟩) | hf) | ⟨y, hy, e⟩
        · exact kw8_hw hk
        · exact dbgw_hw hd
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hVc _ hv))))
        · exact Or.inl ⟨y, hy, 3672#u64, by simp, e⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl hf.1.1.1)))
        · exact Or.inl ⟨y, hy, 3664#u64, by simp, e⟩) y0 hy0 p b i hc) u,
      CoverA.keepO hC k d.w.1⟩, ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  have ib : IbK st H.tcbs s s' := IbK.of_w q0.tcbs d.w fun y hy hb => by
    rcases hb with (((hk | hd | hv) | ⟨y', hy', e⟩) | hf) | ⟨y', hy', e⟩
    · exact ib_not_blkX h hy (Or.inl hk)
    · exact ib_not_blkX h hy (Or.inr hd)
    · exact out_ne_field (K := 3512#u64) (q0.omega _ (hVc _ hv)) hy (q0.tcbs y hy) (by simp) rfl
    · exact field_ne (K1 := 3512#u64) (K2 := 3672#u64) (q0.tcbs y hy) (q0.tcbs y' hy') (by simp) (by simp)
        (fun _ => by simp) e
    · exact out_ne_field (K := 3512#u64) (q0.omega _ hf.1.1.1) hy (q0.tcbs y hy) (by simp) rfl
    · exact field_ne (K1 := 3512#u64) (K2 := 3664#u64) (q0.tcbs y hy) (q0.tcbs y' hy') (by simp) (by simp)
        (fun _ => by simp) e
  refine ⟨⟨sys', LiveNamed.transfer B.ln (fun x k' hx hl _ => ?_) (NamesKept.keepO k), d.vr,
    B.ly.of_ub d.w.1 d.idle d.isc u, B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv d.idle d.isc,
    B.sc.keepO k, CtOff.ks d.w.1 (CapInv.keepO B.ct k), FrOff.ks d.w.1 (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, B.ipc.keep ib⟩, d.sym⟩
  by_cases e : x = p
  · subst e
    obtain ⟨y, hy, hn⟩ := hp k' hx
    exact Or.inr ⟨y, hy, by rw [k.capA hy]; exact hn⟩
  by_cases e' : x = q
  · subst e'
    obtain ⟨y, hy, hn⟩ := hq k' hx
    exact Or.inr ⟨y, hy, by rw [k.capA hy]; exact hn⟩
  · exact Or.inl ⟨hx, d.lv x e e' hl⟩

/-- **A `DMU p q` step keeps `SysL ∧ SymL`** (module docstring; gen 155: a projection of `SysL.dfMDB`). -/
theorem SysL.dfMDU {p q : U64} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hVc : ∀ b, VcW Vc b → b ∈ H.omega)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS)
    (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (hq : ∀ k, H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (B : SysL st H Cs OS ia ie s) (d : DMU st H Cs Vc OS sd p q s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfMDB hH hO hV hVc hB hSA hp hq B d.toB

/-- (A64-S1A gen 28; gen 31: moved here from MdbArmVsW) **A `RunB` word is a `TkW` word or an `FrCw` word at the
decode's state** (MdbArmVsG's `TkW`; the `FrBw` disjunct's `FrCw`). -/
theorem RunB.tk {s0 : S} {b : U64} (h : RunB st H Cs Vc OS sd s0 b) : TkW st H Cs Vc s0 b ∨ FrCw st OS sd b := by
  rcases h with (h | h) | ⟨y, hy, e⟩
  · exact Or.inl (SusW.tk h)
  · exact Or.inr h.2
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨y, hy, 3664#u64, by simp, e⟩)))

/-- **(gen 155) The shared close across a `RunB` footprint** (the body of `ofRunW`, with the 3664 case: no table
word by `TabF.tcb`): `ArmQIAt ∧ TabKeep` from the table facts at `s3` and `OSKeep`. -/
theorem ArmQIAt.ofRunBK {s3 s' : S} {Ac3 Ac' : Set U64} (hH : HeapOK H)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt) (hks3 : HeapKsOff H (L.ksb s3))
    (F : TabF st H Cs OS s3) (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s3)
    (w : WritesIn st s3 s' (RunB st H Cs Vc OS s3 s3)) (k : OSKeep st OS s3 s')
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s3 s' ∧ TabKeep st s3 s' ∧ ArmVsK st H OS Vc s3 s' := by
  obtain ⟨Q, Rq, q⟩ := h3.1
  have hA : ∀ b, RunB st H Cs Vc OS s3 s3 b → ¬ AsW (L.ksb s3) b := by
    intro b hd
    rcases hd with (((hd | hd | hv) | ⟨y, hy, e⟩) | hf) | ⟨y, hy, e⟩
    · exact fun ha => K8.KW.notAsWE hH F hvr hks3 (fun _ he => he) (fun c hc => q.nodes c hc) hd ha
    · intro ha
      rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · exact F.tcb hH hy (K := 3576#u64) (by simp) ha e.symm
      · exact F.tcb hH hy (K := 3584#u64) (by simp) ha e.symm
      · exact F.node rfl hc (q.nodes c hc) (by rw [debug_val]; omega) ha e.symm
    · exact fun ha => hvr.vc b (Or.inr ha) hv
    · exact fun ha => F.tcb hH hy (K := 3672#u64) (by simp) ha e.symm
    · obtain ⟨ptr, z, hp, hz, h1, h2⟩ := hf.1.2.1
      exact fun ha => frObj_notAsW hks3 F.ksw hp hz h1 h2 ha
    · exact fun ha => F.tcb hH hy (K := 3664#u64) (by simp) ha e.symm
  have vk : ArmVsK st H OS Vc s3 s' := ArmVsK.ofFoot (Ko := ∅) hH q w (fun b hb => Or.inr (RunB.tk hb)) hA
  exact (fun h => ⟨h.1, h.2, vk⟩) (ArmQIAt.ofWK hvr w hA k hS hb vk.toVs)

/-- **`ArmQIAt ∧ TabKeep` from a post-install state across a `RunW` footprint** (module docstring; `ofSusW` with
the `FrBw` case; gen 155: a projection of `ofRunBK`). -/
theorem ArmQIAt.ofRunW {s0 s3 s' : S} {Ac3 Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R3 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s3) (hks : HeapKsOff H (L.ksb s0)) (hc0 : 0#u64 ∈ Cs)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s3)
    (w : WritesIn st s3 s' (RunW st H Cs Vc OS s3 s3)) (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s3 s' ∧ TabKeep st s3 s' := by
  obtain ⟨Q, Rq, q⟩ := h3.1
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := by rw [R3.jv.ksb]; exact I.del.vr
  have hks3 : HeapKsOff H (L.ksb s3) := by rw [R3.jv.ksb]; exact hks
  have wB : WritesIn st s3 s' (RunB st H Cs Vc OS s3 s3) := w.mono fun _ h => Or.inl h
  exact (fun h => ⟨h.1, h.2.1⟩) (ArmQIAt.ofRunBK I.del.heap hvr hks3 (TabF.of hvr q R3.sys.ly.ksw hc0) h3 wB
    (RunB.osk I.del.os I.del.sca I.del.vc h3 wB) hS hb)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
