/-
# P2 (AArch64 top, stage-2 prep): **`AvoidW`, the write (and core-owned read) cut of rules 7 and 8**

The AArch64 ownership map with the VCPU rules (P2-A64V's `P2/OwnMapVcpu.lean`, `OwnMapV.ownV`, not imported here)
gives, beside `OwnMap.own` (unchanged):

* **rule 7**: every word of a VCPU object `v` (4 KiB, `InW v 0x1000`) other than its binding word `TCB` (offset 0,
  `VcpuGate o := o = 0`, the gate's) to `lock v`; under `own` every VCPU word is the gate's (region `.none`);
* **rule 8**: of a TCB `t` with a bound VCPU (`vcpuOf t ≠ 0`), the guest registers `REGS[0 .. reg::COUNT)`
  (offsets `0x100 ..< 0x100 + 37 * 8`, `ELR_EL1` 512 and `FAULT_IP` 528 among them) and (the Architect's ruling of
  21:29Z) its lazy FP/SIMD image `tcb::FPU ..< FPU_USE + 8` (`0x440 ..< 0x688`, `FpOffA`) to `lock (vcpuOf t)`, and
  its `STATE` (3328) to the gate; under `own` they are the home core's (`AFFINITY`). (P2-A64V's `OwnMapVcpu`
  rule 8 is to be widened by the FP/SIMD image at integration.)

So an `own`-level local path lifts to `ownV` (P2-A64 gen 11 §3, `liftV`) only if its accepted runs write none of
these words and read none of rule 8's lock words as the core's. The paths' sets are the maximal `own` ones
(`VmRS` / `VmWS`, `MaxR` / `MaxW`) and contain such words (a bound guest homed on this core), so the statement is
about the **runs**: an accepted run is the same run on the store guarded to the cut sets

* `wsW WS`: `WS` without rule-8 words (`GuestWA`: registers and `STATE` of a bound TCB) and rule-7 words
  (`InVcA`: any VCPU word);
* `rsW RS`: `RS` without rule 8's lock words (`GRegA`: registers of a bound TCB). Rule 8's `STATE` is the
  gate's under `ownV` (a gate-only read there), and every VCPU word is the gate's under `own`, so neither is read
  "as core-owned"; a lift still has to cut rule 7's lock words out of a maximal read set (x86_64's `rsV`,
  `E2EVCutP.AvoidV`), which is not part of this ruling.

`AvoidW` is stated over a **gate-only record `vcpuOf : U64 → U64`** of every TCB's `VCPU` word (P2-A64V's
`KLayoutV.vcpuOf`) and the VCPU object set `Vc`, not over P2-A64V's `KLayoutV` / `ownV`, so it builds on this
branch and plugs into `liftV` at integration (`K.vcpuOf`, `K.vcpus`). The word ranges are rule 7 / 8's
(`InVcA` = `OwnMapV.InVcpu`, `GuestWA` = `OwnMapV.GuestW`, `GuestOffA` = `OwnMapV.GuestOff`).

Entry facts (`VcEnt`, asked at the entry state of each run, as P2-A64V's `VxPre` / `VrPre` do):
* `vof` [J]: the record agrees with memory on every TCB (P2-A64V's `VcpuOfOK`, a `Pre` field there);
* `ctub` [P]: the current thread has no bound VCPU — fl4-kernel `crates/fl4-kernel-aarch64/src/entry.rs:549`
  (`if v != 0 { … run_entry(false, …) }`: an entry whose current thread has a bound VCPU goes to the serial gate;
  the timer-IRQ local path is taken only for `v == 0`, entry.rs:525; the syscall and VM-fault local paths only
  after line 549).

Layout fact `VcNone` [J] (P2-A64V's `RegionOKV.none`): VCPU words lie in `own`'s region `.none`.

Proved here:
* **`set_timer_avoidW`**: `AvoidW` for `set_timer_localPathG2`. The accepted run writes this core's tree words
  (the keys' timer fields), the caller's registers and `STATE`, the current SC; the caller is unbound (`ctub`);
  the target's `VCPU` word is read (a gate field, outside rule 8's offsets) and checked zero, but no target word in
  rule 8's offsets is touched. No [W].
* **`irq_avoidW`**: `AvoidW` for `irq_localPathG2`. Quiet and round-robin cases proved (the run touches the
  caller, this core's node, the current and the release head's SC, the earliest armed thread's `TmWords`, all
  outside rule 8 but the caller's). The **fire case** relies on **`FW` [W]**, the cut-set form of
  `irq_localPathG2`'s own fire-case premise `hF` [W] (the woken threads' words; P2-A64T gen 8 is closing `hF` /
  `hFm` on another branch): exactly where `irq_localPathG2` relies on `hF`.

The VM-fault path (`vm_localPath`) is in `P2/AvoidWAVm.lean`.

Premises: `VcNone` [J], `VcEnt.vof` [J], `VcEnt.ctub` [P], irq `FW` [W]; the paths' own premises.
-/
import Fl4ProofsA64.P2.StOnce
import Fl4ProofsA64.P2.TmOnce
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## Rule 7 / 8's words, over a gate-only `vcpuOf` -/

/-- The lazy FP/SIMD image of a TCB: `tcb::FPU = 0x440`, `FPU_SIZE = 576`, `FPU_USE = 0x680`, i.e. `0x440 ..< 0x688`
(`crates/fl4-core/src/arch/aarch64/layout.rs:28-32`, `crates/fl4-arch-aarch64/src/fpu.rs:21-27, :255-268`). -/
def FpOffA (o : Nat) : Prop := 1088 ≤ o ∧ o < 1672

/-- Rule 8's lock offsets of a TCB: the registers `REGS[0 .. reg::COUNT)` (`0x100 ..< 0x228`) and (the Architect's
ruling of 21:29Z) the FP/SIMD image `FpOffA` (`0x440 ..< 0x688`), read and written for a bound guest only by the
entry glue / trusted EL2 code (`VmRunFrameA`), never by a local path. -/
def RegOffA (o : Nat) : Prop := (256 ≤ o ∧ o < 552) ∨ FpOffA o

/-- Rule 8's offsets of a TCB: the registers and `STATE` (3328) (`OwnMapV.GuestOff`). -/
def GuestOffA (o : Nat) : Prop := RegOffA o ∨ o = 3328

/-- A register of a TCB with a bound VCPU: rule 8's `lock (vcpuOf t)` words. -/
def GRegA (K : KLayout) (vcpuOf : U64 → U64) (b : U64) : Prop :=
  ∃ t, region K b = .tcb t ∧ vcpuOf t ≠ 0#u64 ∧ RegOffA (b.val - t.val)

/-- A rule-8 word: a register or `STATE` of a TCB with a bound VCPU (`OwnMapV.GuestW`). -/
def GuestWA (K : KLayout) (vcpuOf : U64 → U64) (b : U64) : Prop :=
  ∃ t, region K b = .tcb t ∧ vcpuOf t ≠ 0#u64 ∧ GuestOffA (b.val - t.val)

/-- A rule-7 word: a word of a VCPU object (4 KiB, `OwnMapV.InVcpu`). -/
def InVcA (Vc : Set U64) (b : U64) : Prop := ∃ v ∈ Vc, InW v 4096 b

/-- A word no rule-7 or rule-8 write may touch. -/
def NcW (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (b : U64) : Prop :=
  ¬ GuestWA K vcpuOf b ∧ ¬ InVcA Vc b

/-- **`VcNone`** [J] (P2-A64V's `RegionOKV.none`): VCPU words lie in `own`'s region `.none`. -/
def VcNone (K : KLayout) (Vc : Set U64) : Prop := ∀ v ∈ Vc, ∀ b, InW v 4096 b → region K b = .none

/-- The read set cut to words that are not rule 8's lock words. -/
def rsW (K : KLayout) (vcpuOf : U64 → U64) (R : U64 → Prop) (x : U64) : Prop := R x ∧ ¬ GRegA K vcpuOf x

/-- The write set cut to words no rule 7 / 8 decides. -/
def wsW (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (W : U64 → Prop) (x : U64) : Prop :=
  W x ∧ NcW K Vc vcpuOf x

/-- **The entry facts about bound VCPUs** (module docstring): `vof` [J] (the gate-only record is memory's),
`ctub` [P] (fl4-kernel `entry.rs:549`: the current thread of a local entry has no bound VCPU). -/
structure VcEnt (K : KLayout) (vcpuOf : U64 → U64) (m : U64 → U64) (ct : U64) : Prop where
  /-- [J] P2-A64V's `VcpuOfOK`. -/
  vof : ∀ t, K.heap t = some .tcb → m (fld t oVCPU) = vcpuOf t
  /-- [P] entry.rs:549. -/
  ctub : vcpuOf ct = 0#u64

section path
variable {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- `VcEnt` at an entry state of the path `P`. -/
def VcQ (K : KLayout) (vcpuOf : U64 → U64) {own : (U64 → U64) → U64 → Owner U64 U64}
    (P : E2E.LocalPath own cls ko User) (s : P.S) : Prop :=
  VcEnt K vcpuOf (P.L.mem s) (P.L.curW s)

/-- **`AvoidW`** (module docstring; P2-A64 gen 11 §3's write cut): from an entry state satisfying `Pre` and
`VcEnt`, an accepted run of the path is the same run on the store guarded to the cut sets `rsW RS` / `wsW WS`
(it writes no rule-7 / rule-8 word and reads no rule-8 lock word), and a declined run's `DecSet` holds no rule-7 /
rule-8 word. -/
structure AvoidW (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (P : E2E.LocalPath (own K) cls ko User) :
    Prop where
  acc : ∀ s a r, P.Pre s → VcQ K vcpuOf P s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
    P.F P.ar (guard P.st (rsW K vcpuOf (P.RS s)) (wsW K Vc vcpuOf (P.WS s))) s a = ok r
  ds : ∀ s x, P.Pre s → VcQ K vcpuOf P s → P.DS s x → NcW K Vc vcpuOf x

end path

/-! ## Words by region -/

section region
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

theorem greg_guest {b : U64} (h : GRegA K vcpuOf b) : GuestWA K vcpuOf b :=
  let ⟨t, h1, h2, h3⟩ := h
  ⟨t, h1, h2, Or.inl h3⟩

theorem ngR_of_ne {b : U64} (h : ∀ t, region K b ≠ .tcb t) : ¬ GRegA K vcpuOf b :=
  fun ⟨t, hr, _, _⟩ => h t hr

theorem ngR_of_tcb {b t : U64} (hr : region K b = .tcb t) (h : vcpuOf t = 0#u64 ∨ ¬ RegOffA (b.val - t.val)) :
    ¬ GRegA K vcpuOf b := by
  rintro ⟨t', hr', hv, ho⟩
  rw [hr] at hr'
  obtain rfl : t = t' := Region.tcb.inj hr'
  rcases h with h | h
  · exact hv h
  · exact h ho

theorem ncW_of_ne (hVn : VcNone K Vc) {b : U64} (h : ∀ t, region K b ≠ .tcb t) (h' : region K b ≠ .none) :
    NcW K Vc vcpuOf b :=
  ⟨fun ⟨t, hr, _, _⟩ => h t hr, fun ⟨v, hv, hb⟩ => h' (hVn v hv b hb)⟩

theorem ncW_of_tcb (hVn : VcNone K Vc) {b t : U64} (hr : region K b = .tcb t)
    (h : vcpuOf t = 0#u64 ∨ ¬ GuestOffA (b.val - t.val)) : NcW K Vc vcpuOf b := by
  refine ⟨?_, fun ⟨v, hv, hb⟩ => by rw [hVn v hv b hb] at hr; cases hr⟩
  rintro ⟨t', hr', hv, ho⟩
  rw [hr] at hr'
  obtain rfl : t = t' := Region.tcb.inj hr'
  rcases h with h | h
  · exact hv h
  · exact h ho

theorem ngR_of_ncW {b : U64} (h : NcW K Vc vcpuOf b) : ¬ GRegA K vcpuOf b := fun g => h.1 (greg_guest g)

end region

section lay
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {s : S}

theorem _root_.Fl4ProofsA64.P2.StLay.ngR_tcb (hL : StLay K st T Scs Z s) (hT : TcbPlaced T) {y k : U64} (hy : y ∈ T)
    (h1 : 256 ≤ k.val) (h2 : k.val < 4096) (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA k.val) :
    ¬ GRegA K vcpuOf (core.num.U64.wrapping_add y k) := by
  have e : (core.num.U64.wrapping_add y k).val - y.val = k.val := by rw [field_val (hT y hy) h2]; omega
  exact ngR_of_tcb (hL.tcb y hy k h1 h2) (by rw [e]; exact h)

theorem _root_.Fl4ProofsA64.P2.StLay.ncW_tcb (hVn : VcNone K Vc) (hL : StLay K st T Scs Z s) (hT : TcbPlaced T) {y k : U64} (hy : y ∈ T)
    (h1 : 256 ≤ k.val) (h2 : k.val < 4096) (h : vcpuOf y = 0#u64 ∨ ¬ GuestOffA k.val) :
    NcW K Vc vcpuOf (core.num.U64.wrapping_add y k) := by
  have e : (core.num.U64.wrapping_add y k).val - y.val = k.val := by rw [field_val (hT y hy) h2]; omega
  exact ncW_of_tcb hVn (hL.tcb y hy k h1 h2) (by rw [e]; exact h)

theorem _root_.Fl4ProofsA64.P2.StLay.ncW_node (hVn : VcNone K Vc) (hL : StLay K st T Scs Z s) {o : U64} (ho : o.val < 4288) :
    NcW K Vc vcpuOf (L.nodeAt s (L.cpu s) o) :=
  ncW_of_ne hVn (fun t => by rw [hL.nd o ho]; intro e; cases e) (by rw [hL.nd o ho]; intro e; cases e)

theorem _root_.Fl4ProofsA64.P2.StLay.ncW_sc (hVn : VcNone K Vc) (hL : StLay K st T Scs Z s) {p b : U64} (hp : p ∈ Scs)
    (hb : InSC p (Z p) b) : NcW K Vc vcpuOf b :=
  ncW_of_ne hVn (fun t => by rw [hL.sc p hp b hb]; intro e; cases e) (by rw [hL.sc p hp b hb]; intro e; cases e)

theorem ngR_none {b : U64} (h : region K b = .none) : ¬ GRegA K vcpuOf b :=
  ngR_of_ne (fun t => by rw [h]; intro e; cases e)

/-- A tree word (`TW` of `StKeys`): a key's timer field or a node word. -/
theorem tw_ncW (hVn : VcNone K Vc) (hL : StLay K st T Scs Z s) (hT : TcbPlaced T) {target w : U64}
    (h : TW st s (L.cpu s) (StKeys st T s target) w) : NcW K Vc vcpuOf w := by
  rcases h with ⟨z, hz, k, h1, h2, -, rfl⟩ | ⟨o, ho, -, rfl⟩
  · exact hL.ncW_tcb hVn hT hz.1 (by omega) (by omega) (Or.inr (by unfold GuestOffA RegOffA FpOffA; omega))
  · exact hL.ncW_node hVn ho

end lay

/-! ## `TCB_SetTimer` -/

section st
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {target : U64} {m : U64 → U64} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) (n : I64)

/-- **No word of `StRd` is a rule-8 lock word** (the case split of `st_rd_own`; the caller unbound; P2-A64X gen 15:
`hcs` (the current SC is P1's) in place of `StOk`, for the declines). -/
theorem st_rd_ngR (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) {w : U64} (htg : target ∈ T) (hcs : L.cscW s ∈ Scs)
    (hc : vcpuOf (L.curW s) = 0#u64) (h : StRd st T Z s target w) : ¬ GRegA K vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  rcases h with h | ⟨k, h1, h2, -, -, rfl⟩ | (rfl | rfl) | rfl | rfl | h | ⟨hne, rfl | h⟩
  · exact ngR_of_ncW (tw_ncW (Vc := Vc) hVn hL hT h)
  · exact hL.ngR_tcb hT h0.curT h1 h2 (Or.inl hc)
  · exact hL.ngR_tcb hT htg (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))
  · exact hL.ngR_tcb hT htg (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))
  · exact ngR_none hL.dom
  · exact ngR_none hL.dtm
  · exact ngR_of_ncW (hL.ncW_sc (Vc := Vc) hVn hcs h)
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts hI hne
    exact hL.ngR_tcb hT r1 (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))
  · obtain ⟨-, -, -, r4, -⟩ := rel_facts hI hne
    exact ngR_of_ncW (hL.ncW_sc (Vc := Vc) hVn r4 h)

/-- **No word of `StWr` is a rule-7 / rule-8 word** (the case split of `st_wr_own`; the caller unbound). -/
theorem st_wr_ncW (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) {w : U64} (ho : StOk st Scs s target) (hc : vcpuOf (L.curW s) = 0#u64)
    (h : StWr st T Z s target w) : NcW K Vc vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hq := scq_of hI.2.2.1.1 hI.2.2.2.2 ho.csc
  rcases h with h | ⟨k, h1, h2, -, rfl⟩ | h | rfl
  · exact tw_ncW hVn hL hT h
  · exact hL.ncW_tcb hVn hT h0.curT h1 (by omega) (Or.inl hc)
  · exact hL.ncW_sc hVn ho.csc h.inSC
  · exact hL.ncW_sc hVn ho.csc hq.2.2.1.1

/-- **`StDec`'s words are no rule-7 / rule-8 words** (the caller's `FAULT_IP`, the caller unbound; two node
words). -/
theorem st_dec_ncW (hVn : VcNone K Vc) {s : S} (hE : StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s)
    (hc : vcpuOf (L.curW s) = 0#u64) {q : U64} (hq : StDec st s q) : NcW K Vc vcpuOf q := by
  have h0 := hE.inv.1.choose_spec.choose_spec
  have ht' : TcbAddr (L.curW s) := h0.tcbs _ h0.curT
  rcases hq with rfl | rfl | rfl
  · obtain ⟨k, hk, e⟩ := regA_eq (t := L.curW s) ht' (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hk' : k.val = 528 := by rw [hk]; simp [layout.reg.FAULT_IP]
    rw [e]
    exact hE.lay.ncW_tcb hVn h0.tcbs h0.curT (by omega) (by omega) (Or.inl hc)
  · exact hE.lay.ncW_node hVn (by simp [layout.node.CUR_TIME])
  · exact hE.lay.ncW_node hVn (by simp [layout.node.CONSUMED])

/-- **`AvoidW` for `TCB_SetTimer`** (module docstring): `set_timer_localPathG2`'s accepted runs read and write
within the cut sets, its declines write no rule-7 / rule-8 word. Premises: `VcNone` [J] and the path's own; at
each entry `VcEnt` (`ctub` [P] used; `vof` not needed: no word of the target in rule 8's offsets is touched). -/
theorem set_timer_avoidW (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hNU : ∀ s, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ K.user)
    (hVn : VcNone K Vc) :
    AvoidW K Vc vcpuOf (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
      ar n hA hK hUO hm hEU hlk hNU) where
  acc := by
    intro s a r hE hQ h hr
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a') at h
    change localtimer.handle_set_timer_local
      (guard st (rsW K vcpuOf (MaxR K st lk s)) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a n target =
        ok (true, s', a')
    have hE' : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s := hE
    have hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s) := hQ
    have hc := hQ'.ctub
    have hI := hE'.ent.inv
    have hL := hE'.ent.lay
    have htg := hE'.ent.tg
    have hAff := hE'.ent.aff
    exact set_timer_acc ar hA hI htg
      (fun ho _ ha hw => ⟨⟨st_rd_own hI hL hAff htg ho hw, ha, st_rd_nu hI hL htg ho hw⟩,
        st_rd_ngR hVn hI hL htg ho.csc hc hw⟩)
      (fun ho _ ha hw => ⟨⟨st_wr_own hI hL ho hw, ha⟩, st_wr_ncW hVn hI hL ho hc hw⟩)
      (fun ho => ⟨⟨st_rd_own hI hL hAff htg ho (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hL.domA, hL.domU⟩,
        ngR_none hL.dom⟩)
      (fun ho => ⟨⟨st_rd_own hI hL hAff htg ho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hL.dtmA,
        hL.dtmU⟩, ngR_none hL.dtm⟩) h
  ds := fun s x hE hQ hx =>
    st_dec_ncW hVn (hE : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s).ent
      (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)).ctub hx

end st

/-! ## The timer interrupt -/

section irq
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {irq : U64} {m : U64 → U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **No word of `TmWords` is a rule-8 lock word** (the case split of `tmw_own`: the earliest armed thread's
`AFFINITY`, timer words, `BOUND_NTFN`, `STATE`, `BLOCK_OBJ`, `REPLY_OBJ` lie outside the registers; its bound
notification's words are a notification's). -/
theorem tmw_ngR {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s)
    (hY : IrqLay K st Nt irq s) {w : U64} (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hw : TmWords st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) w) : ¬ GRegA K vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
  rcases hw with ⟨k, hk, rfl⟩ | ⟨-, ⟨k, hk, rfl⟩ | ⟨hb, rfl | rfl⟩⟩
  · exact hL.ngR_tcb hT q1 (by omega) (by omega) (Or.inr (by unfold RegOffA FpOffA; omega))
  · exact hL.ngR_tcb hT q1 (by omega) (by omega) (Or.inr (by unfold RegOffA FpOffA; omega))
  all_goals
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
  · exact ngR_of_ne fun t => by
      rw [hY.ntw _ hNt layout.ntfn.TAIL_STATE (by simp [layout.ntfn.TAIL_STATE])]; intro e; cases e
  · exact ngR_of_ne fun t => by
      rw [hY.ntw _ hNt layout.ntfn.BOUND_TCB (by simp [layout.ntfn.BOUND_TCB])]; intro e; cases e

/-- **No word of `IrqRd` is a rule-8 lock word** (the case split of `irq_rd_own`; the caller unbound). -/
theorem irq_rd_ngR (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) (hc : vcpuOf (L.curW s) = 0#u64) {w : U64}
    (h : IrqRd st Z s w) : ¬ GRegA K vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, -, -, -, rfl⟩ | h | ⟨hne, rfl | h⟩ | ⟨hne, hw⟩ |
      ⟨k, hk, hk32, -, rfl⟩
  · exact ngR_of_ncW (hL.ncW_node (Vc := Vc) hVn ho)
  · exact hL.ngR_tcb hT hcT h1 h2 (Or.inl hc)
  · exact ngR_of_ncW (hL.ncW_sc (Vc := Vc) hVn hcs h)
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts hI hne
    exact hL.ngR_tcb hT r1 (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))
  · obtain ⟨-, -, -, r4, -⟩ := rel_facts hI hne
    exact ngR_of_ncW (hL.ncW_sc (Vc := Vc) hVn r4 h)
  · exact tmw_ngR hI hL hY hne hw
  · obtain ⟨p, hr, -, -⟩ := hY.cs k hk hk32
    exact ngR_of_ne fun t => by rw [hr]; intro e; cases e

/-- **No word of `IrqWr` is a rule-7 / rule-8 word** (the case split of `irq_wr_own`; the caller unbound). -/
theorem irq_wr_ncW (hVn : VcNone K Vc) {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hc : vcpuOf (L.curW s) = 0#u64) {w : U64} (h : IrqWr st Z s w) :
    NcW K Vc vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hq := scq_of hI.2.2.1.1 hI.2.2.2.2 hcs
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, rfl⟩ | h | rfl | rfl | rfl | rfl
  · exact hL.ncW_node hVn ho
  · exact hL.ncW_tcb hVn hT hcT h1 (by omega) (Or.inl hc)
  · exact hL.ncW_sc hVn hcs h.inSC
  · exact hL.ncW_sc hVn hcs hq.2.2.1.1
  · exact hL.ncW_tcb hVn hT hcT (k := 3480#u64) (by simp) (by simp) (Or.inl hc)
  · exact hL.ncW_tcb hVn hT hcT (k := 3488#u64) (by simp) (by simp) (Or.inl hc)
  · exact hL.ncW_tcb hVn hT hcT (k := 3592#u64) (by simp) (by simp) (Or.inl hc)

/-- **`AvoidW` for the timer interrupt** (module docstring): `irq_localPathG2`'s accepted runs read and write
within the cut sets (quiet and round-robin cases proved; the fire case is `FW`), its declines write no rule-7 /
rule-8 word. Premises: `VcNone` [J], **`FW` [W]** (the fire case on the cut sets: `irq_localPathG2`'s `hF` [W]
with `rsW` / `wsW`, the woken threads' words), and the path's own; at each entry `VcEnt` (`ctub` [P] used). -/
theorem irq_avoidW (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hF : ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a →
      localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local (guard st (MaxR K st lk s) (MaxW K st lk s)) ar s a irq pl = ok (true, s1, a1))
    (hFm : ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a →
      localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local (PathObl.mguard st
        (fun x y => PathObl.StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) (L.cpu s) (lk s) (L.mem x)
          (L.mem y))) ar s a irq pl = ok (true, s1, a1))
    (hVn : VcNone K Vc)
    (FW : ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → VcEnt K vcpuOf (L.mem s) (L.curW s) →
      IrqFire st ar s a → localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local
        (guard st (rsW K vcpuOf (MaxR K st lk s)) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
          ok (true, s1, a1)) :
    AvoidW K Vc vcpuOf (irq_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
      ar hA hK hUO hm hEU hlk hF hFm) where
  acc := by
    intro s a r hE hQ h hr
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a') at h
    change localtimer.handle_timer_irq_local
      (guard st (rsW K vcpuOf (MaxR K st lk s)) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
        ok (true, s', a')
    have hE' : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s := hE
    have hQ' : VcEnt K vcpuOf (L.mem s) (L.curW s) := hQ
    have hc := hQ'.ctub
    have hI := hE'.ent.inv
    have hL := hE'.ent.lay
    have hY := hE'.ent.ly
    have hAff := hE'.ent.aff
    have hb := irq_lt_of_acc ar h
    have h0 := hI.1.choose_spec.choose_spec
    have hcT : L.curW s ∈ T := h0.curT
    have aS : Aligned (stA (L.curW s)) := by
      rw [stA_eq]; exact field_aligned (h0.tcbs _ hcT) (by simp) (by simp)
    have wS : IrqWr st Z s (stA (L.curW s)) := Or.inr (Or.inl ⟨3328#u64, by simp, by simp, by simp, stA_eq _⟩)
    have hv := irq_hv_rd (lk := lk) hI hL hY
    have e8 : core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64 = core.num.U64.wrapping_add (L.curW s) 200#u64 := by
      rw [hvA_eq]; exact wadd_wadd (h0.tcbs _ hcT) (by simp) (by simp) (by simp)
    have hvn : ∀ k : U64, 192 ≤ k.val → k.val < 208 → ¬ GRegA K vcpuOf (core.num.U64.wrapping_add (L.curW s) k) :=
      fun k h1 h2 => by
        obtain ⟨p, hr, -, -⟩ := hY.hv k h1 h2
        exact ngR_of_ne fun t => by rw [hr]; intro e; cases e
    exact irq_accG (gS := guard st (rsW K vcpuOf (MaxR K st lk s)) (wsW K Vc vcpuOf (MaxW K st lk s)))
      (R := rsW K vcpuOf (MaxR K st lk s)) (W := wsW K Vc vcpuOf (MaxW K st lk s))
      ar hA hI
      (fun hok w ha hw => ⟨⟨irq_rd_own hK hI hL hY hAff hok hw, ha, irq_rd_nu hI hL hY hw⟩,
        irq_rd_ngR hVn hI hL hY hc hw⟩)
      (fun hok w ha hw _ => ⟨⟨irq_wr_own hI hL hok hw, ha⟩, irq_wr_ncW hVn hI hL hc hw⟩)
      (fun _ i hi => ⟨⟨rperm_none (hY.iq hb i hi).2 _, (hY.iq hb i hi).1, hY.iqU hb i hi⟩,
        ngR_none (hY.iq hb i hi).2⟩)
      (fun _ => ⟨⟨rperm_none hL.dom _, hL.domA, hL.domU⟩, ngR_none hL.dom⟩)
      (fun _ => ⟨⟨rperm_none hL.dtm _, hL.dtmA, hL.dtmU⟩, ngR_none hL.dtm⟩)
      (fun hok X _ _ => PathObl.GWr.write
        (g := guard st (rsW K vcpuOf (MaxR K st lk s)) (wsW K Vc vcpuOf (MaxW K st lk s)))
        ⟨⟨irq_wr_own hI hL hok wS, aS⟩, irq_wr_ncW hVn hI hL hc wS⟩ X _)
      (fun _ => ⟨⟨rperm_none hY.kr.2 _, hY.kr.1, hY.krU⟩, ngR_none hY.kr.2⟩)
      (fun _ hi hhi => ⟨⟨⟨rperm_none (hY.tab hi hhi).1.2 _, (hY.tab hi hhi).1.1, (hY.tabU hi hhi).1⟩,
          ngR_none (hY.tab hi hhi).1.2⟩,
        fun lo hlo hne => ⟨⟨rperm_none ((hY.tab hi hhi).2 lo hlo hne).2 _, ((hY.tab hi hhi).2 lo hlo hne).1,
          (hY.tabU hi hhi).2 lo hlo hne⟩, ngR_none ((hY.tab hi hhi).2 lo hlo hne).2⟩⟩)
      hE'.ent.asid
      (fun _ => ⟨⟨hv.1, by rw [hvA_eq]; exact hvn 192#u64 (by simp) (by simp)⟩,
        ⟨hv.2, by rw [e8]; exact hvn 200#u64 (by simp) (by simp)⟩⟩)
      hY.rv (fun hf => FW s a s' a' hE' hQ' hf h) h
  ds := fun s x hE hQ hx => by
    have hE' : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s := hE
    obtain ⟨c, hr⟩ := (hE'.ent.dec hx).2.2
    exact ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)

end irq

end
end Fl4ProofsA64.P2.AvoidWA
