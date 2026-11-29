/-
# P2 (AArch64 vcpu run, line P2-A64V gen 2): **rules 7 and 8 of the ownership map**, the words of a VCPU and of its bound guest thread

`OwnMap.own` (rules 1–6) gives every VCPU word to the gate ("everything else") and the guest thread's registers
to the guest's home core (`AFFINITY`). The AArch64 `ARMVCPURun` local paths (`localvm.handle_arm_vcpu_run_local`,
`handle_arm_vcpu_run_exit_local`) write VCPU words (`decode_run`'s `OWNER_CPU`, `RUN_CALLER`, `RUN_OFFSET`,
`RUN_OUT_MASK`, the register words via `vcpu.reg_set`; `complete_run`'s `RUN_CALLER`) and the bound guest's
registers (`write_state_from_frame` → `obj.Tcb.set_reg`, `FAULT_IP`; the HVC exit's `ELR_EL1`), and read them back
(`read_state_to_frame`) on whatever core the VMM runs. DESIGN §7: "These belong to the VCPU's lock, not to the
guest's `AFFINITY`". This module adds, **beside** `own` (unchanged, with all its users), the AArch64 counterpart
of x86_64's `P2/OwnMapVcpu.lean` (own text, AArch64 layout):

* `KLayoutV`: `KLayout` plus the VCPU objects (`vcpus`, 4 KiB each, `arch/aarch64/vcpu.rs`) and a **gate-only
  record `vcpuOf t` of every TCB's `VCPU` word** (offset 3664, a `GateField`): a path's precondition states it
  agrees with memory (`VcpuOfOK`), and owners read the record, not memory;
* **rule 7** (`vcpuOwner`): of a VCPU `v`, the binding word `TCB` (offset 0) is the gate's (`TCBSetVCPU`,
  `vcpu.unbind`, finalise and retype run under the gate; AArch64 VCPUs have no list links); every other word is
  `lock v`'s, bound or not. fl4-sync's VCPU entries lock `(v, VCPU_BYTES)` before the body;
* **rule 8** (`guestOwner`): of a TCB `t` with `vcpuOf t ≠ 0#u64`, the registers `REGS[0 .. reg::COUNT)` (offsets
  `0x100 ..< 0x100 + 37 * 8`, `ELR_EL1` = 32 and `FAULT_IP` = 34 among them) and its FP/SIMD image `FpOff`
  (`0x440 ..< 0x688`, `fpu.rs`; the Architect's ruling of 21:29Z, P2-A64E's `AvoidWA.GuestOffA`: read and written for
  a bound guest only by the entry glue / trusted EL2 code, never by a local path) are `lock (vcpuOf t)`'s, and its
  `STATE` (3328) is the gate's: no AArch64 local path writes the `STATE` of a thread with a bound VCPU
  (fl4-kernel `entry.rs` routes every entry whose current thread has `bound ≠ 0` to the serial gate; the
  `ARMVCPURun` paths only read the guest's `STATE`);
* `ownV K m b`: rule 7 on VCPU words, rule 8 on the bound guests' words, `own K m b` elsewhere.

Both new rules read **no memory word** (`ownV_on_mem`): so `own`'s per-write check is `ownV`'s for every write
(**`stepOKV_of_stepOK`**), and every native AArch64 `PathObl.move` lifts generically.

Carry-over facts: `ownV_congr` / `ownV_upd_nondec` (owners read only `own`'s `DecW` words); **`moveHeldV`**
(`Serial.MoveHeld (ownV K)`, from `OwnMap.moveHeld`); **`ownDepV`** (`E2E.OwnDep (ownV K) (· ∈ K.user)`);
`stepOKV_nondec` (a write of words deciding nothing); the permissions `rpermV_of_own` / `wpermV_of_own` (off
the special words), `wpermV_vcpu` / `rpermV_vtcb` (rule 7), `wpermV_greg` / `rpermV_gstate` (rule 8).

Layout facts `RegionOKV` / `UserOKV` [J], from P1's typed heap (`HeapOK`: a VCPU's 4 KiB overlap no other object,
slot or node, VCPUs are 4 KiB-aligned; a TCB's register words lie in its 4 KiB): VCPU words lie in `own`'s
`.none` region, two VCPUs do not overlap, and a TCB's register words are in its region at their offsets.

Premises (module): `RegionOKV` [J], `UserOKV` [J]. No hardware-write premise yet (x86's `VmRunFrame`): the
AArch64 guest-entry/exit frame belongs to the E2E lift, not to this map.
-/
import Fl4ProofsA64.P2.MoveOwn
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.OwnMapV
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4Proofs.P2.Serial (Owner ClsOwner HeldV PO MoveHeld)
open Fl4ProofsA64.P2.OwnMap (KLayout InW fld own region RegionOK DecW Region)

noncomputable section
open Classical

/-- `KLayout` with the VCPU objects and the gate-only record of every TCB's `VCPU` word. -/
structure KLayoutV extends KLayout where
  /-- The VCPU objects (4 KiB each). -/
  vcpus : Set U64
  /-- The bound VCPU of a TCB (its `VCPU` word, offset 3664; 0 when unbound). -/
  vcpuOf : U64 → U64

/-- The record `vcpuOf` agrees with memory on every TCB (a field of each path's precondition). -/
def VcpuOfOK (K : KLayoutV) (m : U64 → U64) : Prop :=
  ∀ t, K.heap t = some .tcb → m (fld t OwnMap.oVCPU) = K.vcpuOf t

/-- `b` is a word of the VCPU `v`. -/
def InVcpu (K : KLayoutV) (v b : U64) : Prop := v ∈ K.vcpus ∧ InW v 4096 b

/-- The gate's word of a VCPU: `TCB` (offset 0). -/
def VcpuGate (o : Nat) : Prop := o = 0

/-- **Rule 7**: a VCPU's binding word is the gate's, every other word `lock v`'s. -/
def vcpuOwner (v : U64) (o : Nat) : Owner U64 U64 :=
  if VcpuGate o then .gate else .lock v

/-- The FP/SIMD image of a TCB (`0x440 ..< 0x688`; P2-A64E's `AvoidWA.FpOffA`). -/
def FpOff (o : Nat) : Prop := 1088 ≤ o ∧ o < 1672

/-- The rule-8 offsets of a TCB: the 37 registers (`0x100 ..< 0x228`), the FP/SIMD image `FpOff` and `STATE`
(3328); the same proposition as P2-A64E's `AvoidWA.GuestOffA`. -/
def GuestOff (o : Nat) : Prop := ((256 ≤ o ∧ o < 552) ∨ FpOff o) ∨ o = 3328

/-- **Rule 8**: a bound guest's `STATE` is the gate's, its registers and FP/SIMD image its VCPU's lock's. -/
def guestOwner (vc : U64) (o : Nat) : Owner U64 U64 :=
  if o = 3328 then .gate else .lock vc

/-- `b` is a rule-8 word: a register or `STATE` of a TCB with a bound VCPU. -/
def GuestW (K : KLayoutV) (b : U64) : Prop :=
  ∃ t, region K.toKLayout b = .tcb t ∧ K.vcpuOf t ≠ 0#u64 ∧ GuestOff (b.val - t.val)

/-- The words rules 7 and 8 decide. -/
def Special (K : KLayoutV) (b : U64) : Prop := (∃ v, InVcpu K v b) ∨ GuestW K b

/-- Rule 8 or `own`, by region. -/
def ownT (K : KLayoutV) (m : U64 → U64) (b : U64) : Owner U64 U64 :=
  match region K.toKLayout b with
  | .tcb t => if K.vcpuOf t ≠ 0#u64 ∧ GuestOff (b.val - t.val) then guestOwner (K.vcpuOf t) (b.val - t.val)
    else own K.toKLayout m b
  | _ => own K.toKLayout m b

/-- **The ownership map with rules 7 and 8.** -/
def ownV (K : KLayoutV) (m : U64 → U64) (b : U64) : Owner U64 U64 :=
  if h : ∃ v, InVcpu K v b then vcpuOwner (Classical.choose h) (b.val - (Classical.choose h).val)
  else ownT K m b

/-- **Layout facts for rules 7 and 8** [J] (module docstring). -/
structure RegionOKV (K : KLayoutV) : Prop where
  base : RegionOK K.toKLayout
  none : ∀ v b, InVcpu K v b → region K.toKLayout b = .none
  disj : ∀ v w b, InVcpu K v b → InVcpu K w b → v = w
  greg : ∀ t, K.heap t = some .tcb → ∀ off : U64, 256 ≤ off.val ∧ off.val < 552 →
    region K.toKLayout (fld t off) = .tcb t ∧ (fld t off).val - t.val = off.val

/-- **User memory lies outside the kernel's objects** [J] (`E2E.UserOK` of the base layout). -/
structure UserOKV (K : KLayoutV) : Prop where
  base : E2E.UserOK K.toKLayout

variable {K : KLayoutV}

/-! ## Where each rule applies -/

theorem ownT_off {m : U64 → U64} {b : U64} (h : ¬ GuestW K b) : ownT K m b = own K.toKLayout m b := by
  unfold ownT
  split
  · rename_i t hr
    exact if_neg fun ⟨h1, h2⟩ => h ⟨t, hr, h1, h2⟩
  · rfl

theorem ownT_tcb {m : U64 → U64} {b t : U64} (hr : region K.toKLayout b = .tcb t) :
    ownT K m b = if K.vcpuOf t ≠ 0#u64 ∧ GuestOff (b.val - t.val) then guestOwner (K.vcpuOf t) (b.val - t.val)
      else own K.toKLayout m b := by
  unfold ownT; rw [hr]

theorem ownV_off {m : U64 → U64} {b : U64} (h : ¬ Special K b) : ownV K m b = own K.toKLayout m b := by
  have h1 : ¬ ∃ v, InVcpu K v b := fun e => h (Or.inl e)
  unfold ownV
  rw [dif_neg h1]
  exact ownT_off fun e => h (Or.inr e)

theorem ownV_on (hK : RegionOKV K) {m : U64 → U64} {v b : U64} (h : InVcpu K v b) :
    ownV K m b = vcpuOwner v (b.val - v.val) := by
  have h' : ∃ v, InVcpu K v b := ⟨v, h⟩
  unfold ownV
  rw [dif_pos h', hK.disj _ _ _ (Classical.choose_spec h') h]

theorem not_vcpu_of_tcb (hK : RegionOKV K) {b t : U64} (hr : region K.toKLayout b = .tcb t) :
    ¬ ∃ v, InVcpu K v b := by
  rintro ⟨v, hv⟩
  rw [hK.none v b hv] at hr
  cases hr

theorem ownV_guest (hK : RegionOKV K) {m : U64 → U64} {b t : U64} (hr : region K.toKLayout b = .tcb t)
    (hv : K.vcpuOf t ≠ 0#u64) (ho : GuestOff (b.val - t.val)) :
    ownV K m b = guestOwner (K.vcpuOf t) (b.val - t.val) := by
  unfold ownV
  rw [dif_neg (not_vcpu_of_tcb hK hr)]
  rw [ownT_tcb hr, if_pos ⟨hv, ho⟩]

/-- **Rules 7 and 8 read no memory.** -/
theorem ownV_on_mem (hK : RegionOKV K) {m m' : U64 → U64} {b : U64} (h : Special K b) :
    ownV K m b = ownV K m' b := by
  rcases h with ⟨v, hv⟩ | ⟨t, hr, hv, ho⟩
  · rw [ownV_on hK hv, ownV_on hK hv]
  · rw [ownV_guest hK hr hv ho, ownV_guest hK hr hv ho]

/-! ## Single words -/

/-- A VCPU's binding word (offset 0) is its base. -/
theorem vtcb_in {v : U64} (hv : v ∈ K.vcpus) : InVcpu K v v :=
  ⟨hv, by unfold InW; omega⟩

/-- A VCPU's binding word is the gate's. -/
theorem ownV_vtcb (hK : RegionOKV K) {v : U64} (hv : v ∈ K.vcpus) (m : U64 → U64) :
    ownV K m v = .gate := by
  rw [ownV_on hK (vtcb_in hv), Nat.sub_self]
  simp [vcpuOwner, VcpuGate]

/-- A VCPU's other words are `lock v`'s. -/
theorem ownV_data (hK : RegionOKV K) {m : U64 → U64} {v b : U64} (h : InVcpu K v b)
    (ho : ¬ VcpuGate (b.val - v.val)) : ownV K m b = .lock v := by
  rw [ownV_on hK h]
  unfold vcpuOwner
  exact if_neg ho

/-- A VCPU word decides no `own` owner. -/
theorem vcpu_nondec (hK : RegionOKV K) {v b : U64} (h : InVcpu K v b) : ¬ DecW K.toKLayout b :=
  OwnMap.nondec_of_region hK.base (Or.inr (Or.inr (Or.inr (Or.inl (hK.none v b h)))))

/-- A TCB register word decides no `own` owner. -/
theorem greg_nondec (hK : RegionOKV K) {b t : U64} (hr : region K.toKLayout b = .tcb t)
    (ho : 256 ≤ b.val - t.val ∧ b.val - t.val < 552) : ¬ DecW K.toKLayout b :=
  OwnMap.nondec_of_region hK.base (Or.inl ⟨t, hr, by omega, by omega, by omega, by omega, by omega⟩)

/-- A TCB register or FP/SIMD word decides no `own` owner. -/
theorem gfp_nondec (hK : RegionOKV K) {b t : U64} (hr : region K.toKLayout b = .tcb t)
    (ho : (256 ≤ b.val - t.val ∧ b.val - t.val < 552) ∨ FpOff (b.val - t.val)) : ¬ DecW K.toKLayout b := by
  unfold FpOff at ho
  exact OwnMap.nondec_of_region hK.base (Or.inl ⟨t, hr, by omega, by omega, by omega, by omega, by omega⟩)

/-- A special word that is not the gate's decides no `own` owner. -/
theorem special_nondec (hK : RegionOKV K) {m : U64 → U64} {b : U64} (h : Special K b)
    (hg : ownV K m b ≠ .gate) : ¬ DecW K.toKLayout b := by
  rcases h with ⟨v, hv⟩ | ⟨t, hr, hv, ho⟩
  · exact vcpu_nondec hK hv
  · rcases ho with ho | ho
    · exact gfp_nondec hK hr ho
    · exfalso; apply hg
      rw [ownV_guest hK hr hv (Or.inr ho), ho]
      simp [guestOwner]

/-- A bound guest's register is its VCPU's lock's. -/
theorem ownV_greg (hK : RegionOKV K) {m : U64 → U64} {t : U64} (ht : K.heap t = some .tcb)
    (hv : K.vcpuOf t ≠ 0#u64) {off : U64} (ho : 256 ≤ off.val ∧ off.val < 552) :
    ownV K m (fld t off) = .lock (K.vcpuOf t) := by
  obtain ⟨hr, he⟩ := hK.greg t ht off ho
  rw [ownV_guest hK hr hv (Or.inl (Or.inl (by rw [he]; exact ho))), he]
  unfold guestOwner
  exact if_neg (by omega)

/-- A bound guest's `STATE` is the gate's. -/
theorem ownV_gstate (hK : RegionOKV K) {m : U64 → U64} {t : U64} (ht : K.heap t = some .tcb)
    (hv : K.vcpuOf t ≠ 0#u64) : ownV K m (fld t OwnMap.oSTATE) = .gate := by
  obtain ⟨hr, he⟩ := hK.base.tcb t ht OwnMap.oSTATE (Or.inr (Or.inl rfl))
  rw [OwnMap.oSTATE_val] at he
  rw [ownV_guest hK hr hv (Or.inr he), he]
  simp [guestOwner]

/-! ## Owners read only `own`'s deciding words -/

theorem ownV_congr (hK : RegionOKV K) {m m' : U64 → U64} (h : ∀ d, DecW K.toKLayout d → m d = m' d) :
    ownV K m = ownV K m' := by
  funext b
  by_cases hb : Special K b
  · exact ownV_on_mem hK hb
  · rw [ownV_off hb, ownV_off hb, OwnMap.own_congr hK.base h]

theorem ownV_upd_nondec (hK : RegionOKV K) {a : U64} (ha : ¬ DecW K.toKLayout a) (m : U64 → U64) (v : U64) :
    ownV K (Function.update m a v) = ownV K m :=
  ownV_congr hK fun d hd => Function.update_of_ne (fun e : d = a => ha (e ▸ hd)) _ _

/-! ## `MoveHeld` and `OwnDep` -/

/-- **`MoveHeld` for `ownV`.** Special words never change owner. A write to a special word the writer holds
decides nothing (rule 8's gate `STATE` is not held). Otherwise `OwnMap.moveHeld` applies, on a memory that
keeps the special non-gate words of `m` (they decide nothing, so `own` does not see the difference). -/
theorem moveHeldV (hK : RegionOKV K) : MoveHeld (ownV K) := by
  intro c hs m m' a v x ha hag hx
  by_cases hxs : Special K x
  · exact absurd (ownV_on_mem hK hxs) hx
  simp only [ownV_off hxs] at hx ⊢
  by_cases has : Special K a
  · exfalso
    have hng : ownV K m a ≠ .gate := by
      intro e; rw [e] at ha; exact ha
    exact hx (by rw [OwnMap.own_upd_nondec hK.base (special_nondec hK has hng)])
  rw [ownV_off has] at ha
  let m'' : U64 → U64 := fun y => if Special K y ∧ ownV K m y ≠ .gate then m y else m' y
  have hag'' : ∀ y, PO c hs (own K.toKLayout m y) → m'' y = m y := by
    intro y hy
    by_cases hk : Special K y ∧ ownV K m y ≠ .gate
    · simp only [m'', if_pos hk]
    · simp only [m'', if_neg hk]
      apply hag
      by_cases hsy : Special K y
      · exact Or.inr (Classical.byContradiction fun hn => hk ⟨hsy, hn⟩)
      · rw [ownV_off hsy]; exact hy
  have hd'' : ∀ d, DecW K.toKLayout d → m'' d = m' d := by
    intro d hd
    have hk : ¬ (Special K d ∧ ownV K m d ≠ .gate) := fun ⟨h1, h2⟩ => special_nondec hK h1 h2 hd
    simp only [m'', if_neg hk]
  obtain ⟨h1, h2⟩ := OwnMap.moveHeld hK.base c hs m m'' a v x ha hag'' hx
  have e1 : own K.toKLayout m'' = own K.toKLayout m' := OwnMap.own_congr hK.base hd''
  have e2 : own K.toKLayout (Function.update m'' a v) = own K.toKLayout (Function.update m' a v) :=
    OwnMap.own_congr hK.base fun d hd => by
      by_cases hda : d = a
      · rw [hda, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hda, Function.update_of_ne hda]; exact hd'' d hd
  rw [← e1, ← e2]; exact ⟨h1, h2⟩

/-- **`OwnDep` for `ownV`**: owners depend on aligned kernel words only. -/
theorem ownDepV (hK : RegionOKV K) (hU : UserOKV K) : E2E.OwnDep (ownV K) (· ∈ K.user) :=
  fun _ _ h => ownV_congr hK fun d hd => h d (OwnMap.decW_ok hU.base hd).1 (OwnMap.decW_ok hU.base hd).2

/-! ## The per-write check -/

/-- **`own`'s per-write check is `ownV`'s**, for every write: special words never change owner, and off them
the two maps agree. So every native AArch64 `PathObl.move` lifts to `ownV`. -/
theorem stepOKV_of_stepOK (hK : RegionOKV K) {m m' : U64 → U64}
    {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop} {c : U64} {lk : U64 → Prop}
    (hs : PathObl.StepOK (own K.toKLayout) cls ko User c lk m m') :
    PathObl.StepOK (ownV K) cls ko User c lk m m' := by
  refine ⟨fun x hx => ?_, hs.2⟩
  by_cases hxs : Special K x
  · exact absurd (ownV_on_mem hK hxs) hx
  · simp only [ownV_off hxs] at hx ⊢
    exact hs.1 x hx

/-- A write changing only words that decide nothing (VCPU words, guest registers, …) passes the check: no owner
moves and every changed word's class is untracked. -/
theorem stepOKV_nondec (hK : RegionOKV K) {m m' : U64 → U64}
    (h : ∀ y, m' y ≠ m y → ¬ DecW K.toKLayout y)
    (m0 : U64 → U64) (User : U64 → Prop) (c : U64) (lk : U64 → Prop) :
    PathObl.StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) User c lk m m' := by
  have e : ownV K m' = ownV K m := ownV_congr hK fun d hd =>
    Classical.byContradiction fun hne => h d hne hd
  refine ⟨fun x hx => absurd (by rw [e]) hx, fun x hx _ => ?_⟩
  exact Or.inr (Or.inr (OwnMap.ko_free_of_nondec hK.base (h x hx) m0))

/-! ## Permissions -/

theorem rpermV_of_own {m : U64 → U64} {x c : U64} {lk : U64 → Prop} (hx : ¬ Special K x)
    (h : PathObl.RPerm (own K.toKLayout) c lk m x) : PathObl.RPerm (ownV K) c lk m x := by
  unfold PathObl.RPerm PathObl.GateOnly at *
  rw [ownV_off hx]; exact h

theorem wpermV_of_own {m : U64 → U64} {x c : U64} {lk : U64 → Prop} (hx : ¬ Special K x)
    (h : PathObl.WPerm (own K.toKLayout) c lk m x) : PathObl.WPerm (ownV K) c lk m x := by
  unfold PathObl.WPerm at *
  rw [ownV_off hx]; exact h

/-- Rule 7: a path holding `lock v` may write a VCPU's non-binding word. -/
theorem wpermV_vcpu (hK : RegionOKV K) {m : U64 → U64} {v b c : U64} {lk : U64 → Prop} (h : InVcpu K v b)
    (ho : ¬ VcpuGate (b.val - v.val)) (hl : lk v) : PathObl.WPerm (ownV K) c lk m b := by
  unfold PathObl.WPerm
  rw [ownV_data hK h ho]; exact hl

theorem rpermV_vcpu (hK : RegionOKV K) {m : U64 → U64} {v b c : U64} {lk : U64 → Prop} (h : InVcpu K v b)
    (ho : ¬ VcpuGate (b.val - v.val)) (hl : lk v) : PathObl.RPerm (ownV K) c lk m b :=
  Or.inl (wpermV_vcpu hK h ho hl)

/-- Rule 7: the binding word is readable by every path. -/
theorem rpermV_vtcb (hK : RegionOKV K) {m : U64 → U64} {v c : U64} {lk : U64 → Prop} (hv : v ∈ K.vcpus) :
    PathObl.RPerm (ownV K) c lk m v :=
  Or.inr (ownV_vtcb hK hv m)

/-- Rule 8: a path holding the guest's VCPU lock may write the guest's registers. -/
theorem wpermV_greg (hK : RegionOKV K) {m : U64 → U64} {t off c : U64} {lk : U64 → Prop}
    (ht : K.heap t = some .tcb) (hv : K.vcpuOf t ≠ 0#u64) (ho : 256 ≤ off.val ∧ off.val < 552)
    (hl : lk (K.vcpuOf t)) : PathObl.WPerm (ownV K) c lk m (fld t off) := by
  unfold PathObl.WPerm
  rw [ownV_greg hK ht hv ho]; exact hl

theorem rpermV_greg (hK : RegionOKV K) {m : U64 → U64} {t off c : U64} {lk : U64 → Prop}
    (ht : K.heap t = some .tcb) (hv : K.vcpuOf t ≠ 0#u64) (ho : 256 ≤ off.val ∧ off.val < 552)
    (hl : lk (K.vcpuOf t)) : PathObl.RPerm (ownV K) c lk m (fld t off) :=
  Or.inl (wpermV_greg hK ht hv ho hl)

/-- Rule 8: a bound guest's `STATE` is readable by every path. -/
theorem rpermV_gstate (hK : RegionOKV K) {m : U64 → U64} {t c : U64} {lk : U64 → Prop}
    (ht : K.heap t = some .tcb) (hv : K.vcpuOf t ≠ 0#u64) :
    PathObl.RPerm (ownV K) c lk m (fld t OwnMap.oSTATE) :=
  Or.inr (ownV_gstate hK ht hv)

end

end Fl4ProofsA64.P2.OwnMapV
