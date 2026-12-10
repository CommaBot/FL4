/-
P4 (DESIGN.md §9), confidentiality **W10-S2, AArch64: the Rust-level two-run witness pair** (`ConfEntryBridgeA` at the interrupt witness).

The pair differs in the idle scheduling context's budget `mt` (`idleScObjA now mt`; the Rust word `scW IB 0 now mt 104` at `IB + 4200`):
`witS … mt` and `witS … mt'` are **different Rust stores** (`witPair_rust_ne`), `witISA mt` and `witISA mt'` different spec states.

**The policy `aagW`** (three labels, `Lb3`): the observer `lo` owns the IRQ nodes (and, by `irqMap`, the IRQ labels) and nothing else; the idle
TCB and SC are `hi`; everything else (the running root task) is `mid`. `gW` gives each label its own authorities and `mid` `control` / `write`
over every label (the Domain cap's `objRefsAc` is every object; mapped frames) and `read` over `lo`. Why not `wsAag`: the root CNode holds a
Domain cap, so under any refining policy the root controls (and with `PolicyWf`'s notify clauses is affected like) every object; the idle objects
can only be hidden from the observer **and** from the running label `mid` (`AffectsEquiv … mid` reads `mid` and `lo`, not `hi`) in a third label.
* `aagW_wf`, `aagW_refined` (**closed**): `PasRefined aagW (witISA m sl uw)` for every `m`: the 19 `StateObjsToPolicy` arms
  (`witI_edge`: caps by `rootCap_conf` / `rootCap_noReply` (53 root slots, `capsplit`) and `good_rootTcb`, the heap shape `witI_kind`,
  the page entries `witI_vref` / `pa_bound` / `l3W_pa` (the level-3 table maps only physical `[2^40, 2^48)`, so no read edge reaches the idle
  objects), CDT, thread states, SC links) and the ASID / IRQ clauses.
* `aagW_reads`, `aagW_affects`: `ReadsEquiv aagW` and `AffectsEquiv aagW mid` at the pair (`statesEq_of_kh`: the heaps agree off the idle SC).
* `witPair_policy`: the above with `witS ≠ witS'`. `witPair_conf`: `conf2_spec` at the pair on P3's `wit_top_irq` (any `aag`).

Named premises: `OpaqueWA` [P] (as `wit_top_irq`), and in `witPair_conf` the spec-level two-run relation `hEV` and `DetEmb` for the
`fl4CallKernel` interrupt entry, outcome-guarded (S3a discharges them: `DetAt` does not apply to `fl4Awaken`). New module.
-/
import Fl4ProofsA64.P4.ConfEntryBridgeA
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcScBase
import Fl4ProofsA64.P4.ConfWitLab
import Fl4ProofsA64.P1.BootMdb1
import Fl4ProofsA64.P3.A64WitIrqA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical

noncomputable section

variable {r mt mt' sl : U64} {uw : U64 → U64}

/-! ### The Rust stores differ -/

/-- The word of the idle SC that holds `mt` (`IB + 4096 + 104`). -/
theorem witBud_ex : ∃ b : U64, b.val = IBn + 4200 :=
  ⟨⟨BitVec.ofNat 64 (IBn + 4200)⟩, by
    show (BitVec.ofNat 64 (IBn + 4200)).toNat = IBn + 4200
    rw [BitVec.toNat_ofNat]⟩

theorem witS_bud {b : U64} (hb : b.val = IBn + 4200) (mt : U64) : (witS r wNow mt sl uw).m b = mt := by
  have hi := ibv
  have hk := kbv
  have hW : ¬ WitW b := by unfold WitW; omega
  have e : (witS r wNow mt sl uw).m b = w1M KB IB 1 r wNow mt sl uw b :=
    (witSc_m (c0 := WitMsg.copy) (by show b.val % 8 = 0; omega)).trans
      (witM_keep (c0 := WitMsg.copy) (mem := w1M KB IB 1 r wNow mt sl uw) (b := b) hW)
  have h1 : w1M KB IB 1 r wNow mt sl uw b = bootM KB IB 1 r wNow mt b :=
    w1M_idle (P := lay1) (by omega) (by omega) (by omega)
  have h2 : (b.val - (IB : U64).val) % 8192 = 4200 := by omega
  rw [e, h1]
  unfold bootM
  rw [if_neg (by omega), if_pos (by omega), h2, if_neg (by omega), if_pos (by omega)]
  unfold scW
  simp

/-- **The Rust stores differ** when the budgets do. -/
theorem witPair_rust_ne (h : mt ≠ mt') : witS r wNow mt sl uw ≠ witS r wNow mt' sl uw := fun e => by
  obtain ⟨b, hb⟩ := witBud_ex
  have := congrArg (fun s : BS => s.m b) e
  simp only [witS_bud hb] at this
  exact h this

/-! ### The pair at the interrupt entry -/

section
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-- The timer view of the run from `witS` with budget `m` (the P3 witness's own). -/
abbrev wiView (r m sl : U64) (uw : U64 → U64) (a : WA) : State Unit → Fl4TimerView :=
  gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))

/-- The spec entry the P3 top refines (`Unit`) and its deterministic counterpart (`DetExt`, the view through `trunc`). -/
abbrev wiOpU (r m sl : U64) (uw : U64 → U64) (a : WA) : NonDet (State Unit) Unit :=
  fl4CallKernel (Z := Unit) kLimitA (wiView r m sl uw a) false .interrupt

abbrev wiOpD (r m sl : U64) (uw : U64 → U64) (a : WA) : NonDet (State DetExt) Unit :=
  fl4CallKernel (Z := DetExt) kLimitA (fun s => wiView r m sl uw a (trunc s)) false .interrupt

/-- **The Rust-level two-run non-interference witness pair at the interrupt entry** (module docstring). The Rust stores differ in the idle SC's
budget word; both runs end in P3's `KExitA` record at `Unit` outcomes that are `ReadsEquiv` and `AffectsEquiv`. Named premises: `OpaqueWA` [P],
and (S3a) `d₁` / `d₂` (`DetEmb`) and `hEV` (the `DetExt` two-run relation of the entry), each outcome-guarded. -/
theorem witPair_conf {L : Type} (aag : PASA L) (l : L)
    (hR₁ : PasRefined aag (witISA mt sl uw)) (hR₂ : PasRefined aag (witISA mt' sl uw))
    (hRE : ReadsEquiv aag (witISA mt sl uw) (witISA mt' sl uw)) (hAE : AffectsEquiv aag l (witISA mt sl uw) (witISA mt' sl uw))
    (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (h : mt ≠ mt') (a a' : WA)
    (ha : WClock a (witISA mt sl uw).machineState) (ha' : WClock a' (witISA mt' sl uw).machineState)
    (d₁ : DetEmb (wiOpU r mt sl uw a) (wiOpD r mt sl uw a) (witISA mt sl uw) (fun _ => True))
    (d₂ : DetEmb (wiOpU r mt' sl uw a') (wiOpD r mt' sl uw a') (witISA mt' sl uw) (fun _ => True))
    (hEV : ∀ x ∈ (wiOpD r mt sl uw a (emb (witISA mt sl uw))).1, ∀ y ∈ (wiOpD r mt' sl uw a' (emb (witISA mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aag (witISA mt sl uw) ∧ PasRefined aag (witISA mt' sl uw) ∧
      ReadsEquiv aag (witISA mt sl uw) (witISA mt' sl uw) ∧ AffectsEquiv aag l (witISA mt sl uw) (witISA mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (wiOpU r mt sl uw a (witISA mt sl uw)).1 ∧ ((), τ₂) ∈ (wiOpU r mt' sl uw a' (witISA mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aag τ₁ τ₂ ∧ AffectsEquiv aag l τ₁ τ₂ := by
  obtain ⟨-, h₁⟩ := wit_top_irq hL O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  obtain ⟨-, h₂⟩ := wit_top_irq hL O hsl hr a' ha' (uw := uw) (mt := mt') (r := r)
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  exact conf2_spec aag l h₁ h₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial) d₁ d₂ hEV

end

/-! ### The root caps confer only `control`, or name only root-window objects -/

/-- A spec address in the root-task window or above. -/
def FarW (y : Word) : Prop := 2 ^ 39 + 2 ^ 40 ≤ y.toNat

theorem farW_of_range {p : U64} {y : Word} {n : Nat} (hp : RRb ≤ p.val) (hy : y ∈ ptrRange (specPtr p) n) : FarW y := by
  have h1 := specPtr_toNat p
  have h2 : (specPtr p).toNat ≤ y.toNat := hy.1
  have h3 : p.val < 2 ^ 64 := by have := p.hBounds; simpa [U64.size_def, U64.numBits] using this
  unfold FarW; omega

set_option hygiene false in
/-- `capsplit` (`P1/BootMdb1`) with the root-CNode `capOf` named in full (`Fl4SpecA64.capOf` is also open here). -/
macro "capsplit2 " t:tactic : tactic => `(tactic| (
  unfold Fl4ProofsA64.P1.W7.R.ST.BootWit.capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> $t
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; $t
  obtain ⟨k, rfl⟩ : ∃ k, i = 16 + nc + k := ⟨i - (16 + nc), by omega⟩
  rw [slotC_hi (by omega), show 16 + nc + k - (16 + nc) = k by omega]
  by_cases h3 : k < 37
  · interval_cases k <;> $t
  · rw [tailC_big (by omega)]; $t))

theorem rootCap_conf (nc i : Nat) :
    (∀ a ∈ capAuthConferred (absCapA (BootWit.capOf nc i)), a = Auth.control) ∨ (∀ y ∈ objRefsAc (absCapA (BootWit.capOf nc i)), FarW y) := by
  capsplit2 (first
    | (left; intro a ha; simpa [fixC, tailC, frC, absCapA, absFrameE, capAuthConferred, archCapAuthConferred] using ha)
    | (right; intro y hy; simp only [fixC, tailC, frC, absCapA, absFrameE, objRefsAc, archObjRefsAc, frameSizeOfA, pageBitsForSize] at hy
       refine farW_of_range ?_ hy
       rw [BootWit.bwv_val (by norm_num)]; norm_num))

theorem rootCap_noReply (nc i : Nat) : ∀ r rr, absCapA (BootWit.capOf nc i) ≠ .replyCap r rr := by
  capsplit2 (intro r rr h; simp [fixC, tailC, frC, absCapA] at h)

/-! ### The three-label policy: observer `lo` (the IRQ nodes), the running system `mid`, the idle objects `hi` -/

/-- Each label's own authorities, the root task's `control` / `write` over every label (the Domain cap, mapped frames) and `read` over `lo`. -/
def gW : AuthGraph Lb3 :=
  {x | x.1 = x.2.2 ∨ (x.1 = Lb3.mid ∧ (x.2.1 = .control ∨ x.2.1 = .write)) ∨ (x.1 = Lb3.mid ∧ x.2.1 = .read ∧ x.2.2 = Lb3.lo)}

/-- The idle thread and its scheduling context. -/
def IdleA (x : ObjRef) : Prop := x = idleScPtr ∨ x = specPtr (idleTA IB 0)

/-- The IRQ nodes. -/
def IrqA (x : ObjRef) : Prop := ∃ q, IrqNodeA KB q ∧ x = specPtr q

open Classical in
/-- The label of an object: the IRQ nodes `lo`, the idle objects `hi`, everything else `mid`. -/
def aagObj (x : ObjRef) : Lb3 := if IrqA x then Lb3.lo else if IdleA x then Lb3.hi else Lb3.mid

/-- **The policy of the pair**: the observer `lo` owns the IRQ nodes (and so the IRQ labels), the idle objects are `hi`, everything else `mid`. -/
def aagW : PASA Lb3 where
  objAbs := aagObj
  asidAbs := fun _ => Lb3.mid
  irqAbs := fun i => aagObj (irqNodeOfA KB i)
  policy := gW
  subject := Lb3.lo
  mayActivate := True
  mayEditReadyQueues := True
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => {Lb3.lo, Lb3.mid, Lb3.hi}
  replyGrantLabels := Set.univ

set_option maxHeartbeats 3000000 in
theorem aagW_wf : aagW.PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals (try casesm* Lb3)
  all_goals simp_all [aagW, gW]

theorem wReadsA {d : Lb3} (h : SubjectReads gW Lb3.lo d) : d ≠ Lb3.hi := by
  induction h <;> aesop (add norm simp [gW])

theorem mReads {d : Lb3} (h : SubjectReads gW Lb3.mid d) : d ≠ Lb3.hi := by
  induction h <;> aesop (add norm simp [gW])

theorem wAffects {l : Lb3} (h : SubjectAffects gW Lb3.lo l) : l = Lb3.lo := by
  cases h <;> aesop (add norm simp [gW])

/-! ### The pair's spec states agree off the idle SC -/

theorem w1KA_mt_ne {p : ObjRef} (hp : p ≠ Fl4SpecA64.idleScPtr) (now sl mt mt' : U64) :
    w1KA KB IB 1 now mt sl p = w1KA KB IB 1 now mt' sl p := by
  unfold w1KA bootKA
  by_cases h3 : ∃ c : Nat, 0 < c ∧ c < 1 ∧ p = specPtr (idleSA IB c)
  · obtain ⟨c, h1, h2, -⟩ := h3; omega
  simp only [if_neg hp, if_neg h3]

theorem idleSc_ne_rt : Fl4SpecA64.idleScPtr ≠ specPtr (bwv RTb) := fun e => by
  have := specPtr_eq_idleSc.1 e.symm
  rw [BootWit.bwv_val (by norm_num)] at this
  norm_num at this

theorem witISA_kheap_ne {p : ObjRef} (hp : p ≠ Fl4SpecA64.idleScPtr) :
    (witISA mt' sl uw).kheap p = (witISA mt sl uw).kheap p := by
  show Function.update (w1KA KB IB 1 wNow mt' sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy))) p =
    Function.update (w1KA KB IB 1 wNow mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy))) p
  by_cases h : p = specPtr (bwv RTb)
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact (w1KA_mt_ne hp _ _ _ _).symm

theorem witISA_idleSc (m : U64) : (witISA m sl uw).kheap Fl4SpecA64.idleScPtr =
    some (.schedContext (idleScObjA wNow m (specPtr (idleTA IB 0))) 0) := by
  show Function.update (w1KA KB IB 1 wNow m sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy))) Fl4SpecA64.idleScPtr = _
  rw [Function.update_of_ne idleSc_ne_rt]
  exact w1KA_sc0 layA

/-- The two heaps are equal, or both hold a scheduling context. -/
def KhRel (σ τ : State Unit) : Prop :=
  ∀ p, σ.kheap p = τ.kheap p ∨ ((∃ s n, σ.kheap p = some (.schedContext s n)) ∧ ∃ s n, τ.kheap p = some (.schedContext s n))

theorem witI_khRel : KhRel (witISA mt sl uw) (witISA mt' sl uw) := fun p => by
  by_cases h : p = Fl4SpecA64.idleScPtr
  · subst h; right; rw [witISA_idleSc, witISA_idleSc]; exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · left; exact (witISA_kheap_ne h).symm

theorem asidPoolOf_kh {σ τ : State Unit} (hk : KhRel σ τ) (p : ObjRef) : asidPoolOf σ p = asidPoolOf τ p := by
  unfold asidPoolOf
  rcases hk p with e | ⟨⟨s, n, h1⟩, ⟨s', n', h2⟩⟩
  · rw [e]
  · rw [h1, h2]

theorem vcpuAt_kh {σ τ : State Unit} (hk : KhRel σ τ) (p : ObjRef) : vcpuAt σ p = vcpuAt τ p := by
  unfold vcpuAt
  rcases hk p with e | ⟨⟨s, n, h1⟩, ⟨s', n', h2⟩⟩
  · rw [e]
  · rw [h1, h2]

/-- Two states whose heaps agree on `P` up to `KhRel`, and that agree elsewhere, are `StatesEquivFor`. -/
theorem statesEq_of_kh {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {σ τ : State Unit}
    (hP : ∀ x, P x → σ.kheap x = τ.kheap x) (hk : KhRel σ τ) (e1 : σ.machineState = τ.machineState)
    (e2 : σ.archState = τ.archState) (e3 : σ.cdt = τ.cdt) (e4 : σ.isOriginalCap = τ.isOriginalCap)
    (e5 : σ.interruptStates = τ.interruptStates) (e6 : σ.interruptIrqNode = τ.interruptIrqNode)
    (e7 : σ.readyQueues = τ.readyQueues) (e8 : σ.releaseQueue = τ.releaseQueue) : StatesEquivFor P Q R S σ τ where
  kheap := hP
  machine := by rw [e1]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cdt := fun x _ => by simp only [e3]
  cdtList := fun _ _ => rfl
  isOriginal := fun x _ => by simp only [e4]
  irqStates := fun x _ => by simp only [e5]
  irqNode := fun x _ => by simp only [e6]
  readyQueues := fun x _ => by simp only [e7]
  asids := fun a _ _ => by
    have h := EquivAsid.refl a τ
    have hp : asidPoolOf σ = asidPoolOf τ := funext (asidPoolOf_kh hk)
    unfold EquivAsid at h ⊢
    simpa only [e2, hp] using h
  hyp := fun x _ => ⟨by rw [e2], by rw [e2], by simp only [hwVcpuOf, e1, e2, vcpuAt_kh hk x]⟩
  fpu := fun x _ => by simp only [hwFpuOf, e1, e2]
  releaseQueue := by rw [e8]

theorem aagW_idleSc : aagW.objAbs Fl4SpecA64.idleScPtr = Lb3.hi := by
  have hn : ¬ IrqA Fl4SpecA64.idleScPtr := fun ⟨q, hq, e⟩ => irqN_ne_sc layK hq e.symm
  simp [aagW, aagObj, hn, IdleA]

theorem kh_eq_of_notHi {x : ObjRef} (h : aagW.objAbs x ≠ Lb3.hi) :
    (witISA mt sl uw).kheap x = (witISA mt' sl uw).kheap x := by
  by_cases hx : x = Fl4SpecA64.idleScPtr
  · subst hx; exact absurd aagW_idleSc h
  · exact (witISA_kheap_ne hx).symm

/-- **`ReadsEquiv` of the observer at the pair**: the observer reads `lo` and `mid`, which the pair shares. -/
theorem aagW_reads : ReadsEquiv aagW (witISA mt sl uw) (witISA mt' sl uw) where
  states := fun d hd => by
    have hne := wReadsA hd
    exact statesEq_of_kh (fun x hx => kh_eq_of_notHi (by rw [hx]; exact hne)) witI_khRel rfl rfl rfl rfl rfl rfl rfl rfl
  curThread := rfl
  curDomain := rfl
  schedulerAction := rfl
  irqState := rfl
  curTime := rfl
  consumedTime := rfl
  domainTime := rfl
  domSched := rfl
  curSc := fun _ => rfl
  workUnits := rfl
  timeState := rfl
  lastMachineTime := rfl
  irqMasks := rfl
  releaseQueue := rfl

/-- **`AffectsEquiv` at the running label `mid`**: the observer can affect only itself, which `mid` reads, and `mid` reads `mid` and `lo`. -/
theorem aagW_affects : AffectsEquiv aagW Lb3.mid (witISA mt sl uw) (witISA mt' sl uw) := fun _ =>
  statesEq_of_kh (fun x hx => kh_eq_of_notHi (fun e => mReads hx (by rw [e]))) witI_khRel rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### What the heap holds -/

theorem far_notIdleIrq {p : ObjRef} (h : RRb ≤ (fl4Ptr p).val) : ¬ IdleA p ∧ ¬ IrqA p := by
  have hp : specPtr (fl4Ptr p) = p := specPtr_fl4Ptr p
  refine ⟨?_, ?_⟩
  · rintro (e | e)
    · have := specPtr_eq_idleSc.1 (hp.trans e); omega
    · have e' : fl4Ptr p = idleTA IB 0 := by rw [e]; exact fl4Ptr_specPtr _
      rw [e', idleTA_val' layA (by norm_num)] at h
      have := ibv; omega
  · rintro ⟨q, hq, e⟩
    have e' : fl4Ptr p = q := by rw [e]; exact fl4Ptr_specPtr _
    rw [e'] at h
    obtain ⟨i, hi, hv⟩ := irqN_val layK hq
    have := kbv; omega

theorem cls_mid {x : ObjRef} (h1 : ¬ IdleA x) (h2 : ¬ IrqA x) : aagW.objAbs x = Lb3.mid := by simp [aagW, aagObj, h1, h2]
theorem cls_hi {x : ObjRef} (h1 : IdleA x) (h2 : ¬ IrqA x) : aagW.objAbs x = Lb3.hi := by simp [aagW, aagObj, h1, h2]
theorem cls_lo {x : ObjRef} (h : IrqA x) : aagW.objAbs x = Lb3.lo := by simp [aagW, aagObj, h]

theorem irq_not_idle {x : ObjRef} (h : IrqA x) : ¬ IdleA x := by
  obtain ⟨q, hq, rfl⟩ := h
  rintro (e | e)
  · exact irqN_ne_sc layK hq e
  · exact irqN_ne_TA layA layK hq (c := 0) (by norm_num) e

theorem not_exTA {p : ObjRef} (hT : p ≠ specPtr (idleTA IB 0)) : ¬ ∃ c : Nat, c < 1 ∧ p = specPtr (idleTA IB c) := by
  rintro ⟨c, hc, e⟩
  have : c = 0 := by omega
  subst this; exact hT e

theorem not_exSA (p : ObjRef) : ¬ ∃ c : Nat, 0 < c ∧ c < 1 ∧ p = specPtr (idleSA IB c) := by
  rintro ⟨c, h1, h2, -⟩; omega

/-- **What the pair's heaps hold**: the root TCB, the idle SC and TCB, the IRQ nodes, the root CNode, SC and VSpace objects. -/
theorem witI_kind {m : U64} {p : ObjRef} {ko : KernelObject} (h : (witISA m sl uw).kheap p = some ko) :
    (¬ IdleA p ∧ ¬ IrqA p ∧ ∃ t, (t = rootTcbA ∨ t = witTcbA WitMsg.copy) ∧ ko = .tcb t) ∨
    (p = Fl4SpecA64.idleScPtr ∧ ko = .schedContext (idleScObjA wNow m (specPtr (idleTA IB 0))) 0) ∨
    (p = specPtr (idleTA IB 0) ∧ ko = .tcb (idleTcbA Fl4SpecA64.idleScPtr)) ∨
    (IrqA p ∧ ko = .cnode 0 (Fl4SpecA64.emptyCnode 0)) ∨
    (¬ IdleA p ∧ ¬ IrqA p ∧ (ko = .cnode 13 (rootCsA 1) ∨ ko = .schedContext (rootScA wNow sl) 0 ∨
      ko = .archObj (.asidPool w1PoolA) ∨ (fl4Ptr p ∈ w1Tb ∧ ko = .archObj (.pageTable (ptOfA (fl4Ptr p)))) ∨
      ko = .archObj (.dataPage false .armSmallPage))) := by
  change Function.update (w1KA KB IB 1 wNow m sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy))) p = some ko at h
  have hi := ibv
  have hk := kbv
  by_cases hp : p = specPtr (bwv RTb)
  · subst hp
    rw [Function.update_self] at h
    cases h
    have hf := far_notIdleIrq (p := specPtr (bwv RTb)) (by rw [fl4Ptr_specPtr, BootWit.bwv_val (by norm_num)]; norm_num)
    exact Or.inl ⟨hf.1, hf.2, _, Or.inr rfl, rfl⟩
  rw [Function.update_of_ne hp] at h
  by_cases hI : p = Fl4SpecA64.idleScPtr
  · subst hI; rw [w1KA_sc0 layA] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases hT : p = specPtr (idleTA IB 0)
  · subst hT
    rw [w1KA_idle layA lay1 (c := 0) (by norm_num), bootRen0 layA] at h
    cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases hQ : IrqA p
  · obtain ⟨q, hq, rfl⟩ := hQ
    have hlt : (fl4Ptr (specPtr q)).val < RRb := by
      rw [fl4Ptr_specPtr]; obtain ⟨i, hi', hv⟩ := irqN_val layK hq; omega
    rw [w1KA_old hlt] at h
    unfold bootKA at h
    rw [if_neg hI, if_neg (not_exTA hT), if_neg (not_exSA _), if_pos ⟨q, hq, rfl⟩] at h
    cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨q, hq, rfl⟩, rfl⟩)))
  unfold w1KA at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · cases h; have f := far_notIdleIrq (p := p) (by omega); exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.1, f.2, Or.inl rfl⟩)))
  · cases h; have f := far_notIdleIrq (p := p) (by omega); exact Or.inl ⟨f.1, f.2, _, Or.inl rfl, rfl⟩
  · cases h; have f := far_notIdleIrq (p := p) (by omega); exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.1, f.2, Or.inr (Or.inl rfl)⟩)))
  · cases h; have f := far_notIdleIrq (p := p) (by omega); exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.1, f.2, Or.inr (Or.inr (Or.inl rfl))⟩)))
  · cases h
    have f := far_notIdleIrq (p := p) (by simp only [w1Tb, Set.mem_setOf_eq] at h5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.1, f.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩)))⟩)))
  · cases h
    have f := far_notIdleIrq (p := p) (by unfold FrPg at h6; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.1, f.2, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
  · unfold bootKA at h
    rw [if_neg hI, if_neg (not_exTA hT), if_neg (not_exSA _), if_neg (show ¬ ∃ q, IrqNodeA KB q ∧ p = specPtr q from hQ)] at h
    cases h

/-! ### The caps of the pair -/

/-- A cap that confers only `control`, or names only root-window objects, and is no reply cap. -/
def GoodCapN (c : Fl4SpecA64.Cap) : Prop :=
  ((∀ a ∈ capAuthConferred c, a = Auth.control) ∨ (∀ y ∈ objRefsAc c, FarW y)) ∧ ∀ r rr, c ≠ .replyCap r rr

theorem good_null : GoodCapN .nullCap := ⟨Or.inl (by simp [capAuthConferred]), fun _ _ h => by cases h⟩

theorem good_rt (i : Nat) : GoodCapN (absCapA (rtCapA i)) := by
  unfold rtCapA
  split_ifs
  · exact ⟨Or.inl (by simp [absCapA, capAuthConferred]), fun r rr h => by simp [absCapA] at h⟩
  · exact ⟨Or.inl (by simp [absCapA, capAuthConferred, archCapAuthConferred]), fun r rr h => by simp [absCapA] at h⟩
  · refine ⟨Or.inr fun y hy => ?_, fun r rr h => by simp [absCapA] at h⟩
    simp only [absCapA, absFrameE, objRefsAc, archObjRefsAc, frameSizeOfA, pageBitsForSize] at hy
    refine farW_of_range ?_ hy
    rw [BootWit.bwv_val (by norm_num)]; norm_num
  · exact good_null

theorem tcbCnodeMap_mem {t : Tcb} {idx : CnodeIndex} {c : Fl4SpecA64.Cap} (h : tcbCnodeMap t idx = some c) :
    c = t.tcbCtable ∨ c = t.tcbVtable ∨ c = t.tcbIpcframe ∨ c = t.tcbFaultHandler ∨ c = t.tcbTimeoutHandler ∨
      c = t.tcbExt.tcbStage2 ∨ c = t.tcbExt.tcbHighVSpace := by
  simp only [tcbCnodeMap, Function.update_apply] at h
  split_ifs at h <;> simp_all

theorem good_rootTcb {t : Tcb} (ht : t = rootTcbA ∨ t = witTcbA WitMsg.copy) {idx : CnodeIndex} {c : Fl4SpecA64.Cap}
    (h : tcbCnodeMap t idx = some c) : GoodCapN c := by
  have key : t.tcbCtable = absCapA (rtCapA 0) ∧ t.tcbVtable = absCapA (rtCapA 1) ∧ t.tcbIpcframe = absCapA (rtCapA 2) ∧
      t.tcbFaultHandler = .nullCap ∧ t.tcbTimeoutHandler = .nullCap ∧ t.tcbExt.tcbStage2 = .nullCap ∧
      t.tcbExt.tcbHighVSpace = .nullCap := by
    rcases ht with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases tcbCnodeMap_mem h with e | e | e | e | e | e | e <;> rw [e]
  · rw [key.1]; exact good_rt 0
  · rw [key.2.1]; exact good_rt 1
  · rw [key.2.2.1]; exact good_rt 2
  · rw [key.2.2.2.1]; exact good_null
  · rw [key.2.2.2.2.1]; exact good_null
  · rw [key.2.2.2.2.2.1]; exact good_null
  · rw [key.2.2.2.2.2.2]; exact good_null

/-- **Every cap of the pair's state is null, or held by a `mid` object and good.** -/
theorem witI_caps {m : U64} {ptr : CslotPtr} {cap : Fl4SpecA64.Cap} (h : capsOfState (witISA m sl uw) ptr = some cap) :
    cap = .nullCap ∨ (aagW.objAbs ptr.1 = Lb3.mid ∧ GoodCapN cap) := by
  unfold capsOfState at h
  rcases hk : (witISA m sl uw).kheap ptr.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases witI_kind hk with ⟨h1, h2, t, ht, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hq, rfl⟩ | ⟨h1, h2, rfl | rfl | rfl | ⟨_, rfl⟩ | rfl⟩
    · exact Or.inr ⟨cls_mid h1 h2, good_rootTcb ht h⟩
    · simp [Fl4SpecA64.capOf] at h
    · left
      rcases tcbCnodeMap_mem h with e | e | e | e | e | e | e <;> (rw [e]; rfl)
    · left
      simp only [Fl4SpecA64.capOf, Fl4SpecA64.emptyCnode] at h
      split_ifs at h; cases h; rfl
    · simp only [Fl4SpecA64.capOf, rootCsA] at h
      split_ifs at h
      cases h
      exact Or.inr ⟨cls_mid h1 h2, rootCap_conf 1 _, rootCap_noReply 1 _⟩
    · simp [Fl4SpecA64.capOf] at h
    · simp [Fl4SpecA64.capOf] at h
    · simp [Fl4SpecA64.capOf] at h
    · simp [Fl4SpecA64.capOf] at h

/-! ### Read edges never reach the idle objects -/

theorem idle_lt {y : ObjRef} (h : IdleA y) : y.toNat < 2 ^ 40 := by
  rcases h with e | e
  · rw [e, idleScPtr_toNat]; norm_num
  · rw [e, specPtr_toNat, idleTA_val' layA (by norm_num)]; have := ibv; omega

theorem pte3_pa {w : U64} {pa : Paddr} {sm : Bool} {ab : VMAttributes} {rt : CapRights}
    (h : pteOfA 3 w = .pagePTE pa sm ab rt) : dBitA w 0 = true ∧ pa = pageBaseA w 3 := by
  unfold pteOfA at h
  by_cases hb : dBitA w 0 = false
  · rw [if_pos hb] at h; cases h
  · rw [if_neg hb, if_neg (by simp)] at h
    injection h with e1
    exact ⟨by simpa using hb, e1.symm⟩

theorem pteLo_nopage {k : Nat} (hk : k < 3) {w : U64} {pa : Paddr} {sm : Bool} {ab : VMAttributes} {rt : CapRights}
    (h : pteOfA k w = .pagePTE pa sm ab rt) : dBitA w 0 = true ∧ dBitA w 1 = false := by
  unfold pteOfA at h
  by_cases hb : dBitA w 0 = false
  · rw [if_pos hb] at h; cases h
  · rw [if_neg hb] at h
    by_cases h1 : dBitA w 1 = true
    · rw [if_pos ⟨hk, h1⟩] at h; cases h
    · exact ⟨by simpa using hb, by simpa using h1⟩

/-- **The level-3 table maps only pages at or above physical `2^40`** (the image, IPC buffer, BootInfo and extra-BootInfo frames). -/
theorem l3W_pa {o : Nat} {pa : Paddr} {sm : Bool} {ab : VMAttributes} {rt : CapRights}
    (h : pteOfA 3 (l3W o) = .pagePTE pa sm ab rt) : 2 ^ 40 ≤ pa.toNat ∧ pa.toNat < 2 ^ 48 := by
  obtain ⟨hd, rfl⟩ := pte3_pa h
  unfold l3W at hd ⊢
  split_ifs at hd ⊢ with h1 h2 h3 h4
  · decide
  · decide
  · decide
  · have hk : (o - 24) / 8 < 32 := by omega
    generalize (o - 24) / 8 = k at hk ⊢
    interval_cases k <;> decide
  · exact absurd hd (by decide)

theorem witI_vs_far {m : U64} {q : ObjRef} {ko : KernelObject} (hk : (witISA m sl uw).kheap q = some ko) (hv : IsVsObj ko) :
    ¬ IdleA q ∧ ¬ IrqA q := by
  rcases witI_kind hk with ⟨-, -, t, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, h2, -⟩
  · exact hv.elim
  · exact hv.elim
  · exact hv.elim
  · exact hv.elim
  · exact ⟨h1, h2⟩

theorem lowTab_nopage {k : Nat} (hk : k < 3) {w : U64} {pa : Paddr} {sm : Bool} {ab : VMAttributes} {rt : CapRights}
    (hw : w = bwv (tabE L1b) ∨ w = bwv (tabE L2b) ∨ w = bwv (tabE L3b) ∨ w = 0#u64)
    (h : pteOfA k w = .pagePTE pa sm ab rt) : False := by
  have := pteLo_nopage hk h
  rcases hw with rfl | rfl | rfl | rfl
  · exact absurd this.2 (by decide)
  · exact absurd this.2 (by decide)
  · exact absurd this.2 (by decide)
  · exact absurd this.1 (by decide)

/-- **A page entry of the pair's tables maps physical `[2^40, 2^48)`.** -/
theorem pa_bound {m : U64} {q : ObjRef} {ko : KernelObject} {e : PTE} {pa : Paddr} {sm : Bool} {ab : VMAttributes}
    {rt : CapRights} (hk : (witISA m sl uw).kheap q = some ko) (hpe : PteIn ko e) (he : e = .pagePTE pa sm ab rt) :
    2 ^ 40 ≤ pa.toNat ∧ pa.toNat < 2 ^ 48 := by
  rcases witI_kind hk with ⟨-, -, t, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl | rfl | rfl | ⟨hT, rfl⟩ | rfl⟩
  all_goals first | (simp only [PteIn] at hpe; done) | skip
  simp only [w1Tb, Set.mem_setOf_eq] at hT
  unfold ptOfA at hpe
  by_cases hVS : (fl4Ptr q).val = VSb
  · rw [if_pos hVS] at hpe
    obtain ⟨i, hi⟩ := hpe
    rw [he] at hi
    dsimp only at hi
    rw [hVS, ptWA_VS] at hi
    exact (lowTab_nopage (by norm_num) (by split_ifs <;> simp) hi).elim
  · rw [if_neg hVS] at hpe
    obtain ⟨i, hi⟩ := hpe
    rw [he] at hi
    dsimp only at hi
    rcases hT with h | h | h | h
    · exact absurd h hVS
    · have hl : w1Lv (fl4Ptr q) = 1 := by unfold w1Lv; rw [if_pos h]
      rw [hl, h, ptWA_L1] at hi
      exact (lowTab_nopage (by norm_num) (by split_ifs <;> simp) hi).elim
    · have hl : w1Lv (fl4Ptr q) = 2 := by unfold w1Lv; rw [if_neg (by omega), if_pos h]
      rw [hl, h, ptWA_L2] at hi
      exact (lowTab_nopage (by norm_num) (by split_ifs <;> simp) hi).elim
    · have hl : w1Lv (fl4Ptr q) = 3 := by unfold w1Lv; rw [if_neg (by omega), if_neg (by omega), if_pos h]
      rw [hl, h, ptWA_L3] at hi
      exact l3W_pa hi

theorem witI_vref {m : U64} {q y : ObjRef} {a : Auth} (h : (y, a) ∈ stateVrefs (witISA m sl uw) q) :
    (¬ IdleA q ∧ ¬ IrqA q) ∧ (a = .control ∨ a = .write ∨ (a = .read ∧ ¬ IdleA y)) := by
  obtain ⟨sh, ko, hr, hk, hx⟩ := h
  rcases hx with ⟨r, hpe, hxe⟩ | ⟨e, hpe, hsh, (⟨pa, sm, ab, rt, he, hy, hau⟩ | ⟨hpt, hxe⟩)⟩
  · exact ⟨witI_vs_far hk (PoolEnt.vs hpe), Or.inl (Prod.mk.inj hxe).2⟩
  · refine ⟨witI_vs_far hk (PteIn.vs hpe), ?_⟩
    have hau' : a ∈ pteAuth rt ab := hau
    rcases hau' with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact Or.inr (Or.inl ha)
    · refine Or.inr (Or.inr ⟨ha, fun hI => ?_⟩)
      have hlt := idle_lt hI
      have hp := pa_bound hk hpe he
      have h1 : (ptrFromPAddr pa).toNat ≤ y.toNat := hy.1
      have h2 : ptrFromPAddr pa = pa + pptrBaseOffset := rfl
      have h3 : pptrBaseOffset.toNat < 2 ^ 40 := by decide
      rw [h2, BitVec.toNat_add] at h1
      omega
  · exact ⟨witI_vs_far hk (PteIn.vs hpe), Or.inl (Prod.mk.inj hxe).2⟩

/-! ### The edges of the pair's state stay inside the labels -/

theorem farW_notIdleIrq {y : ObjRef} (h : FarW y) : ¬ IdleA y ∧ ¬ IrqA y := by
  unfold FarW at h
  refine ⟨fun hI => ?_, ?_⟩
  · have := idle_lt hI; omega
  · rintro ⟨q, hq, e⟩
    rw [e, specPtr_toNat] at h
    obtain ⟨i, hi, hv⟩ := irqN_val layK hq
    have := kbv; omega

theorem cls_idleTcb : aagW.objAbs (specPtr (idleTA IB 0)) = Lb3.hi :=
  cls_hi (Or.inr rfl) (fun h => irq_not_idle h (Or.inr rfl))

theorem cls_rootObj (n : Nat) (h : RRb ≤ n) (h2 : n < 2 ^ 64) : aagW.objAbs (specPtr (bwv n)) = Lb3.mid := by
  have f := far_notIdleIrq (p := specPtr (bwv n)) (by rw [fl4Ptr_specPtr, BootWit.bwv_val h2]; exact h)
  exact cls_mid f.1 f.2

theorem cdt_ends {sl sl' : CslotPtr} (h : w1CdtA sl' = some sl) : sl.1 = specPtr (bwv RRb) ∧ sl'.1 = specPtr (bwv RTb) := by
  unfold w1CdtA at h
  split_ifs at h with c1 c2 c3
  · cases h; subst c1; exact ⟨rfl, rfl⟩
  · cases h; subst c2; exact ⟨rfl, rfl⟩
  · cases h; subst c3; exact ⟨rfl, rfl⟩

theorem witI_tcb {m : U64} {o : ObjRef} {t : Tcb} (h : tcbOf (witISA m sl uw) o = some t) :
    (¬ IdleA o ∧ ¬ IrqA o ∧ (t = rootTcbA ∨ t = witTcbA WitMsg.copy)) ∨ (o = specPtr (idleTA IB 0) ∧ t = idleTcbA Fl4SpecA64.idleScPtr) := by
  rcases witI_kind (kheap_of_tcbOf h) with ⟨h1, h2, t', ht, e⟩ | ⟨-, e⟩ | ⟨ho, e⟩ | ⟨-, e⟩ | ⟨-, -, e | e | e | ⟨-, e⟩ | e⟩
  · cases e; exact Or.inl ⟨h1, h2, ht⟩
  · cases e
  · cases e; exact Or.inr ⟨ho, rfl⟩
  · cases e
  all_goals cases e

/-- The pair's heaps hold no VCPU, notification or Reply object. -/
theorem witI_noMisc {m : U64} {p : ObjRef} {ko : KernelObject} (h : (witISA m sl uw).kheap p = some ko) :
    (∀ v, ko ≠ .archObj (.vcpu v)) ∧ (∀ n, ko ≠ .notification n) ∧ (∀ r, ko ≠ .reply r) := by
  rcases witI_kind h with ⟨-, -, t, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl | rfl | rfl | ⟨-, rfl⟩ | rfl⟩
  all_goals exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- A scheduling context of the pair: the idle SC (bound to the idle TCB) or the root SC (bound to the root TCB); neither has replies or a yield. -/
theorem witI_sc {m : U64} {p : ObjRef} {s : SchedContext} {n : Nat} (h : (witISA m sl uw).kheap p = some (.schedContext s n)) :
    (p = Fl4SpecA64.idleScPtr ∧ s.scTcb = some (specPtr (idleTA IB 0)) ∧ s.scReplies = [] ∧ s.scYieldFrom = none) ∨
    (¬ IdleA p ∧ ¬ IrqA p ∧ s.scTcb = some (specPtr (bwv RTb)) ∧ s.scReplies = [] ∧ s.scYieldFrom = none) := by
  rcases witI_kind h with ⟨-, -, t, -, e⟩ | ⟨hp, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h1, h2, e | e | e | ⟨-, e⟩ | e⟩
  · cases e
  · cases e; exact Or.inl ⟨hp, rfl, rfl, rfl⟩
  · cases e
  · cases e
  · cases e
  · cases e; exact Or.inr ⟨h1, h2, rfl, rfl, rfl⟩
  all_goals cases e

/-- **Every edge of the pair's state stays in a label, or is `mid`'s `control` / `write` / `read` over `lo`.** -/
theorem witI_edge {m : U64} {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (witISA m sl uw) x a y) :
    aagW.objAbs x = aagW.objAbs y ∨
      (aagW.objAbs x = Lb3.mid ∧ (a = .control ∨ a = .write ∨ (a = .read ∧ aagW.objAbs y = Lb3.lo))) := by
  cases h with
  | caps ptr cap oref a hc hr ha =>
    rcases witI_caps hc with rfl | ⟨hx, hg⟩
    · simp [capAuthConferred] at ha
    · rcases hg.1 with hl | hf
      · exact Or.inr ⟨hx, Or.inl (hl a ha)⟩
      · have f := farW_notIdleIrq (hf y hr)
        exact Or.inl (by rw [hx, cls_mid f.1 f.2])
  | untyped ptr cap oref hc hu =>
    rcases witI_caps hc with rfl | ⟨hx, hg⟩
    · simp [untypedRange] at hu
    · exact Or.inr ⟨hx, Or.inl rfl⟩
  | threadSt oref oref' st a hs hm =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    rcases witI_tcb ht with ⟨-, -, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp [tcbStToAuth, rootTcbA, witTcbA, idleTcbA, defaultTcb] at hm
  | bound oref oref' a hb hr =>
    obtain ⟨t, ht, hb⟩ := hb
    rcases witI_tcb ht with ⟨-, -, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbA, witTcbA, idleTcbA, defaultTcb] at hb
  | cdt slot slot' hc =>
    obtain ⟨e1, e2⟩ := cdt_ends (show w1CdtA slot' = some slot from hc)
    exact Or.inl (by rw [e1, e2, cls_rootObj RRb le_rfl (by norm_num), cls_rootObj RTb (by norm_num) (by norm_num)])
  | cdtDel slot slot' hc =>
    obtain ⟨e1, e2⟩ := cdt_ends (show w1CdtA slot' = some slot from hc)
    exact Or.inl (by rw [e1, e2, cls_rootObj RRb le_rfl (by norm_num), cls_rootObj RTb (by norm_num) (by norm_num)])
  | hrefTcb t v hx =>
    obtain ⟨x, hx, hv⟩ := hx
    rcases witI_tcb hx with ⟨-, -, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbA, witTcbA, idleTcbA, defaultTcb, defaultArchTcb] at hv
  | hrefVcpu v t hx => obtain ⟨vc, hk, -⟩ := hx; exact absurd rfl ((witI_noMisc hk).1 vc)
  | runTcb t v hx =>
    obtain ⟨x, hx, hv⟩ := hx
    rcases witI_tcb hx with ⟨-, -, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbA, witTcbA, idleTcbA, defaultTcb, ExtTcb.default] at hv
  | runVcpu v t hx => obtain ⟨vc, hk, -⟩ := hx; exact absurd rfl ((witI_noMisc hk).1 vc)
  | scTcb sc t hx =>
    obtain ⟨s, n, hk, hs⟩ := hx
    rcases witI_sc hk with ⟨hp, ht, -, -⟩ | ⟨h1, h2, ht, -, -⟩
    · rw [ht] at hs; cases hs; exact Or.inl (by rw [hp, aagW_idleSc, cls_idleTcb])
    · rw [ht] at hs; cases hs; exact Or.inl (by rw [cls_mid h1 h2, cls_rootObj RTb (by norm_num) (by norm_num)])
  | tcbSc t sc hx =>
    obtain ⟨xt, hxt, hs⟩ := hx
    rcases witI_tcb hxt with ⟨h1, h2, rfl | rfl⟩ | ⟨ho, rfl⟩
    · have hs' : x = specPtr (bwv SCb) := (Option.some.inj hs).symm
      exact Or.inl (by rw [hs', cls_rootObj SCb (by norm_num) (by norm_num), cls_mid h1 h2])
    · have hs' : x = specPtr (bwv SCb) := (Option.some.inj hs).symm
      exact Or.inl (by rw [hs', cls_rootObj SCb (by norm_num) (by norm_num), cls_mid h1 h2])
    · have hs' : x = Fl4SpecA64.idleScPtr := (Option.some.inj hs).symm
      exact Or.inl (by rw [hs', aagW_idleSc, ho, cls_idleTcb])
  | ntfnSc n sc hx => obtain ⟨x, hk, -⟩ := hx; exact absurd rfl ((witI_noMisc hk).2.1 x)
  | replyCapTcb ptr r t a hx =>
    obtain ⟨r', hc, -⟩ := hx
    rcases witI_caps hc with e | ⟨-, hg⟩
    · cases e
    · exact absurd rfl (hg.2 r r')
  | scReply sc r hx =>
    obtain ⟨s, n, hk, hr⟩ := hx
    rcases witI_sc hk with ⟨-, -, he, -⟩ | ⟨-, -, -, he, -⟩ <;> simp [he] at hr
  | replyTcb r t hx => obtain ⟨x, hk, -⟩ := hx; exact absurd rfl ((witI_noMisc hk).2.2 x)
  | vref p p' a hv =>
    obtain ⟨⟨h1, h2⟩, ha⟩ := witI_vref hv
    rcases ha with ha | ha | ⟨ha, hy⟩
    · exact Or.inr ⟨cls_mid h1 h2, Or.inl ha⟩
    · exact Or.inr ⟨cls_mid h1 h2, Or.inr (Or.inl ha)⟩
    · by_cases hq : IrqA y
      · exact Or.inr ⟨cls_mid h1 h2, Or.inr (Or.inr ⟨ha, cls_lo hq⟩)⟩
      · exact Or.inl (by rw [cls_mid h1 h2, cls_mid hy hq])
  | scYieldFrom sc t hx =>
    obtain ⟨s, n, hk, hy⟩ := hx
    rcases witI_sc hk with ⟨-, -, -, he⟩ | ⟨-, -, -, -, he⟩ <;> simp [he] at hy

/-- **The policy refines the pair's states.** -/
theorem aagW_refined (m : U64) : PasRefined aagW (witISA m sl uw) where
  wf := aagW_wf
  irqMap := fun _ => rfl
  domMap := fun p _ _ => by
    show aagObj p ∈ ({Lb3.lo, Lb3.mid, Lb3.hi} : Set Lb3)
    cases aagObj p <;> simp
  objs := fun _ _ _ h => by
    rcases witI_edge h with e | ⟨hx, h | h | ⟨h1, h2⟩⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨hx, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨hx, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
  asids := fun l a l' h => by
    cases h with
    | asid ptr ac asid hc ha =>
      rcases witI_caps hc with e | ⟨hx, -⟩
      · cases e
      · exact Or.inr (Or.inl ⟨hx, Or.inl rfl⟩)
    | pool asid pp ht hne =>
      have ht' : w1AsidA (asidHighBitsOf asid) = some pp := ht
      unfold w1AsidA at ht'
      split_ifs at ht'
      cases ht'
      exact Or.inl (cls_rootObj PLb (by norm_num) (by norm_num))
    | lookup asid pp root ht hf => exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  irqs := fun l a l' h => by
    cases h with
    | controlled ptr cap irq hc hi =>
      rcases witI_caps hc with e | ⟨hx, -⟩
      · cases e; simp [capIrqsControlled] at hi
      · exact Or.inr (Or.inl ⟨hx, Or.inl rfl⟩)
  replyCapLabel := fun sl r rr h => by
    rcases witI_caps h with e | ⟨-, hg⟩
    · cases e
    · exact absurd rfl (hg.2 r rr)
  recvReplyLabel := fun t x ep r pl hk hs => by
    have ht : tcbOf (witISA m sl uw) t = some x := by simp [tcbOf, hk]
    rcases witI_tcb ht with ⟨-, -, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbA, witTcbA, idleTcbA, defaultTcb] at hs
  replyGrantLabel := fun sl r rr h _ => by
    rcases witI_caps h with e | ⟨-, hg⟩
    · cases e
    · exact absurd rfl (hg.2 r rr)

/-- **The policy-level premises of the pair, closed**: distinct Rust stores; `PasRefined`, `ReadsEquiv`, `AffectsEquiv` at the entry. -/
theorem witPair_policy (h : mt ≠ mt') : witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witISA mt sl uw) ∧
    PasRefined aagW (witISA mt' sl uw) ∧ ReadsEquiv aagW (witISA mt sl uw) (witISA mt' sl uw) ∧
    AffectsEquiv aagW Lb3.mid (witISA mt sl uw) (witISA mt' sl uw) :=
  ⟨witPair_rust_ne h, aagW_refined _, aagW_refined _, aagW_reads, aagW_affects⟩

end

end Fl4ProofsA64.P4
